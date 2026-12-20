import AdditiveDichotomyRebuild.NativePauliRankThreeCoreBinaryBlockLine
import CFSG.ClassicalInvolution.Q3.Q3VChainModel
import CFSG.LieType.Universal.SymplecticExtras.Matrices

/-! The signed cubic coordinate action and sparse generators are
literal subgroups and root elements of the pinned symplectic model. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Matrix CFSG.Assembly.LowTwoRank
open CFSG.LieType.Universal.Symplectic.SpExtras
open CFSG.LieType.Universal.Symplectic (equivStatedSp)
open CFSG.LieType.Steinberg (sl2Upper sl2Lower)
open CFSG.ClassicalInvolution.Models.SymplecticPairs
open CFSG.ClassicalInvolution.Q3.Q3V.Chain
open TauCeti.GLSymplecticFin (RootSubgroupIndex eq_top_of_root_subgroups)
open scoped MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private def binaryTwist : SL(2,ZMod 2) := sl2Upper 1
private def binaryRotation : SL(2,ZMod 2) := sl2Upper 1 * sl2Lower 1

private theorem binaryTwist_sq : binaryTwist^2=1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem binaryRotate_cube : binaryRotation^3=1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem binaryRotate_ne_one : binaryRotation ≠ 1 := by
  intro he
  have h := congrArg (fun A : SL(2,ZMod 2) => A.val 0 1) he
  exact (by decide : (1:ZMod 2) ≠ 0) h

private theorem binaryRotate_flip : binaryRotation*binaryTwist = binaryTwist*binaryRotation^2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private def modelRotation {b : ℕ} (i : Fin b) : StatedSp b (ZMod 2) :=
  longBlock (ZMod 2) b i binaryRotation

private def modelTwist {b : ℕ} (i : Fin b) : StatedSp b (ZMod 2) :=
  longBlock (ZMod 2) b i binaryTwist

private theorem modelRotation_permute {b : ℕ} (σ : Equiv.Perm (Fin b)) :
    ∃ g : StatedSp b (ZMod 2), ∀ i, modelRotation i*g = g*modelRotation (σ i) := by
  classical
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1,by simp⟩
  | swap_mul σ i j hij ih =>
      obtain ⟨g,hg⟩ := ih
      let u := swapElt (ZMod 2) i j
      have hu (x : Fin b) : modelRotation x*u = u*modelRotation (Equiv.swap i j x) := by
        have he := swapElt_mul_longBlock_mul_inv
          (K := ZMod 2) i j (Equiv.swap i j x) binaryRotation
        exact ((mul_inv_eq_iff_eq_mul).mp (by simpa [u,modelRotation] using he)).symm
      refine ⟨g*u,fun x => ?_⟩
      have hp := hu (σ x)
      calc modelRotation x*(g*u) = (modelRotation x*g)*u := by rw [mul_assoc]
        _ = g*(modelRotation (σ x)*u) := by rw [hg,mul_assoc]
        _ = (g*u)*modelRotation ((Equiv.swap i j * σ) x) := by rw [hp,mul_assoc]; rfl

private def rootPlanes {b : ℕ} : RootSubgroupIndex b → Fin b × Fin b
  | .positiveLong i | .negativeLong i => (i,i)
  | .difference i j _ | .positiveSum i j _ | .negativeSum i j _ => (i,j)

private theorem model_root_supported {b : ℕ} (r : RootSubgroupIndex b) (c : ZMod 2) :
    elt r c ∈ suppGroup (coords (rootPlanes r).1 ∪ coords (rootPlanes r).2) := by
  rw [mem_suppGroup,mat_elt]
  intro x y hx
  have hEntry {i j : Fin b} {a d : Fin b ⊕ Fin b}
      (ha : a ∈ coords i ∪ coords j) (hd : d ∈ coords i ∪ coords j)
      (hxy : ¬ (x ∈ coords i ∪ coords j ∧ y ∈ coords i ∪ coords j)) :
      (Matrix.single a d 1 : Matrix (Fin b ⊕ Fin b) _ (ZMod 2)) x y = 0 := by
    rw [Matrix.single_apply]
    by_cases he : a=x ∧ d=y
    · exact (hxy ⟨he.1 ▸ ha,he.2 ▸ hd⟩).elim
    · by_cases hax : a=x <;> by_cases hdy : d=y <;> simp_all [eq_comm]
  have hCoord {i j l : Fin b} (hl : l = i ∨ l = j) :
      Sum.inl l ∈ coords i ∪ coords j ∧ Sum.inr l ∈ coords i ∪ coords j := by
    rcases hl with rfl | rfl <;> simp [coords]
  rw [Matrix.add_apply,Matrix.smul_apply]
  suffices E (ZMod 2) r x y = 0 by simp [this]
  cases r with
  | positiveLong i =>
      exact hEntry (hCoord (Or.inl rfl)).1 (hCoord (Or.inl rfl)).2 hx
  | negativeLong i =>
      exact hEntry (hCoord (Or.inl rfl)).2 (hCoord (Or.inl rfl)).1 hx
  | difference i j hij =>
      change ¬ (x ∈ coords i ∪ coords j ∧ y ∈ coords i ∪ coords j) at hx
      simp only [E,Matrix.sub_apply]
      rw [hEntry (i := i) (j := j) (hCoord (Or.inl rfl)).1 (hCoord (Or.inr rfl)).1 hx,
        hEntry (i := i) (j := j) (hCoord (Or.inr rfl)).2 (hCoord (Or.inl rfl)).2 hx,sub_self]
  | positiveSum i j hij =>
      change ¬ (x ∈ coords i ∪ coords j ∧ y ∈ coords i ∪ coords j) at hx
      simp only [E,Matrix.add_apply]
      rw [hEntry (i := i) (j := j) (hCoord (Or.inl rfl)).1 (hCoord (Or.inr rfl)).2 hx,
        hEntry (i := i) (j := j) (hCoord (Or.inr rfl)).1 (hCoord (Or.inl rfl)).2 hx,add_zero]
  | negativeSum i j hij =>
      change ¬ (x ∈ coords i ∪ coords j ∧ y ∈ coords i ∪ coords j) at hx
      simp only [E,Matrix.add_apply]
      rw [hEntry (i := i) (j := j) (hCoord (Or.inl rfl)).2 (hCoord (Or.inr rfl)).1 hx,
        hEntry (i := i) (j := j) (hCoord (Or.inr rfl)).2 (hCoord (Or.inl rfl)).1 hx,add_zero]

private theorem model_root_commutes_long {b : ℕ} (r : RootSubgroupIndex b) (c : ZMod 2)
    {l : Fin b} (h₁ : l ≠ (rootPlanes r).1) (h₂ : l ≠ (rootPlanes r).2)
    (A : SL(2,ZMod 2)) : Commute (elt r c) (longBlock (ZMod 2) b l A) := by
  have hsub : coords l ⊆ (coords (rootPlanes r).1 ∪ coords (rootPlanes r).2)ᶜ := by
    intro x hx
    rcases mem_coords.mp hx with rfl | rfl
    · exact fun h => (inl_mem_union_iff.mp h).elim h₁ h₂
    · exact fun h => (inr_mem_union_iff.mp h).elim h₁ h₂
  refine commute_suppGroup_compl (mem_suppGroup.mp (model_root_supported r c)) ?_
  exact suppGroup_mono hsub (mem_suppGroup.mpr (isSupp_longBlock l A))

/-- The standard symplectic model has the coordinate system needed by
the binary low-degree argument. -/
def binarySymplecticBlockSystem (b : ℕ) : BinaryBlockSystem (Fin b) (StatedSp b (ZMod 2)) where
  a := modelRotation
  t := modelTwist
  cube i := by simp [modelRotation,←map_pow,binaryRotate_cube]
  cube_ne i h := binaryRotate_ne_one (longBlock_injective i (by simpa only [modelRotation,map_one] using h))
  invol i := by simp [modelTwist,←map_pow,binaryTwist_sq]
  commute_a i j := by
    rcases eq_or_ne i j with rfl | hij
    · exact Commute.refl _
    · exact commute_longBlock_longBlock hij _ _
  commute_t i j := by
    rcases eq_or_ne i j with rfl | hij
    · exact Commute.refl _
    · exact commute_longBlock_longBlock hij _ _
  sign i j := by
    by_cases h : i=j
    · subst j
      simp only [ite_true,modelRotation,modelTwist,←map_mul,←map_pow,binaryRotate_flip]
    · rw [if_neg h]
      exact (commute_longBlock_longBlock (Ne.symm h) _ _).eq
  perm := modelRotation_permute
  sparse := by
    classical
    let S : Set (StatedSp b (ZMod 2)) := {g | ∃ i j : Fin b, ∀ l : Fin b, l ≠ i → l ≠ j →
      Commute g (modelRotation l) ∧ Commute g (modelTwist l)}
    let H := Subgroup.closure S
    have he (r : RootSubgroupIndex b) (c : ZMod 2) : elt r c ∈ H :=
      Subgroup.subset_closure ⟨(rootPlanes r).1,(rootPlanes r).2,fun l hl₁ hl₂ =>
        ⟨model_root_commutes_long r c hl₁ hl₂ _,model_root_commutes_long r c hl₁ hl₂ _⟩⟩
    let u := equivStatedSp b (ZMod 2)
    have hP : H.comap u.toMonoidHom = ⊤ :=
      eq_top_of_root_subgroups _ fun r c => he r c.toAdd
    change H=⊤
    rw [eq_top_iff]
    intro g _
    obtain ⟨a,rfl⟩ := u.surjective g
    exact (show a ∈ H.comap u.toMonoidHom by rw [hP]; trivial)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
