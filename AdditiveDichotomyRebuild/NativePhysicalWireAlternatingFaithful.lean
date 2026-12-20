import AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
import AdditiveDichotomyRebuild.LocalAdjointProductRigidity
import AdditiveDichotomyRebuild.NativeExtraspecialProjectiveCentralizer
import CFSG.LieType.Steinberg.CentralExt.PerfectLift
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-! A large invariant physical sector retains a faithful projective
action of the actual wire alternating group. -/
namespace AdditiveDichotomyRebuild.NativePhysicalWireAlternatingFaithful

open GateSemantics ProjectiveTower NumberConservingTower
open NativeExtraspecialOperatorBasis LocalAdjointProductRigidity
open Matrix Module

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- On binary strings the alternating wire group is transitive on every
Hamming-weight class. An odd transporter is corrected by a transposition
of two input wires carrying the same bit. -/
theorem exists_alternating_wireAction_of_weight_eq {n : ℕ} (hn : 3 ≤ n)
    {x y : Bits n} (h : weight x = weight y) :
    ∃ p : alternatingGroup (Fin n), wireAction p.val x=y := by
  classical
  obtain ⟨p,hp⟩ := NativeCyclicChargeNormalizer.exists_wireAction_of_weight_eq h
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hPlus | hMinus
  · exact ⟨⟨p,hPlus⟩,hp⟩
  · have hNoninj : ¬ Function.Injective x := by
      intro hx
      have ht := Fintype.card_le_of_injective x hx
      change Fintype.card (Fin n) ≤ Fintype.card (Fin 2) at ht
      simp only [Fintype.card_fin] at ht
      omega
    obtain ⟨i,j,hSame,hij⟩ := Function.not_injective_iff.mp hNoninj
    let q := Equiv.swap i j
    have hq : wireAction q x=x := by
      funext k
      change x ((Equiv.swap i j).symm k)=x k
      rw [Equiv.symm_swap]
      rcases eq_or_ne k i with rfl | hki
      · rw [Equiv.swap_apply_left,hSame]
      rcases eq_or_ne k j with rfl | hkj
      · rw [Equiv.swap_apply_right,hSame]
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hEven : p*q ∈ alternatingGroup (Fin n) := by
      change Equiv.Perm.sign (p*q)=1
      simp [map_mul,hMinus,show Equiv.Perm.sign q = -1 from Equiv.Perm.sign_swap hij]
    refine ⟨⟨p*q,hEven⟩,?_⟩
    change wireAction p (wireAction q x)=y
    rwa [hq]

private theorem weight_le_width {n : ℕ} (x : Bits n) : weight x ≤ n := by
  calc
    weight x ≤ ∑ _ : Fin n, (1:ℕ) :=
      Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (x i).isLt)
    _ = n := by simp

private def weightIndex {n : ℕ} (x : Bits n) : Fin (n+1) :=
  ⟨weight x,Nat.lt_succ_of_le (weight_le_width x)⟩

private def weightRepresentative (n : ℕ) (k : Fin (n+1)) : Bits n := by
  classical
  exact if h : ∃ x : Bits n, weight x=k.val then h.choose else fun _ => 0

private theorem weightRepresentative_spec {n : ℕ} (x : Bits n) :
    weight (weightRepresentative n (weightIndex x))=weight x := by
  classical
  unfold weightRepresentative
  rw [dite_eq_left (show ∃ y : Bits n, weight y=(weightIndex x).val from ⟨x,rfl⟩)]
  exact (show ∃ y : Bits n, weight y=(weightIndex x).val from ⟨x,rfl⟩).choose_spec

private def sampleWeight (n : ℕ) : State n →ₗ[ℂ] (Fin (n+1) → ℂ) where
  toFun ψ k := ψ (weightRepresentative n k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Any linear injection into physically fixed states has dimension at
most the number of Hamming weights. -/
theorem finrank_le_of_alternating_wire_fixed {n : ℕ} (hn : 3 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (J : V →ₗ[ℂ] State n) (hJ : Function.Injective J)
    (hFix : ∀ (a : alternatingGroup (Fin n)) x,
      applyMatrix (physicalPermutation a.val) (J x)=J x) :
    finrank ℂ V ≤ n+1 := by
  have hConst (v : V) (x y : Bits n) (hxy : weight x=weight y) :
      J v x=J v y := by
    obtain ⟨a,ha⟩ := exists_alternating_wireAction_of_weight_eq hn hxy
    have h := congrFun (hFix a v) (wireAction a.val x)
    rw [applyMatrix_physicalPermutation,Equiv.symm_apply_apply] at h
    exact h.trans (congrArg (J v) ha)
  let f := (sampleWeight n).comp J
  have hf : Function.Injective f := by
    intro x y h
    apply hJ
    funext z
    have h' := congrFun h (weightIndex z)
    exact (hConst x (weightRepresentative n (weightIndex z)) z
      (weightRepresentative_spec z)).symm.trans (h'.trans
        (hConst y (weightRepresentative n (weightIndex z)) z (weightRepresentative_spec z)))
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    (LinearMap.finrank_le_finrank_of_injective hf)

private theorem project_ker_le_center {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (project (ι:=ι)).ker ≤ Subgroup.center (MatUnit ι) := by
  intro a ha
  have hq : (QuotientGroup.mk a : ProjectiveMatrixGroup ι) = 1 := MonoidHom.mem_ker.mp ha
  have hScalar : a ∈ NativeExtraspecialOperatorBasis.scalarSubgroup (ι:=ι) :=
    (QuotientGroup.eq_one_iff a).mp hq
  obtain ⟨c, rfl⟩ := hScalar
  exact Subgroup.mem_center_iff.mpr fun b => (FormConventionBridge.scalarMatrixUnit_commute c b).symm

/-- It is enough to supply the physical intertwining on even wire
permutations. The ordinary action has trivial scalar constituent
because the alternating wire group is perfect. -/
theorem projective_physical_alternating_injective_of_alternating {n : ℕ} (hn : 5 ≤ n)
    {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
    (ρ : Γ →* MatUnit ι) (wire : alternatingGroup (Fin n) →* Γ)
    (J : (ι → ℂ) →ₗ[ℂ] State n) (hJ : Function.Injective J)
    (hEquiv : ∀ p x, J ((ρ (wire p)).val *ᵥ x)=applyMatrix (physicalPermutation p.val) (J x))
    (hd : n+1 < Fintype.card ι) :
    Function.Injective (project.comp (ρ.comp wire)) := by
  let T := alternatingGroup (Fin n)
  letI : IsSimpleGroup T := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; exact hn)
  letI : Group.IsPerfect T := ⟨commutator_alternatingGroup_eq_top (by simpa using hn)⟩
  let α : T →* MatUnit ι := ρ.comp wire
  let f : T →* ProjectiveMatrixGroup ι := project.comp α
  apply (MonoidHom.ker_eq_bot_iff f).mp
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h | h
  · exact h
  · exfalso
    have hProj : (project (ι:=ι)).comp α=(project (ι:=ι)).comp (1 : T →* MatUnit ι) := by
      ext a
      change f a=project (1 : MatUnit ι)
      rw [map_one]
      exact MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top a : a ∈ f.ker)
    have ha : α=1 := CFSG.LieType.Steinberg.eq_of_comp_eq_of_isPerfect project_ker_le_center hProj
    have hOrd (a : T) : ρ (wire a)=1 := DFunLike.congr_fun ha a
    have hFix (a : T) (x : ι→ℂ) : applyMatrix (physicalPermutation a.val) (J x)=J x := by
      simpa only [hOrd a,Units.val_one,Matrix.one_mulVec] using (hEquiv a x).symm
    have hdim := finrank_le_of_alternating_wire_fixed (by omega : 3 ≤ n) J hJ hFix
    rw [Module.finrank_fintype_fun_eq_card] at hdim
    exact hd.not_ge hdim

/-- The projective image of the literal even wire permutations embeds
on every stable physical sector of dimension above the fixed-space bound. -/
theorem projective_physical_alternating_injective {n : ℕ} (hn : 5 ≤ n)
    {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
    (ρ : Γ →* MatUnit ι) (wire : Equiv.Perm (Fin n) →* Γ)
    (J : (ι → ℂ) →ₗ[ℂ] State n) (hJ : Function.Injective J)
    (hEquiv : ∀ p x, J ((ρ (wire p)).val *ᵥ x)=applyMatrix (physicalPermutation p) (J x))
    (hd : n+1 < Fintype.card ι) :
    Function.Injective (project.comp (ρ.comp (wire.comp (alternatingGroup (Fin n)).subtype))) :=
  projective_physical_alternating_injective_of_alternating hn ρ _ J hJ
    (fun a x => hEquiv a.val x) hd

/-- It is enough to give the Euclidean intertwining on the even wire
permutations. -/
theorem projective_physical_alternating_injective_of_alternating_euclidean {n : ℕ} (hn : 5 ≤ n)
    {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
    (ρ : Γ →* MatUnit ι) (wire : alternatingGroup (Fin n) →* Γ)
    (J : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ (Bits n)) (hJ : Function.Injective J)
    (hEquiv : ∀ p x, J ((ρ (wire p)).val.toEuclideanLin x) =
      (physicalPermutation p.val).toEuclideanLin (J x))
    (hd : n+1 < Fintype.card ι) :
    Function.Injective (project.comp (ρ.comp wire)) := by
  let e := WithLp.linearEquiv 2 ℂ (ι→ℂ)
  let f := WithLp.linearEquiv 2 ℂ (Bits n→ℂ)
  apply projective_physical_alternating_injective_of_alternating hn ρ wire
    (f.toLinearMap.comp (J.comp e.symm.toLinearMap)) (f.injective.comp (hJ.comp e.symm.injective)) _ hd
  intro p x
  exact congrArg f (hEquiv p (e.symm x))

/-- Euclidean coordinate version for actual charge-subspace inclusions. -/
theorem projective_physical_alternating_injective_euclidean {n : ℕ} (hn : 5 ≤ n)
    {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
    (ρ : Γ →* MatUnit ι) (wire : Equiv.Perm (Fin n) →* Γ)
    (J : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ (Bits n)) (hJ : Function.Injective J)
    (hEquiv : ∀ p x, J ((ρ (wire p)).val.toEuclideanLin x) =
      (physicalPermutation p).toEuclideanLin (J x))
    (hd : n+1 < Fintype.card ι) :
    Function.Injective (project.comp (ρ.comp (wire.comp (alternatingGroup (Fin n)).subtype))) :=
  projective_physical_alternating_injective_of_alternating_euclidean hn ρ _ J hJ
    (fun a x => hEquiv a.val x) hd

/-- The actual permutation generators as elements of the original
width group. -/
def widthGroupWirePermutation (G : GateLibrary) (n : ℕ) :
    Equiv.Perm (Fin n) →* widthGroup G n :=
  (physicalPermutationHom n).codRestrict _ (physicalPermutation_mem_widthGroup G)

/-- Retain the literal projective image in the exact sector range. -/
def projectiveWireAlternatingInRange {n : ℕ} {Γ ι : Type*} [Group Γ]
    [Fintype ι] [DecidableEq ι] (ρ : Γ →* MatUnit ι)
    (wire : alternatingGroup (Fin n) →* Γ) :
    alternatingGroup (Fin n) →* (project.comp ρ).range :=
  (project.comp ρ).rangeRestrict.comp wire

theorem projectiveWireAlternatingInRange_injective {n : ℕ} {Γ ι : Type*}
    [Group Γ] [Fintype ι] [DecidableEq ι] (ρ : Γ →* MatUnit ι)
    (wire : alternatingGroup (Fin n) →* Γ) (h : Function.Injective (project.comp (ρ.comp wire))) :
    Function.Injective (projectiveWireAlternatingInRange ρ wire) :=
  fun _ _ hh => h (congrArg Subtype.val hh)

end
end AdditiveDichotomyRebuild.NativePhysicalWireAlternatingFaithful
