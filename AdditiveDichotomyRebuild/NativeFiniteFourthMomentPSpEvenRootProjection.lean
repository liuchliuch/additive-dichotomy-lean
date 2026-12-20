import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenRadical
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRootBound

/-! The represented long-root average over an even field is non-scalar
in any faithful odd-dimensional action, in symplectic rank at least
three. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint
open CFSG.ClassicalGroups.Alternating CFSG.LocalAnalysis.ComponentInitial
open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open CFSG.ClassicalInvolution.Models.SymplecticPairs (gram)
open NativeExtraspecialOperatorBasis Module
open scoped Matrix BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private def leftVector {a : ℕ} {F : Type} [Field F] (i : Fin a) : LongRootSpace a F :=
  Pi.single (Sum.inl i) 1

private def rightVector {a : ℕ} {F : Type} [Field F] (i : Fin a) : LongRootSpace a F :=
  Pi.single (Sum.inr i) 1

private theorem left_form_left {F : Type} [Field F] {a : ℕ} (i j : Fin a) :
    spForm a F (leftVector i) (leftVector j) = 0 := by
  classical
  rw [spForm_apply]
  simp only [leftVector]
  rw [_root_.single_dotProduct,Matrix.mulVec_single]
  simp [gram]

private theorem left_form_right_ne {F : Type} [Field F] {a : ℕ}
    {i j : Fin a} (h : i ≠ j) :
    spForm a F (leftVector i) (rightVector j) = 0 := by
  classical
  rw [spForm_apply]
  simp only [leftVector,rightVector]
  rw [_root_.single_dotProduct,Matrix.mulVec_single]
  simp [gram,Matrix.one_apply,h]

private theorem right_form_left {F : Type} [Field F] [CharP F 2] {a : ℕ}
    (i j : Fin a) :
    spForm a F (rightVector i) (leftVector j) = if i=j then 1 else 0 := by
  classical
  rw [spForm_apply]
  simp only [leftVector,rightVector]
  rw [_root_.single_dotProduct,Matrix.mulVec_single]
  simp [gram,Matrix.one_apply,CharTwo.neg_eq]

private theorem statedSp_even_axis_derived_subgroup {F : Type} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (ha : 3 ≤ a) :
    ∃ w : LongRootSpace a F, w ≠ 0 ∧
      ∃ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup 2 P ∧
        ∃ f : P →* StatedSp a F,
          ∀ t : F, ∃ z : commutator P, f z.val = spTransvection w t := by
  classical
  let i : Fin a := ⟨0,by omega⟩
  let j : Fin a := ⟨1,by omega⟩
  let k : Fin a := ⟨2,by omega⟩
  let w : LongRootSpace a F := leftVector (F := F) i
  let u : LongRootSpace a F := leftVector (F := F) j
  let v : LongRootSpace a F := leftVector (F := F) k
  let x : LongRootSpace a F := rightVector (F := F) j
  let y : LongRootSpace a F := rightVector (F := F) k
  have hne : w ≠ 0 := by
    intro hz
    exact (one_ne_zero : (1 : F) ≠ 0)
      (by simpa [w,leftVector] using congrFun hz (Sum.inl i))
  have hIJ : i ≠ j := fun h => by
    have he := congrArg Fin.val h
    change 0=1 at he
    omega
  have hIK : i ≠ k := fun h => by
    have he := congrArg Fin.val h
    change 0=2 at he
    omega
  have hJK : j ≠ k := fun h => by
    have he := congrArg Fin.val h
    change 1=2 at he
    omega
  obtain ⟨P,hP,hPI,hZ⟩ := even_long_root_in_derived_two_group
    (spForm_isAlt (r:=a) (K:=F))
    (left_form_left i j) (left_form_left i k)
    (left_form_right_ne hIJ) (left_form_right_ne hIK) (left_form_left j k)
    (by rw [right_form_left]; simp)
    (by rw [right_form_left]; simp [hJK])
    (by rw [right_form_left]; simp)
  have hFin : Finite P := Finite.of_injective
    (fun g : P => Matrix.GeneralLinearGroup.toLin.symm g.val)
    (Matrix.GeneralLinearGroup.toLin.symm.injective.comp Subtype.val_injective)
  have hle : P ≤ (spLin a F).range := by
    rw [range_spLin,← CFSG.RankThree.PartOne.KCSpIsotypic.bilinIsometryGroup_eq_sesqUnitaryGroup]
    exact hPI
  let e := MonoidHom.ofInjective (f := spLin a F) spLin_injective
  let f := e.symm.toMonoidHom.comp (Subgroup.inclusion hle)
  refine ⟨w,hne,P,inferInstance,hFin,hP,f,?_⟩
  intro t
  obtain ⟨z,hz⟩ := hZ t
  refine ⟨z,spLin_injective ?_⟩
  have he : spLin a F (f z.val) = (z.val : LinearMap.GeneralLinearGroup F (LongRootSpace a F)) :=
    congrArg Subtype.val (e.apply_symm_apply (Subgroup.inclusion hle z.val))
  rw [he,spLin_spTransvection]
  exact hz

private theorem root_ne_one {F : Type} [Field F] {a : ℕ}
    {w : LongRootSpace a F} (hw : w ≠ 0) : spTransvection w 1 ≠ 1 := by
  intro h
  obtain ⟨v,hv⟩ : ∃ v, spForm a F v w ≠ 0 := by
    by_contra! h0
    exact hw (spForm_nondegenerate.2 w h0)
  have hh := congrArg (fun r : StatedSp a F => spEnd r v) h
  rw [spEnd_spTransvection,spEnd_one,Module.End.one_apply,one_mul,add_eq_left] at hh
  exact hw ((smul_eq_zero.mp hh).resolve_left hv)

/-- The actual average of a root in a represented derived 2-group
is not scalar in a faithful odd-dimensional representation. -/
theorem even_rootAverage_not_scalar_of_derived_two_group {G ι : Type*} {F P : Type}
    [Group G] [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [CharP F 2]
    [Group P] [Finite P] {a : ℕ}
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (β : StatedSp a F →* G) (hβ : Function.Injective β)
    (hOdd : Odd (Fintype.card ι)) (w : LongRootSpace a F) (hw : w ≠ 0)
    (hP : IsPGroup 2 P) (f : P →* StatedSp a F)
    (hroot : ∀ t : F, ∃ z : commutator P, f z.val = spTransvection w t) :
    ∀ c : ℂ, rootAverage ρ β w ≠ c • (1 : Mat ι) := by
  classical
  let τ := (MultiplicityBellForms.representation ρ).comp (β.comp f)
  have hO : Odd (finrank ℂ (ι → ℂ)) := by rwa [Module.finrank_fintype_fun_eq_card]
  obtain ⟨z,hz,hzfix⟩ := odd_degree_fixed_by_two_group_commutator hP τ hO
  have hfix (t : F) : (ρ (β (spTransvection w t))).val *ᵥ z = z := by
    obtain ⟨u,hu⟩ := hroot t
    have h := hzfix u.val u.property
    change (ρ (β (f u.val))).val *ᵥ z = z at h
    rwa [hu] at h
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAvg : rootAverage ρ β w *ᵥ z = z := by
    unfold rootAverage
    rw [Matrix.smul_mulVec,Matrix.sum_mulVec]
    simp only [hfix,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hcard,one_smul]
  let χ := longRootHom w
  let q (t : F) := (ρ (β (spTransvection w t))).val
  have hmul (t : F) : q 1 * q t = q (1+t) := by
    have h := χ.map_mul (Multiplicative.ofAdd 1) (Multiplicative.ofAdd t)
    change spTransvection w (1+t) = spTransvection w 1 * spTransvection w t at h
    dsimp only [q]
    rw [h,map_mul,map_mul]
    rfl
  have hrootAvg : q 1 * rootAverage ρ β w = rootAverage ρ β w := by
    unfold rootAverage
    change q 1 * ((Fintype.card F:ℂ)⁻¹ • ∑ t : F, q t) = _
    rw [Matrix.mul_smul,Finset.mul_sum]
    simp only [hmul]
    congr 1
    exact (Equiv.addLeft (1:F)).bijective.sum_comp q
  intro c hc
  rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec] at hAvg
  have hc1 : c=1 := smul_left_injective ℂ hz (hAvg.trans (one_smul ℂ z).symm)
  have hid : rootAverage ρ β w = 1 := by rw [hc,hc1,one_smul]
  rw [hid,Matrix.mul_one] at hrootAvg
  apply root_ne_one hw
  apply hβ
  apply hρ
  apply Subtype.ext
  simp only [map_one]
  change q 1 = (1 : Mat ι)
  exact hrootAvg

/-- A genuine base point in the symplectic point projector orbit has a
nonzero trace-free average for every odd-dimensional faithful action. -/
theorem exists_even_psp_rootAverage_not_scalar {G ι : Type*} {F : Type}
    [Group G] [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [CharP F 2]
    {a : ℕ} (ha : 3 ≤ a)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (β : StatedSp a F →* G) (hβ : Function.Injective β)
    (hOdd : Odd (Fintype.card ι)) :
    ∃ w : LongRootSpace a F, w ≠ 0 ∧
      ∀ c : ℂ, rootAverage ρ β w ≠ c • (1 : Mat ι) := by
  classical
  obtain ⟨w,hw,P,_,_,hP,f,hroot⟩ := statedSp_even_axis_derived_subgroup (F:=F) ha
  exact ⟨w,hw,even_rootAverage_not_scalar_of_derived_two_group ρ hρ β hβ hOdd w hw hP f hroot⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
