import AdditiveDichotomyRebuild.NativeBinaryGLCocycleOmegaCoordinates
import CFSG.ClassicalGroups.Orthogonal.CharTwoTransvection

/-! The Levi and double exchanges belong to the standard split orthogonal
derived group. -/
namespace AdditiveDichotomyRebuild.NativeBinaryGLCocycle

open Matrix QuadraticMap
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.GroupTheory.GLnTwoSplitting (zmod_two_eq_zero_or_one zmod_two_add_self)
open scoped commutatorElement

noncomputable section

theorem coordinateLevi_elementary {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    coordinateLevi d (elementary i j hij) = eichler (splitForm d) (basisE i) (basisF j) := by
  have he : splitForm d (basisE i) = 0 := quadPlus_single _
  have hf : splitForm d (basisF j) = 0 := quadPlus_single _
  have hp : polar (splitForm d) (basisE i) (basisF j) = 0 := by
    rw [polar_single_inl_quadPlus]
    simp [basisF, hij]
  apply LinearEquiv.ext
  intro v
  rw [eichler_apply he hp, hf, zero_mul, add_zero,
    polar_comm _ v (basisE i), polar_single_inl_quadPlus,
    polar_comm _ v (basisF j), polar_single_inr_quadPlus]
  have hdual :
      dual d (elementary i j hij) (fun k => v (Sum.inr k)) =
        (fun k => v (Sum.inr k)) + Pi.single j (v (Sum.inr i)) :=
    congrArg Prod.snd (levi_elementary_apply i j hij (coordinateEquiv d v))
  funext k
  cases k with
  | inl k =>
      rw [coordinateLevi_inl, elementary_apply]
      by_cases hk : k = i <;>
        simp [basisE, basisF, Pi.smul_apply, smul_eq_mul, hk,
          sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  | inr k =>
      rw [coordinateLevi_inr, hdual]
      by_cases hk : k = j <;>
        simp [basisE, basisF, Pi.smul_apply, smul_eq_mul, hk]

/-- In characteristic two every invertible matrix is a product of elementary
transvections, because the only nonzero diagonal scalar is one. -/
private theorem binaryGL_induction {d : ℕ} (hd : 2 ≤ d) (P : BinaryGL d → Prop)
    (hone : P 1) (hElementary : ∀ (i j : Fin d) (hij : i ≠ j), P (elementary i j hij))
    (hmul : ∀ a b, P a → P b → P (a * b)) (g : BinaryGL d) : P g := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  let gSL : SpecialLinearGroup (Fin d) (ZMod 2) :=
    ⟨g.val, zmod_two_eq_one_of_ne_zero g.det_ne_zero⟩
  have hg : SpecialLinearGroup.toGL gSL = g := Units.ext rfl
  rw [← hg]
  refine SpecialLinearGroup.diagonal_transvection_induction'
    (fun A => P (SpecialLinearGroup.toGL A)) gSL ?_ ?_ ?_
  · intro i j hij c hc
    have hc' : c = 1 := zmod_two_eq_one_of_ne_zero hc
    subst c
    have hdiag : SpecialLinearGroup.diag2n hij 1 hc = 1 := by
      apply Subtype.ext
      rw [SpecialLinearGroup.diag2n_coe]
      simp
    simpa only [hdiag, map_one] using hone
  · intro i j hij a
    rcases zmod_two_eq_zero_or_one a with rfl | rfl
    · simpa only [SpecialLinearGroup.transvection_coeff_zero, map_one] using hone
    · have he : SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij 1) =
          elementary i j hij := Units.ext rfl
      simpa only [he] using hElementary i j hij
  · intro a b ha hb
    simpa only [map_mul] using hmul _ _ ha hb

theorem coordinateLevi_mem_omega {d : ℕ} (hd : 2 ≤ d) (g : BinaryGL d) :
    coordinateLevi d g ∈ splitOmega d := by
  refine binaryGL_induction hd (fun A => coordinateLevi d A ∈ splitOmega d) ?_ ?_ ?_ g
  · rw [map_one]
    exact Subgroup.one_mem _
  · intro i j hij
    rw [coordinateLevi_elementary i j hij]
    exact eichler_mem_elementaryGroup _ _ _
  · intro a b ha hb
    rw [map_mul]
    exact Subgroup.mul_mem _ ha hb

private def pairVector {d : ℕ} (i : Fin d) : CoordinateSpace d := basisE i + basisF i

private theorem pairVector_inl {d : ℕ} (i k : Fin d) :
    pairVector i (Sum.inl k) = if k = i then 1 else 0 := by
  simp [pairVector, basisE, basisF, Pi.single_apply]

private theorem pairVector_inr {d : ℕ} (i k : Fin d) :
    pairVector i (Sum.inr k) = if k = i then 1 else 0 := by
  simp [pairVector, basisE, basisF, Pi.single_apply]

private theorem pairVector_value {d : ℕ} (i : Fin d) : splitForm d (pairVector i) = 1 := by
  rw [pairVector, QuadraticMap.map_add (splitForm d), quadPlus_single, quadPlus_single,
    polar_single_inl_quadPlus]
  simp [basisF]

private theorem add_add_cancel_mod_two (a b : ZMod 2) : a + (a + b) = b := by
  rw [← add_assoc, zmod_two_add_self, zero_add]

private theorem reflect_pairVector {d : ℕ} (i : Fin d) :
    reflect (splitForm d) (pairVector i) = coordinateSwap ({i} : Finset (Fin d)) := by
  apply LinearEquiv.ext
  intro v
  rw [reflect_apply_of_map_eq_one (pairVector_value i) v]
  have hp : polar (splitForm d) v (pairVector i) = v (Sum.inr i) + v (Sum.inl i) := by
    rw [pairVector, polar_add_right, polar_comm _ v (basisE i), polar_single_inl_quadPlus,
      polar_comm _ v (basisF i), polar_single_inr_quadPlus]
  rw [hp]
  funext k
  cases k with
  | inl k =>
      by_cases hk : k = i
      · subst k
        simp [pairVector_inl, Pi.smul_apply, smul_eq_mul,
          add_comm (v (Sum.inr i)) (v (Sum.inl i)), add_add_cancel_mod_two]
      · simp [pairVector_inl, hk, Pi.smul_apply, smul_eq_mul]
  | inr k =>
      by_cases hk : k = i
      · subst k
        simp [pairVector_inr, Pi.smul_apply, smul_eq_mul, add_add_cancel_mod_two]
      · simp [pairVector_inr, hk, Pi.smul_apply, smul_eq_mul]

private theorem coordinateSwap_mul_singletons {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    coordinateSwap ({a} : Finset (Fin d)) * coordinateSwap {b} =
      coordinateDoubleSwap a b := by
  apply LinearEquiv.ext
  intro v
  funext k
  cases k with
  | inl k =>
      by_cases ha : k = a <;> by_cases hb : k = b <;> simp_all [LinearEquiv.mul_apply]
  | inr k =>
      by_cases ha : k = a <;> by_cases hb : k = b <;> simp_all [LinearEquiv.mul_apply]

private def permutePairs {d : ℕ} (p : Equiv.Perm (Fin d)) : CoordinateLinear d :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.sumCongr p p)

private theorem permutePairs_mem_orthogonal {d : ℕ} (p : Equiv.Perm (Fin d)) :
    permutePairs p ∈ TauCeti.QuadraticMap.orthogonalGroup (splitForm d) := by
  apply TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr
  intro v
  simp only [quadPlus_apply]
  change (∑ i, v (Sum.inl (p i)) * v (Sum.inr (p i))) = _
  exact Equiv.sum_comp p (fun i => v (Sum.inl i) * v (Sum.inr i))

private theorem permutePairs_swap_pairVector {d : ℕ} (a b : Fin d) :
    permutePairs (Equiv.swap a b) (pairVector a) = pairVector b := by
  have h (k : Fin d) : Equiv.swap a b k = a ↔ k = b := by
    constructor
    · intro hk
      exact (Equiv.swap a b).injective (hk.trans (Equiv.swap_apply_right a b).symm)
    · intro hk
      simpa only [hk] using Equiv.swap_apply_right a b
  funext k
  cases k with
  | inl k =>
      change pairVector a (Sum.inl (Equiv.swap a b k)) = _
      simp only [pairVector_inl, h]
  | inr k =>
      change pairVector a (Sum.inr (Equiv.swap a b k)) = _
      simp only [pairVector_inr, h]

theorem coordinateDoubleSwap_mem_omega {d : ℕ} (hd : 3 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    coordinateDoubleSwap a b ∈ splitOmega d := by
  let g := permutePairs (Equiv.swap a b)
  have hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup (splitForm d) := permutePairs_mem_orthogonal _
  have hc : ⁅reflect (splitForm d) (pairVector a), g⁆ = coordinateDoubleSwap a b := by
    rw [commutatorElement_def, reflect_inv, mul_assoc, mul_assoc, ← mul_assoc g,
      reflect_conj hg, show g (pairVector a) = pairVector b from permutePairs_swap_pairVector a b,
      reflect_pairVector, reflect_pairVector, coordinateSwap_mul_singletons hab]
  rw [← hc, splitOmega_eq_commutator hd]
  exact Subgroup.commutator_mem_commutator (reflect_mem_orthogonalGroup _ _) hg

end
end AdditiveDichotomyRebuild.NativeBinaryGLCocycle
