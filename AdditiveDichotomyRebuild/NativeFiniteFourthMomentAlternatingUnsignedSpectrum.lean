import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingUnsignedIncidence
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingIncidenceSpectrum

/-! The exact eigenspace dimensions of the unsigned Johnson operator
on the three-element subsets. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev SubsetVector (n k : ℕ) := SubsetsOfSize n k → ℂ

def unsignedSubsetUp (n k : ℕ) : SubsetVector n k →ₗ[ℂ] SubsetVector n (k + 1) :=
  Matrix.toLin' (unsignedSubsetIncidence n k)

def unsignedSubsetDown (n k : ℕ) : SubsetVector n (k + 1) →ₗ[ℂ] SubsetVector n k :=
  Matrix.toLin' (unsignedSubsetIncidence n k).transpose

def unsignedSubsetWalk (n : ℕ) : ∀ k : ℕ, Module.End ℂ (SubsetVector n k)
  | 0 => 0
  | k + 1 => (unsignedSubsetUp n k).comp (unsignedSubsetDown n k)

private theorem unsigned_incidence_base (n : ℕ) :
    (unsignedSubsetDown n 0).comp (unsignedSubsetUp n 0) = (n : ℂ) • LinearMap.id := by
  classical
  rw [unsignedSubsetDown, unsignedSubsetUp, ← Matrix.toLin'_mul, ← Matrix.toLin'_one,
    ← map_smul]
  congr 1
  ext s t
  have hs : s.val = ∅ := Finset.card_eq_zero.mp s.property
  have ht : t.val = ∅ := Finset.card_eq_zero.mp t.property
  have he : s = t := Subtype.ext (hs.trans ht.symm)
  subst t
  simp [unsignedSubsetIncidence, hs, Matrix.mul_apply, Matrix.one_apply,
    card_subsetsOfSize]

private theorem unsigned_incidence_step (n k : ℕ) (h : k ≤ n) :
    (unsignedSubsetDown n k).comp (unsignedSubsetUp n k) =
      unsignedSubsetWalk n k + ((n : ℂ) - 2 * (k : ℂ)) • LinearMap.id := by
  cases k with
  | zero => simpa [unsignedSubsetWalk] using unsigned_incidence_base n
  | succ k =>
    change _ = (unsignedSubsetUp n k).comp (unsignedSubsetDown n k) + _ 
    simp only [unsignedSubsetUp, unsignedSubsetDown, ← Matrix.toLin'_mul]
    have hc := congrArg Matrix.toLin' (unsignedSubsetIncidence_commutation n k h)
    simpa only [Nat.cast_add, Nat.cast_one, map_add, map_smul, Matrix.toLin'_one] using hc

private theorem finrank_subsetVector (n k : ℕ) : finrank ℂ (SubsetVector n k) = n.choose k := by
  rw [Module.finrank_fintype_fun_eq_card, card_subsetsOfSize]

private theorem zero_walk_eigenspace (n : ℕ) (μ : ℂ) :
    finrank ℂ ((unsignedSubsetWalk n 0).eigenspace μ) = if μ = 0 then 1 else 0 := by
  classical
  change finrank ℂ ((0 : Module.End ℂ (SubsetVector n 0)).eigenspace μ) = _
  by_cases h : μ = 0
  · subst μ
    rw [ite_eq_left rfl, show (0 : Module.End ℂ (SubsetVector n 0)).eigenspace 0 = ⊤ by
      ext x; simp [Module.End.mem_eigenspace_iff], finrank_top, finrank_subsetVector, Nat.choose_zero_right]
  · rw [ite_eq_right h, Submodule.finrank_eq_zero]
    apply eq_bot_iff.mpr
    intro x hx
    have he := Module.End.mem_eigenspace_iff.mp hx
    change 0 = μ • x at he
    simpa using (smul_eq_zero.mp he.symm).resolve_left h

private theorem shifted_unsigned_finrank (n k : ℕ) (hk : k ≤ n)
    (μ : ℂ) (hμ : μ ≠ 0) :
    finrank ℂ ((unsignedSubsetWalk n (k + 1)).eigenspace μ) =
      finrank ℂ ((unsignedSubsetWalk n k).eigenspace (μ - ((n : ℂ) - 2 * (k : ℂ)))) := by
  let c : ℂ := (n : ℂ) - 2 * (k : ℂ)
  let e := incidence_eigenspace_equiv (unsignedSubsetUp n k) (unsignedSubsetDown n k)
    (unsignedSubsetWalk n k) c (μ - c) (unsigned_incidence_step n k hk)
    (by rwa [sub_add_cancel])
  have he := e.finrank_eq.symm
  change finrank ℂ ((unsignedSubsetWalk n (k + 1)).eigenspace (μ - c + c)) =
    finrank ℂ ((unsignedSubsetWalk n k).eigenspace (μ - c)) at he
  rwa [sub_add_cancel] at he

private theorem new_unsigned_finrank (n k : ℕ) (hk : k ≤ n)
    (h : (unsignedSubsetWalk n k).eigenspace (-((n : ℂ) - 2 * (k : ℂ))) = ⊥) :
    finrank ℂ ((unsignedSubsetWalk n (k + 1)).eigenspace 0) = n.choose (k + 1) - n.choose k := by
  have h := incidence_finrank_zero (unsignedSubsetUp n k) (unsignedSubsetDown n k)
    (unsignedSubsetWalk n k) _ (unsigned_incidence_step n k hk) h
  simpa only [finrank_subsetVector, unsignedSubsetWalk] using h

private theorem unsigned_finrank_one (n : ℕ) (hn : 8 ≤ n) (μ : ℂ) :
    finrank ℂ ((unsignedSubsetWalk n 1).eigenspace μ) =
      if μ = (n : ℂ) then 1 else if μ = 0 then n - 1 else 0 := by
  have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hμ : μ = 0
  · subst μ
    have hz : (unsignedSubsetWalk n 0).eigenspace (-((n : ℂ) - 2 * (0 : ℕ))) = ⊥ := by
      rw [← Submodule.finrank_eq_zero, zero_walk_eigenspace]
      simp [hN]
    simpa [Ne.symm hN] using new_unsigned_finrank n 0 (by omega) hz
  · rw [shifted_unsigned_finrank n 0 (by omega) μ hμ, zero_walk_eigenspace]
    simp [hμ, sub_eq_zero]

private theorem unsigned_finrank_two (n : ℕ) (hn : 8 ≤ n) (μ : ℂ) :
    finrank ℂ ((unsignedSubsetWalk n 2).eigenspace μ) =
      if μ = 2 * ((n : ℂ) - 1) then 1 else if μ = (n : ℂ) - 2 then n - 1
      else if μ = 0 then n.choose 2 - n else 0 := by
  have hN : (n : ℝ) ≥ 8 := by exact_mod_cast hn
  have ha : (0 : ℂ) ≠ 2 * ((n : ℂ) - 1) := by
    intro h
    have h' := congrArg Complex.re h
    norm_num at h'
    linarith
  have hb : (0 : ℂ) ≠ (n : ℂ) - 2 := by
    intro h
    have h' := congrArg Complex.re h
    norm_num at h'
    linarith
  by_cases hμ : μ = 0
  · subst μ
    have h₁ : -((n : ℂ) - 2) ≠ n := by
      intro h
      have h' := congrArg Complex.re h
      norm_num at h'
      linarith
    have h₀ : -((n : ℂ) - 2) ≠ 0 := by simpa only [neg_ne_zero] using Ne.symm hb
    have hz : (unsignedSubsetWalk n 1).eigenspace (-((n : ℂ) - 2 * (1 : ℕ))) = ⊥ := by
      rw [← Submodule.finrank_eq_zero, unsigned_finrank_one n hn]
      simp only [Nat.cast_one, mul_one, ite_eq_right h₁, ite_eq_right h₀]
    simpa [ha,hb] using new_unsigned_finrank n 1 (by omega) hz
  · rw [shifted_unsigned_finrank n 1 (by omega) μ hμ, unsigned_finrank_one n hn]
    simp only [Nat.cast_one, mul_one, sub_eq_zero, sub_eq_iff_eq_add, zero_add,
      show (n : ℂ) + ((n : ℂ) - 2) = 2 * ((n : ℂ) - 1) by ring, ite_eq_right hμ]

/-- The four spectral dimensions of the unsigned triple operator.
The three nonconstant dimensions are the unsigned possibilities used in
the alternating-socle obstruction. -/
theorem unsignedTriple_finrank_eigenspace (n : ℕ) (hn : 8 ≤ n) (μ : ℂ) :
    finrank ℂ ((unsignedSubsetWalk n 3).eigenspace μ) =
      if μ = 3 * ((n : ℂ) - 2) then 1 else if μ = 2 * ((n : ℂ) - 3) then n - 1
      else if μ = (n : ℂ) - 4 then n.choose 2 - n
      else if μ = 0 then n.choose 3 - n.choose 2 else 0 := by
  have hN : (n : ℝ) ≥ 8 := by exact_mod_cast hn
  have ha : (0 : ℂ) ≠ 3 * ((n : ℂ) - 2) := by
    intro h
    have h' := congrArg Complex.re h
    norm_num at h'
    linarith
  have hb : (0 : ℂ) ≠ 2 * ((n : ℂ) - 3) := by
    intro h
    have h' := congrArg Complex.re h
    norm_num at h'
    linarith
  have hc : (0 : ℂ) ≠ (n : ℂ) - 4 := by
    intro h
    have h' := congrArg Complex.re h
    norm_num at h'
    linarith
  by_cases hμ : μ = 0
  · subst μ
    have h₃ : -((n : ℂ) - 4) ≠ 2 * ((n : ℂ) - 1) := by
      intro h
      have h' := congrArg Complex.re h
      norm_num at h'
      linarith
    have h₂ : -((n : ℂ) - 4) ≠ (n : ℂ) - 2 := by
      intro h
      have h' := congrArg Complex.re h
      norm_num at h'
      linarith
    have h₀ : -((n : ℂ) - 4) ≠ 0 := by simpa only [neg_ne_zero] using Ne.symm hc
    have hz : (unsignedSubsetWalk n 2).eigenspace (-((n : ℂ) - 2 * (2 : ℕ))) = ⊥ := by
      rw [← Submodule.finrank_eq_zero, unsigned_finrank_two n hn]
      norm_num only [Nat.cast_ofNat, show (2 : ℂ) * 2 = 4 by norm_num]
      simp only [ite_eq_right h₃, ite_eq_right h₂, ite_eq_right h₀]
    simpa [ha,hb,hc] using new_unsigned_finrank n 2 (by omega) hz
  · rw [shifted_unsigned_finrank n 2 (by omega) μ hμ, unsigned_finrank_two n hn]
    norm_num only [Nat.cast_ofNat]
    simp only [show (2 : ℂ) * 2 = 4 by norm_num, sub_eq_zero, sub_eq_iff_eq_add, zero_add,
      show 2 * ((n : ℂ) - 1) + ((n : ℂ) - 4) = 3 * ((n : ℂ) - 2) by ring,
      show (n : ℂ) - 2 + ((n : ℂ) - 4) = 2 * ((n : ℂ) - 3) by ring,
      ite_eq_right hμ]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
