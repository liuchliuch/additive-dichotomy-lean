import AdditiveDichotomyRebuild.NativeEntryIntegrality
import AdditiveDichotomyRebuild.GenericMonomialSupport

/-!
# The arithmetic conclusion once actual Galois bounds are supplied

This is the final implication in `tensor:conservation-number`,
not a claim that its conjugate bounds have already been proved. Integrality
is derived from the actual tower; the remaining explicit premise bounds
ALL complex embeddings of its fixed normalized coefficient field.
-/

namespace AdditiveDichotomyRebuild.NativeConjugateCriterion

open GateSemantics ProjectiveTower NumberConservingTower NativeEntryIntegrality
open OneAxisNormalizerMonomial
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Each literal normalized native coefficient as an element of the same F. -/
def normalizedEntry (G : GateLibrary) (h : LibraryConservesNumber G)
    (a : Fin G.size) (y x : Bits (G.arity a)) : normalizedCoefficientField G h :=
  ⟨(vacuumNormalizedLibrary G h).matrix a y x,
    FixedNumberField.native_hasEntries (vacuumNormalizedLibrary G h) a y x⟩

@[simp] theorem normalizedEntry_coe (G : GateLibrary) (h : LibraryConservesNumber G)
    (a : Fin G.size) (y x : Bits (G.arity a)) :
    (normalizedEntry G h a y x : ℂ) =
      (vacuumNormalizedLibrary G h).matrix a y x := rfl

/-- No width-dependent replacement field is permitted in this hypothesis. -/
def AllNormalizedConjugatesBounded (G : GateLibrary) (h : LibraryConservesNumber G) : Prop :=
  ∀ (a : Fin G.size) (y x : Bits (G.arity a))
    (σ : normalizedCoefficientField G h →+* ℂ),
    ‖σ (normalizedEntry G h a y x)‖ ≤ 1

theorem normalizedEntry_isIntegral {G : GateLibrary}
    (h : LibraryConservesNumber G) (hf : AllWidthsProjectivelyFinite G)
    (a : Fin G.size) (y x : Bits (G.arity a)) :
    IsIntegral ℤ (normalizedEntry G h a y x) := by
  apply (isIntegral_algebraMap_iff (R := ℤ)
    (A := normalizedCoefficientField G h) (B := ℂ)).mp
  exact normalized_native_entry_isIntegral h hf a y x

/-- Kronecker's theorem is used with actual integer integrality and every
embedding, not just the original complex absolute value. -/
theorem normalizedEntry_pow_eq_one_of_conjugate_bound {G : GateLibrary}
    (h : LibraryConservesNumber G) (hf : AllWidthsProjectivelyFinite G)
    (hb : AllNormalizedConjugatesBounded G h)
    (a : Fin G.size) (y x : Bits (G.arity a))
    (hz : (vacuumNormalizedLibrary G h).matrix a y x ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ((vacuumNormalizedLibrary G h).matrix a y x) ^ m = 1 := by
  letI : NumberField (normalizedCoefficientField G h) :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hne : normalizedEntry G h a y x ≠ 0 := by
    intro he
    exact hz (congrArg (fun z : normalizedCoefficientField G h => (z : ℂ)) he)
  obtain ⟨m, hm, he⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one
    (normalizedCoefficientField G h) ℂ hne
    (normalizedEntry_isIntegral h hf a y x) (hb a y x)
  refine ⟨m, hm, ?_⟩
  have hc := congrArg (algebraMap (normalizedCoefficientField G h) ℂ) he
  simpa only [map_pow, map_one, IntermediateField.algebraMap_apply, normalizedEntry_coe] using hc

theorem norm_eq_one_of_positive_power {z : ℂ} {m : ℕ}
    (hm : 0 < m) (hz : z ^ m = 1) : ‖z‖ = 1 := by
  have he : ‖z‖ ^ m = (1 : ℝ) ^ m := by
    simpa only [norm_pow, norm_one, one_pow] using congrArg norm hz
  exact (pow_left_inj₀ (norm_nonneg z) zero_le_one (Nat.ne_of_gt hm)).mp he

/-- A unitary matrix with unit-modulus nonzero entries has actual monomial
support; row uniqueness is obtained from orthogonality, not assumed. -/
theorem monomial_of_nonzero_norm_one {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) (he : ∀ y x, U y x ≠ 0 → ‖U y x‖ = 1) :
    IsMonomialUnitary U := by
  classical
  apply monomial_of_column_unique hU
  intro x y z hy hz
  by_contra hyz
  have hpair : (∑ w ∈ ({y, z} : Finset (Bits n)), ‖U w x‖ ^ 2) ≤
      ∑ w : Bits n, ‖U w x‖ ^ 2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun w _ _ => sq_nonneg ‖U w x‖)
  rw [Finset.sum_pair hyz, he y x hy, he z x hz, hU.sum_norm_sq x] at hpair
  norm_num at hpair

theorem normalized_monomial_of_conjugate_bounds {G : GateLibrary}
    (h : LibraryConservesNumber G) (hf : AllWidthsProjectivelyFinite G)
    (hb : AllNormalizedConjugatesBounded G h) (a : Fin G.size) :
    IsMonomialUnitary ((vacuumNormalizedLibrary G h).matrix a) := by
  apply monomial_of_nonzero_norm_one ((vacuumNormalizedLibrary G h).unitary a)
  intro y x hxy
  obtain ⟨m, hm, hp⟩ := normalizedEntry_pow_eq_one_of_conjugate_bound h hf hb a y x hxy
  exact norm_eq_one_of_positive_power hm hp

/-- Restoring the vacuum phase does not change monomial support. -/
theorem native_monomial_of_conjugate_bounds {G : GateLibrary}
    (h : LibraryConservesNumber G) (hf : AllWidthsProjectivelyFinite G)
    (hb : AllNormalizedConjugatesBounded G h) (a : Fin G.size) :
    IsMonomialUnitary (G.matrix a) :=
  (normalized_isMonomialUnitary_iff h a).mp
    (normalized_monomial_of_conjugate_bounds h hf hb a)

theorem common_identity_frame_of_conjugate_bounds {G : GateLibrary}
    (h : LibraryConservesNumber G) (hf : AllWidthsProjectivelyFinite G)
    (hb : AllNormalizedConjugatesBounded G h) : SatisfiesMonomialCondition G := by
  refine ⟨identityFrame, ?_⟩
  intro a
  simpa only [inFrame_identity] using native_monomial_of_conjugate_bounds h hf hb a

end

end AdditiveDichotomyRebuild.NativeConjugateCriterion
