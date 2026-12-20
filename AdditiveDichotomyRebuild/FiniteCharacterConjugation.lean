import AdditiveDichotomyRebuild.FiniteCharacterMultiplicity

/-!
# Conjugation of characters without a chosen unitary model

Finite-order complex endomorphisms are semisimple and have eigenvalues
of unit modulus. Computing the traces of an element and its inverse on
each eigenspace gives the inverse-conjugate character identity for every
finite-dimensional complex representation of a finite group.
-/

namespace AdditiveDichotomyRebuild.FiniteCharacterConjugation

open scoped BigOperators
open Module

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A positive finite order annihilates an endomorphism by a separable polynomial. -/
theorem semisimple_of_pow_eq_one (f : Module.End ℂ V) {m : ℕ} (hm : m ≠ 0)
    (hf : f ^ m = 1) : f.IsSemisimple := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := Polynomial.X ^ m - Polynomial.C (1 : ℂ))
  · exact (Polynomial.separable_X_pow_sub_C 1 (by exact_mod_cast hm) one_ne_zero).squarefree
  · simpa using sub_eq_zero.mpr hf

/-- Each genuine eigenvalue is a root of unity, without any norm hypothesis. -/
theorem eigenvalue_pow_eq_one (f : Module.End ℂ V) {m : ℕ} (hf : f ^ m = 1)
    {z : ℂ} (hz : f.HasEigenvalue z) : z ^ m = 1 := by
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  apply smul_left_injective (R := ℂ) hv.2
  change z ^ m • v = (1 : ℂ) • v
  rw [← hv.pow_apply, hf]
  simp

theorem eigenvalue_star_mul (f : Module.End ℂ V) {m : ℕ} (hm : m ≠ 0)
    (hf : f ^ m = 1) {z : ℂ} (hz : f.HasEigenvalue z) : star z * z = 1 := by
  have hnorm := Complex.norm_eq_one_of_pow_eq_one (eigenvalue_pow_eq_one f hf hz) hm
  calc
    star z * z = (‖z‖ ^ 2 : ℂ) := by
      simpa [mul_comm] using Complex.mul_conj' z
    _ = 1 := by simp [hnorm]

/-- The restriction to the genuine eigenspace acts as the actual scalar. -/
theorem restrict_eigenspace_eq_smul (f : Module.End ℂ V) (z : ℂ)
    (h : Set.MapsTo f (f.eigenspace z) (f.eigenspace z)) :
    f.restrict h = z • (1 : Module.End ℂ (f.eigenspace z)) := by
  ext v
  exact Module.End.mem_eigenspace_iff.mp v.property

/-- On the same eigenspace the inverse acts by the conjugate eigenvalue. -/
theorem restrict_inverse_eigenspace_eq_star_smul
    (f g : Module.End ℂ V) (hgf : g * f = 1) {m : ℕ} (hm : m ≠ 0)
    (hf : f ^ m = 1) {z : ℂ} (hz : f.HasEigenvalue z)
    (hg : Set.MapsTo g (f.eigenspace z) (f.eigenspace z)) :
    g.restrict hg = star z • (1 : Module.End ℂ (f.eigenspace z)) := by
  have hstar := eigenvalue_star_mul f hm hf hz
  ext v
  change g v.val = star z • v.val
  have he : f v.val = z • v.val := Module.End.mem_eigenspace_iff.mp v.property
  have hgv : z • g v.val = v.val := by
    calc
      z • g v.val = g (z • v.val) := (g.map_smul z v.val).symm
      _ = g (f v.val) := by rw [he]
      _ = v.val := by change (g * f) v.val = _; rw [hgf]; rfl
  calc
    g v.val = (star z * z) • g v.val := by rw [hstar, one_smul]
    _ = star z • (z • g v.val) := mul_smul _ _ _
    _ = star z • v.val := by rw [hgv]

variable [FiniteDimensional ℂ V]

/-- The finite-order inverse/conjugate trace identity, with no inner product
or unitary-presentation premise. -/
theorem trace_inverse_eq_star (f g : Module.End ℂ V)
    (hgf : g * f = 1) (hfg : f * g = 1) {m : ℕ} (hm : m ≠ 0)
    (hf : f ^ m = 1) : LinearMap.trace ℂ V g = star (LinearMap.trace ℂ V f) := by
  classical
  have hss := semisimple_of_pow_eq_one f hm hf
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.eigenspaces_iSupIndep hss.iSup_eigenspace_eq_top
  have hfinite : {z : ℂ | f.eigenspace z ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.eigenspaces_iSupIndep
  have hcomm : Commute f g := by change f * g = g * f; rw [hfg, hgf]
  have hmapsf : ∀ z : ℂ, Set.MapsTo f (f.eigenspace z) (f.eigenspace z) :=
    fun z => f.mapsTo_genEigenspace_of_comm (Commute.refl f) z 1
  have hmapsg : ∀ z : ℂ, Set.MapsTo g (f.eigenspace z) (f.eigenspace z) :=
    fun z => f.mapsTo_genEigenspace_of_comm hcomm z 1
  rw [LinearMap.trace_eq_sum_trace_restrict' hds hfinite hmapsg,
    LinearMap.trace_eq_sum_trace_restrict' hds hfinite hmapsf]
  simp only [star_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have heig : f.HasEigenvalue z := hfinite.mem_toFinset.mp hz
  rw [restrict_inverse_eigenspace_eq_star_smul f g hgf hm hf heig (hmapsg z),
    restrict_eigenspace_eq_smul f z (hmapsf z)]
  simp

variable {G : Type*} [Group G] [Finite G]

/-- The full source character identity for an arbitrary finite-dimensional
complex representation of a finite group. No concrete unitary model is required. -/
theorem character_inv_eq_star (τ : Representation ℂ G V) (a : G) :
    τ.character a⁻¹ = star (τ.character a) := by
  apply trace_inverse_eq_star (τ a) (τ a⁻¹)
  · rw [← map_mul, inv_mul_cancel, map_one]
  · rw [← map_mul, mul_inv_cancel, map_one]
  · exact (orderOf_pos a).ne'
  · rw [← map_pow, pow_orderOf_eq_one, map_one]


/-! ## The source's exact formula, now for every abstract complex module -/

open FiniteCharacterAsymptotics FiniteCharacterMultiplicity

variable {L : Subgroup U2} [Fintype L]

/-- The literal conjugated-character sum is the dimension of the actual
intertwiner space for every finite-dimensional complex representation. -/
theorem characterAverage_eq_multiplicity (τ : Representation ℂ L V) (n : ℕ) :
    characterAverage τ n = (Module.finrank ℂ (multiplicitySpace τ n) : ℂ) := by
  rw [← inverseCharacterAverage_eq_multiplicity]
  unfold characterAverage inverseCharacterAverage
  simp_rw [character_inv_eq_star]

/-- Source `rays:character-multiplicity`, with the original finite-lift and
allowed central-character hypotheses, and no chosen unitary model for τ.
The parameter ρ and error constant are constructed, not supplied. -/
theorem source_character_multiplicity_asymptotic (τ : Representation ℂ L V) :
    (∀ n : ℕ, characterAverage τ n =
      (Module.finrank ℂ (multiplicitySpace τ n) : ℂ)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 ∧ 0 ≤ remainderConstant τ ∧
      ∀ n : ℕ, AllowedAt τ n →
        ‖(Module.finrank ℂ (multiplicitySpace τ n) : ℂ) -
          ((Module.finrank ℂ V : ℂ) / Nat.card (projectiveImage L)) * 2 ^ n‖ ≤
          remainderConstant τ * ρ ^ n := by
  refine ⟨characterAverage_eq_multiplicity τ, ?_⟩
  obtain ⟨ρ, hρ0, hρ2, hC, hρ⟩ := characterAverage_asymptotic τ
  refine ⟨ρ, hρ0, hρ2, hC, ?_⟩
  intro n hn
  simpa only [characterAverage_eq_multiplicity] using hρ n hn

end
end AdditiveDichotomyRebuild.FiniteCharacterConjugation
