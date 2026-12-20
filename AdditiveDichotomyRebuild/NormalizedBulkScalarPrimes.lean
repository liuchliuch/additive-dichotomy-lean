import AdditiveDichotomyRebuild.ActualBulkScalarPrimes
import AdditiveDichotomyRebuild.FixedFieldLift

/-!
# Finite-prime bounds for the literal normalized source width groups

The original F in the preceding bridge is now the checked, width-independent
`normalizedCoefficientField G`; Delta is the literal `normalizedFieldWidthGroup`.
Projective finiteness supplies ordinary finiteness by the checked fixed-field
lift. Exact coefficient extension identifies the ambient action with the actual
normalized source width group, not only its projective image.

The remaining bulk invariance/commutation and classification pairing inputs
are still explicit. No descent of the evaluated complex subspace is assumed.
-/

namespace AdditiveDichotomyRebuild.NormalizedBulkScalarPrimes

open GateSemantics ProjectiveTower NativeDeterminantNormalization
open FixedNumberField FixedFieldLift ScalarRestrictionBridge
open Representation ActualMultiplicitySubspace ActualBulkScalarPrimes
open MutualCommutantMultiplicity FiniteCharacterMultiplicity FiniteCharacterAsymptotics
open Filter
open scoped Topology

noncomputable section

universe u

/-- Every ambient operator used in the bound is the literal action of an
actual element of the normalized source width group. -/
theorem normalizedAmbient_action_is_source_action (G : GateLibrary) (n : ℕ)
    (g : normalizedFieldWidthGroup G n) :
    ∃ a : widthGroup (normalizedLibrary G) n,
      ambientRepresentation (K := ℂ) (normalizedFieldWidthGroup G n) g =
        Matrix.toLin' ((a : AmbientGroup n) : QubitMatrix n) := by
  have hmem : extendUnitHom (normalizedCoefficientField G) n g ∈
      (normalizedFieldWidthGroup G n).map
        (extendUnitHom (normalizedCoefficientField G) n) :=
    ⟨g, g.property, rfl⟩
  rw [normalizedFieldWidthGroup_map_extend] at hmem
  exact ⟨⟨_, hmem⟩, rfl⟩

/-- Source-shaped near-dyadic finite-prime theorem for the actual normalized
library. Neither a number field nor a finite ordinary lift is an input. -/
theorem normalized_near_dyadic_prime_candidates
    (G : GateLibrary) (width : ℕ → ℕ)
    (hfinite : ∀ k, Finite (projectiveWidthGroup G (width k)))
    (W : (k : ℕ) → Submodule ℂ (State (width k)))
    (hW : ∀ k, IsInvariant (normalizedFieldWidthGroup G (width k)) (W k))
    (e : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hform : ∀ᶠ k in atTop,
      (Module.finrank ℂ (W k) : ℝ) = c * (2 : ℝ) ^ (width k) + e k)
    (herr : Tendsto (fun k => e k / (2 : ℝ) ^ (width k)) atTop (𝓝 0)) :
    ∃ q : ℚ, 0 < q ∧ ∃ C : Finset ℕ,
      (∀ p : ℕ, p ∈ C ↔ p.Prime ∧
        (p : ℚ) - 1 ≤ 2 * (Module.finrank ℚ (normalizedCoefficientField G) : ℚ) / q) ∧
      ∀ᶠ k in atTop, 0 < Module.finrank ℂ (W k) ∧
        ∀ (P : Type u) [CommGroup P] (p : ℕ), p.Prime →
          ProjectivePairingData (normalizedFieldWidthGroup G (width k))
            (W k) (hW k) P p → p ∈ C := by
  let : ∀ k, Finite (normalizedFieldWidthGroup G (width k)) :=
    fun k => normalizedFieldWidthGroup_finite G (width k) (hfinite k)
  exact near_dyadic_actual_prime_candidates width
    (fun k => normalizedFieldWidthGroup G (width k)) W hW e hc hform herr

/-- A single finite set for all actual physical bulk multiplicity copies
of the normalized library, with allowed L-types and labels varying by width.
The fixed field and finite original-matrix groups are constructed upstream. -/
theorem normalized_physical_bulk_prime_candidates
    (G : GateLibrary) (hfinite : ∀ n, Finite (projectiveWidthGroup G n))
    {L : Subgroup U2} [Fintype L]
    {I : Type*} {U : I → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, FiniteDimensional ℂ (U i)]
    (τ : (i : I) → Representation ℂ L (U i)) [∀ i, IsIrreducible (τ i)]
    (E Q : (n : ℕ) → Subrepresentation (physicalRepresentation L n))
    (hEQ : ∀ n, IsCompl (E n).toSubmodule (Q n).toSubmodule)
    (D κ : ℝ) (d : ℕ) (hκ : κ < Real.log 2)
    (hE : ∀ᶠ n : ℕ in atTop, (Module.finrank ℂ (E n).toSubmodule : ℝ) ≤
      D * (Real.exp (κ * n) * (n : ℝ) ^ d))
    (hQ : ∀ n, IsInvariant (normalizedFieldWidthGroup G n) (Q n).toSubmodule)
    (hc : ∀ n, ActionsCommute
      (restrictedEnd (normalizedFieldWidthGroup G n) (Q n).toSubmodule (hQ n))
      (Q n).toRepresentation) :
    ∃ q : ℚ, 0 < q ∧ ∃ C : Finset ℕ,
      (∀ p : ℕ, p ∈ C ↔ p.Prime ∧
        (p : ℚ) - 1 ≤ 2 * (Module.finrank ℚ (normalizedCoefficientField G) : ℚ) / q) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ i : I, AllowedAt (τ i) n →
        ∀ (v : U i), v ≠ 0 → ∀ (P : Type u) [CommGroup P] (p : ℕ),
          p.Prime →
          ProjectivePairingData (normalizedFieldWidthGroup G n)
            (evaluatedSubspace (normalizedFieldWidthGroup G n) (Q n).toSubmodule (hQ n)
              (Q n).toRepresentation (hc n) (τ i) v)
            (evaluatedSubspace_invariant (normalizedFieldWidthGroup G n)
              (Q n).toSubmodule (hQ n) (Q n).toRepresentation (hc n) (τ i) v)
            P p → p ∈ C := by
  let : ∀ n, Finite (normalizedFieldWidthGroup G n) :=
    fun n => normalizedFieldWidthGroup_finite G n (hfinite n)
  exact uniform_physical_bulk_scalar_prime_candidates τ E Q hEQ D κ d hκ hE
    (normalizedFieldWidthGroup G) hQ hc

end
end AdditiveDichotomyRebuild.NormalizedBulkScalarPrimes
