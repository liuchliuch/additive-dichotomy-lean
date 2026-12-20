import AdditiveDichotomyRebuild.ActualMultiplicitySubspace
import AdditiveDichotomyRebuild.ScalarPrimeClassificationInterface
import AdditiveDichotomyRebuild.BoundedScalarPrimes

/-!
# Uniform bounds on scalar primes in physical multiplicity spaces

The projective data specify a subgroup, a surjection onto a nontrivial
label group of prime exponent, the exact scalar kernel and a nondegenerate
commutator pairing. The scalar bound uses the original number field of
the ambient matrices.

Evaluation at a nonzero vector of a simple representation embeds the
multiplicity space in the physical bulk. Assume the finite matrix groups
over a common number field preserve the bulk and commute there with the
action of `L`. Under the stated bound on the exceptional dimension,
the character estimate gives a single width threshold and a finite set
of candidate primes for all allowed types. Both the type and the
projective label group may vary with the width.
-/

namespace AdditiveDichotomyRebuild.ActualBulkScalarPrimes

open Representation ScalarRestrictionBridge ScalarPrimeClassificationInterface
open PerfectProjectiveCentralizer FormConventionBridge BoundedScalarPrimes
open ActualMultiplicitySubspace MutualCommutantMultiplicity
open BulkMultiplicityOccurrence FiniteCharacterMultiplicity FiniteCharacterAsymptotics
open GateSemantics Filter
open scoped Topology

noncomputable section

universe u

variable {F ι : Type*} [Field F] [CharZero F] [Algebra F ℂ]
variable [IsScalarTower ℚ F ℂ] [FiniteDimensional ℚ F]
variable [Fintype ι] [DecidableEq ι]

/-- Transparent actual matrix-group data, not a classification oracle.
Nontrivial labels are stored explicitly; the zero label group is excluded. -/
structure ProjectivePairingData
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule ℂ (ι → ℂ)) (hW : IsInvariant Δ W)
    (P : Type u) [CommGroup P] (p : ℕ) where
  nontrivial : Nontrivial P
  subgroup : Subgroup Δ
  labels : subgroup →* P
  surjective : Function.Surjective labels
  pairing : P →* P →* ℂˣ
  nondegenerate : ∀ x : P, (∀ y : P, pairing x y = 1) → x = 1
  exponent : ∀ x : P, x ^ p = 1
  scalarKernel : ∀ a : subgroup, labels a = 1 ↔ ∃ z : ℂˣ,
    finiteBasisRepresentation Δ W hW (a : Δ) = scalarMatrixUnit z
  commutator : ∀ a b : subgroup,
    groupCommutator (finiteBasisRepresentation Δ W hW (a : Δ))
      (finiteBasisRepresentation Δ W hW (b : Δ)) =
        scalarMatrixUnit (pairing (labels a) (labels b))

/-- The scalar prime inequality is obtained from the original F-matrices
and the actual pairing, rather than accepted as input. -/
theorem ProjectivePairingData.prime_bound
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) [Finite Δ]
    (W : Submodule ℂ (ι → ℂ)) (hW : IsInvariant Δ W)
    {P : Type u} [CommGroup P] {p : ℕ}
    (data : ProjectivePairingData Δ W hW P p) (hp : p.Prime)
    (hd : 0 < Module.finrank ℂ W) :
    (p : ℚ) - 1 ≤ (Module.finrank ℚ F : ℚ) * (Fintype.card ι : ℚ) /
      (Module.finrank ℂ W : ℚ) := by
  have := data.nontrivial
  exact (scalar_prime_bound_of_projective_pairing Δ W hW hd
    data.subgroup data.labels data.surjective data.pairing data.nondegenerate
    hp data.exponent data.scalarKernel data.commutator).2

/-- The large-subspace bound is independent of the ambient dimension.
Positive dimension is retained explicitly, with no zero-dimensional quotient. -/
theorem prime_bound_of_large_projective_subspace
    [Nonempty ι]
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) [Finite Δ]
    (W : Submodule ℂ (ι → ℂ)) (hW : IsInvariant Δ W)
    {P : Type u} [CommGroup P] {p : ℕ}
    (data : ProjectivePairingData Δ W hW P p) (hp : p.Prime)
    (hd : 0 < Module.finrank ℂ W) {q : ℚ} (hq : 0 < q)
    (hlarge : (q / 2) * (Fintype.card ι : ℚ) ≤ (Module.finrank ℂ W : ℚ)) :
    (p : ℚ) - 1 ≤ 2 * (Module.finrank ℚ F : ℚ) / q := by
  apply prime_bound_of_dimension_ratio hp.one_lt.le
    (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hd) hq hlarge
  exact data.prime_bound Δ W hW hp hd

/-- One finite set works for every matrix size, invariant subspace and
projective label group. Its membership criterion is the bound in
`SparseDegreeArithmetic.scalarPrimeCandidates`. -/
theorem exists_uniform_actual_prime_candidates (q : ℚ) (hq : 0 < q) :
    ∃ C : Finset ℕ,
      (∀ p : ℕ, p ∈ C ↔ p.Prime ∧
        (p : ℚ) - 1 ≤ 2 * (Module.finrank ℚ F : ℚ) / q) ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) [Finite Δ]
        (W : Submodule ℂ (ι → ℂ)) (hW : IsInvariant Δ W)
        (P : Type u) [CommGroup P] (p : ℕ),
        ProjectivePairingData Δ W hW P p → p.Prime →
        0 < Module.finrank ℂ W →
        (q / 2) * (Fintype.card ι : ℚ) ≤ (Module.finrank ℂ W : ℚ) → p ∈ C := by
  let C := (finite_scalar_prime_candidates (Module.finrank ℚ F : ℚ) q).toFinset
  have hC : ∀ p : ℕ, p ∈ C ↔ p.Prime ∧
      (p : ℚ) - 1 ≤ 2 * (Module.finrank ℚ F : ℚ) / q := by
    intro p
    simp only [C, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨C, hC, ?_⟩
  intro ι _ _ _ Δ _ W hW P _ p data hp hd hlarge
  exact (hC p).mpr ⟨hp,
    prime_bound_of_large_projective_subspace Δ W hW data hp hd hq hlarge⟩

/-- The source's near-dyadic equation, even when known only on a given
width sequence, yields a positive rational lower proportion eventually.
No asymptotics away from that sequence are introduced. -/
theorem eventually_large_of_near_dyadic
    (width dim : ℕ → ℕ) (e : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hform : ∀ᶠ k in atTop, (dim k : ℝ) = c * (2 : ℝ) ^ (width k) + e k)
    (herr : Tendsto (fun k => e k / (2 : ℝ) ^ (width k)) atTop (𝓝 0)) :
    ∃ q : ℚ, 0 < q ∧ ∀ᶠ k in atTop,
      0 < dim k ∧ (q / 2) * (2 : ℚ) ^ (width k) ≤ (dim k : ℚ) := by
  obtain ⟨q, hq0, hqc⟩ := exists_rat_btwn hc
  have hq : 0 < q := by exact_mod_cast hq0
  have hsmall : ∀ᶠ k in atTop, -c / 2 < e k / (2 : ℝ) ^ (width k) :=
    herr.eventually (lt_mem_nhds (by linarith : -c / 2 < 0))
  refine ⟨q, hq, ?_⟩
  filter_upwards [hform, hsmall] with k hk he
  have hpow : (0 : ℝ) < 2 ^ (width k) := by positivity
  have herror := (lt_div_iff₀ hpow).mp he
  have hlarge : ((q : ℝ) / 2) * 2 ^ (width k) ≤ (dim k : ℝ) := by
    nlinarith
  have hdim : (0 : ℝ) < dim k :=
    (mul_pos (by positivity : (0 : ℝ) < (q : ℝ) / 2) hpow).trans_le hlarge
  exact ⟨by exact_mod_cast hdim, by exact_mod_cast hlarge⟩

/-- The precise finite-prime conclusion at the opening of the source
reduction, for actual F-matrices and arbitrary actual width sequences.
Choosing width k = r + h*k specializes to the stated progression without
assuming a family or an error estimate at any other width. -/
theorem near_dyadic_actual_prime_candidates
    (width : ℕ → ℕ)
    (Δ : (k : ℕ) → Subgroup (Matrix.GeneralLinearGroup (Bits (width k)) F))
    [∀ k, Finite (Δ k)]
    (W : (k : ℕ) → Submodule ℂ (State (width k)))
    (hW : ∀ k, IsInvariant (Δ k) (W k))
    (e : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hform : ∀ᶠ k in atTop,
      (Module.finrank ℂ (W k) : ℝ) = c * (2 : ℝ) ^ (width k) + e k)
    (herr : Tendsto (fun k => e k / (2 : ℝ) ^ (width k)) atTop (𝓝 0)) :
    ∃ q : ℚ, 0 < q ∧ ∃ C : Finset ℕ,
      (∀ p : ℕ, p ∈ C ↔ p.Prime ∧
        (p : ℚ) - 1 ≤ 2 * (Module.finrank ℚ F : ℚ) / q) ∧
      ∀ᶠ k in atTop, 0 < Module.finrank ℂ (W k) ∧
        ∀ (P : Type u) [CommGroup P] (p : ℕ), p.Prime →
          ProjectivePairingData (Δ k) (W k) (hW k) P p → p ∈ C := by
  obtain ⟨q, hq, hlarge⟩ := eventually_large_of_near_dyadic width
    (fun k => Module.finrank ℂ (W k)) e hc hform herr
  obtain ⟨C, hC, hbound⟩ := exists_uniform_actual_prime_candidates (F := F) q hq
  refine ⟨q, hq, C, hC, ?_⟩
  filter_upwards [hlarge] with k hk
  refine ⟨hk.1, ?_⟩
  intro P _ p hp data
  apply hbound (Bits (width k)) (Δ k) (W k) (hW k) P p data hp hk.1
  simpa only [Bits, Bit, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] using hk.2

section PhysicalBulk

variable {L : Subgroup U2} [Fintype L]
variable {I : Type*} {U : I → Type*}
variable [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
variable [∀ i, FiniteDimensional ℂ (U i)]

omit [CharZero F] [IsScalarTower ℚ F ℂ] [FiniteDimensional ℚ F] in
/-- One rational dimension proportion for every actual evaluated physical
copy. Types may vary with width; only their own allowed character is tested.
The lower bound is derived from the checked physical Hom estimate. -/
theorem uniform_evaluated_physical_dimensions
    (τ : (i : I) → Representation ℂ L (U i)) [∀ i, IsIrreducible (τ i)]
    (E Q : (n : ℕ) → Subrepresentation (physicalRepresentation L n))
    (hEQ : ∀ n, IsCompl (E n).toSubmodule (Q n).toSubmodule)
    (D κ : ℝ) (d : ℕ) (hκ : κ < Real.log 2)
    (hE : ∀ᶠ n : ℕ in atTop, (Module.finrank ℂ (E n).toSubmodule : ℝ) ≤
      D * (Real.exp (κ * n) * (n : ℝ) ^ d))
    (Δ : (n : ℕ) → Subgroup (Matrix.GeneralLinearGroup (Bits n) F))
    (hQ : ∀ n, IsInvariant (Δ n) (Q n).toSubmodule)
    (hc : ∀ n, ActionsCommute (restrictedEnd (Δ n) (Q n).toSubmodule (hQ n))
      (Q n).toRepresentation) :
    ∃ q : ℚ, 0 < q ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ i : I, AllowedAt (τ i) n →
      ∀ v : U i, v ≠ 0 →
        0 < Module.finrank ℂ (evaluatedSubspace (Δ n) (Q n).toSubmodule
          (hQ n) (Q n).toRepresentation (hc n) (τ i) v) ∧
        (q / 2) * (2 : ℚ) ^ n ≤
          (Module.finrank ℂ (evaluatedSubspace (Δ n) (Q n).toSubmodule
            (hQ n) (Q n).toRepresentation (hc n) (τ i) v) : ℚ) := by
  obtain ⟨c, hc0, N, hN⟩ :=
    uniform_physical_bulk_occurrence_all_types τ E Q hEQ D κ d hκ hE
  obtain ⟨q, hq0, hqc⟩ := exists_rat_btwn hc0
  have hq : 0 < q := by exact_mod_cast hq0
  refine ⟨q, hq, N, ?_⟩
  intro n hn i hi v hv
  rw [finrank_evaluatedSubspace (Δ n) (Q n).toSubmodule (hQ n)
    (Q n).toRepresentation (hc n) (τ i) hv]
  have hlarge := (hN n hn i hi).1
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hdim : (0 : ℝ) < Module.finrank ℂ
      (IntertwiningMap (τ i) (Q n).toRepresentation) :=
    (mul_pos hc0 hp).trans_le hlarge
  constructor
  · exact_mod_cast hdim
  · have hcoeff : (q : ℝ) / 2 ≤ c := by linarith
    have hbound := (mul_le_mul_of_nonneg_right hcoeff hp.le).trans hlarge
    exact_mod_cast hbound

/-- A single finite set and threshold work across every allowed type and
width. The projective label type is quantified AFTER that choice, and may
therefore vary with both width and physical type. -/
theorem uniform_physical_bulk_scalar_prime_candidates
    (τ : (i : I) → Representation ℂ L (U i)) [∀ i, IsIrreducible (τ i)]
    (E Q : (n : ℕ) → Subrepresentation (physicalRepresentation L n))
    (hEQ : ∀ n, IsCompl (E n).toSubmodule (Q n).toSubmodule)
    (D κ : ℝ) (d : ℕ) (hκ : κ < Real.log 2)
    (hE : ∀ᶠ n : ℕ in atTop, (Module.finrank ℂ (E n).toSubmodule : ℝ) ≤
      D * (Real.exp (κ * n) * (n : ℝ) ^ d))
    (Δ : (n : ℕ) → Subgroup (Matrix.GeneralLinearGroup (Bits n) F))
    [∀ n, Finite (Δ n)]
    (hQ : ∀ n, IsInvariant (Δ n) (Q n).toSubmodule)
    (hc : ∀ n, ActionsCommute (restrictedEnd (Δ n) (Q n).toSubmodule (hQ n))
      (Q n).toRepresentation) :
    ∃ q : ℚ, 0 < q ∧ ∃ C : Finset ℕ,
      (∀ p : ℕ, p ∈ C ↔ p.Prime ∧
        (p : ℚ) - 1 ≤ 2 * (Module.finrank ℚ F : ℚ) / q) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ i : I, AllowedAt (τ i) n →
        ∀ (v : U i), v ≠ 0 → ∀ (P : Type u) [CommGroup P] (p : ℕ),
          p.Prime →
          ProjectivePairingData (Δ n)
            (evaluatedSubspace (Δ n) (Q n).toSubmodule (hQ n)
              (Q n).toRepresentation (hc n) (τ i) v)
            (evaluatedSubspace_invariant (Δ n) (Q n).toSubmodule (hQ n)
              (Q n).toRepresentation (hc n) (τ i) v) P p → p ∈ C := by
  obtain ⟨q, hq, N, hN⟩ :=
    uniform_evaluated_physical_dimensions τ E Q hEQ D κ d hκ hE Δ hQ hc
  obtain ⟨C, hC, hbound⟩ := exists_uniform_actual_prime_candidates (F := F) q hq
  refine ⟨q, hq, C, hC, N, ?_⟩
  intro n hn i hi v hv P _ p hp data
  obtain ⟨hd, hlarge⟩ := hN n hn i hi v hv
  apply hbound (Bits n) (Δ n) _ _ P p data hp hd
  simpa only [Bits, Bit, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] using hlarge

end PhysicalBulk
end
end AdditiveDichotomyRebuild.ActualBulkScalarPrimes
