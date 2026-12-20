import AdditiveDichotomyRebuild.ScalarEigenvalueSeparable

/-!
# Finite-order scalar integrality and rational cyclotomic degree

A nonzero eigenvector of a finite-group element gives a power relation
for its eigenvalue. The monic polynomial `X ^ m - 1` then witnesses
integrality. This applies to a scalar subspace over an extension field
without requiring the subspace to descend to the base field.

The degree of a simple field extension equals the degree of the minimal
polynomial. Mathlib's cyclotomic minimal-polynomial theorem thus gives
rational degree p − 1 for a primitive root of prime order p. The group
element producing the scalar and the comparison of degrees over different
base fields enter separately.
-/

namespace AdditiveDichotomyRebuild
namespace FiniteOrderScalarArithmetic

open Polynomial

section MonicWitness

variable {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]

/-- The actual power polynomial is an integrality witness. Positivity is
essential: `X ^ 0 - 1` would be the zero polynomial. -/
theorem isIntegral_of_pow_eq_one {z : K} {m : ℕ}
    (hm : 0 < m) (hz : z ^ m = 1) : IsIntegral F z := by
  refine ⟨(X ^ m - 1 : F[X]),
    Polynomial.monic_X_pow_sub_one (Nat.ne_of_gt hm), ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_one, hz, sub_self]

/-- An existential finite-order witness suffices; no selected exact order
or primitivity of the scalar is needed for integrality. -/
theorem isIntegral_of_exists_pos_pow_eq_one {z : K}
    (hz : ∃ m : ℕ, 0 < m ∧ z ^ m = 1) : IsIntegral F z := by
  obtain ⟨m, hm, hpow⟩ := hz
  exact isIntegral_of_pow_eq_one hm hpow

end MonicWitness

section EigenvectorPowers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Iterating the actual endomorphism on an eigenvector multiplies by the
corresponding power of the scalar. No finite-dimensionality is required. -/
theorem end_pow_apply_of_eigenvector {T : Module.End K V}
    {z : K} {v : V} (heig : T v = z • v) (m : ℕ) :
    (T ^ m) v = z ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        (T ^ (m + 1)) v = T ((T ^ m) v) := by
          rw [pow_succ']; rfl
        _ = T (z ^ m • v) := by rw [ih]
        _ = z ^ m • T v := T.map_smul _ _
        _ = z ^ (m + 1) • v := by
          rw [heig, smul_smul, pow_succ]

/-- A finite-order operator forces its scalar on a nonzero eigenvector to
have the same power relation. The nonzero-vector condition is indispensable. -/
theorem pow_eq_one_of_end_pow_eq_one_of_eigenvector
    {T : Module.End K V} {z : K} {v : V} {m : ℕ}
    (hT : T ^ m = 1) (hv : v ≠ 0) (heig : T v = z • v) :
    z ^ m = 1 := by
  apply smul_left_injective K hv
  calc
    z ^ m • v = (T ^ m) v := (end_pow_apply_of_eigenvector heig m).symm
    _ = v := by rw [hT]; rfl
    _ = (1 : K) • v := (one_smul K v).symm

/-- Finite-order eigenvector scalars are integral over any base ring of
the scalar field. The vector need not lie in a base-defined subspace. -/
theorem isIntegral_of_end_pow_eq_one_of_eigenvector
    {F : Type*} [CommRing F] [Algebra F K]
    {T : Module.End K V} {z : K} {v : V} {m : ℕ}
    (hm : 0 < m) (hT : T ^ m = 1) (hv : v ≠ 0)
    (heig : T v = z • v) : IsIntegral F z := by
  exact isIntegral_of_pow_eq_one hm
    (pow_eq_one_of_end_pow_eq_one_of_eigenvector hT hv heig)

end EigenvectorPowers

section FiniteGroup

variable {H K V : Type*} [Group H] [Field K]
    [AddCommGroup V] [Module K V]

/-- The group cardinality is an explicit positive exponent when an
enumeration is available. The representation need not be faithful. -/
theorem pow_card_eq_one_of_eigenvector [Fintype H]
    (ρ : H →* Module.End K V) (g : H) {z : K} {v : V}
    (hv : v ≠ 0) (heig : ρ g v = z • v) :
    z ^ Fintype.card H = 1 := by
  have hρ : ρ g ^ Fintype.card H = 1 := by
    simpa only [map_pow, map_one] using congrArg ρ (pow_card_eq_one (x := g))
  exact pow_eq_one_of_end_pow_eq_one_of_eigenvector hρ hv heig

/-- Finiteness, not a chosen enumeration, supplies finite order of the
scalar on any one nonzero eigenvector. -/
theorem exists_pos_pow_eq_one_of_finiteGroup_eigenvector [Finite H]
    (ρ : H →* Module.End K V) (g : H) {z : K} {v : V}
    (hv : v ≠ 0) (heig : ρ g v = z • v) :
    ∃ m : ℕ, 0 < m ∧ z ^ m = 1 := by
  letI : Fintype H := Fintype.ofFinite H
  exact ⟨Fintype.card H, Fintype.card_pos,
    pow_card_eq_one_of_eigenvector ρ g hv heig⟩

/-- Integrality is derived from the actual finite group action. No
integrality or finite-order scalar premise is retained. -/
theorem isIntegral_of_finiteGroup_eigenvector
    {F : Type*} [CommRing F] [Algebra F K] [Finite H]
    (ρ : H →* Module.End K V) (g : H) {z : K} {v : V}
    (hv : v ≠ 0) (heig : ρ g v = z • v) : IsIntegral F z := by
  exact isIntegral_of_exists_pos_pow_eq_one
    (exists_pos_pow_eq_one_of_finiteGroup_eigenvector ρ g hv heig)

/-- A scalar restriction to a nontrivial *extension-field* subspace gives
integrality. `W` is a `K`-submodule; no `F`-form of it is assumed. Invariance
under the rest of the group is not needed for this particular conclusion. -/
theorem isIntegral_of_finiteGroup_scalar_subspace
    {F : Type*} [CommRing F] [Algebra F K] [Finite H]
    (ρ : H →* Module.End K V) (g : H) (W : Submodule K V)
    [Nontrivial W] {z : K}
    (hscalar : ∀ w : W, ρ g (w : V) = z • (w : V)) :
    IsIntegral F z := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hwV : (w : V) ≠ 0 := by
    intro hzero
    apply hw
    apply Subtype.ext
    exact hzero
  exact isIntegral_of_finiteGroup_eigenvector ρ g hwV (hscalar w)

end FiniteGroup

section SimpleExtension

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The extension is the actual intermediate field generated by `z`, not
an abstract replacement or a dimension supplied as a numeric assumption. -/
theorem adjoin_finrank_eq_minpoly_natDegree {z : K} (hz : IsIntegral F z) :
    Module.finrank F ↥(IntermediateField.adjoin F ({z} : Set K)) =
      (minpoly F z).natDegree := by
  exact IntermediateField.adjoin.finrank hz

/-- The same field-degree identification with integrality discharged by
the explicit finite-order relation. -/
theorem adjoin_finrank_eq_minpoly_natDegree_of_pow_eq_one
    {z : K} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    Module.finrank F ↥(IntermediateField.adjoin F ({z} : Set K)) =
      (minpoly F z).natDegree := by
  exact adjoin_finrank_eq_minpoly_natDegree (isIntegral_of_pow_eq_one hm hz)

/-- The polynomial multiplicity bound in terms of the simple extension
degree, assuming the stated divisibility by a power of the root factor. -/
theorem adjoin_finrank_mul_le_of_rootFactor_pow_dvd_charZero [CharZero F]
    {z : K} {p : F[X]} (hz : IsIntegral F z) (hp : p ≠ 0)
    (d : ℕ) (h : (X - C z : K[X]) ^ d ∣ p.map (algebraMap F K)) :
    Module.finrank F ↥(IntermediateField.adjoin F ({z} : Set K)) * d ≤
      p.natDegree := by
  rw [adjoin_finrank_eq_minpoly_natDegree hz]
  exact ScalarEigenvalueSeparable.minpoly_natDegree_mul_le_of_rootFactor_pow_dvd_charZero
    hz hp d h

/-- Finite order removes the last arithmetic premise from the preceding
field-degree bound. A scalar witness and multiplicity bridge remain separate. -/
theorem adjoin_finrank_mul_le_of_rootFactor_pow_dvd_finiteOrder_charZero
    [CharZero F] {z : K} {p : F[X]} {m : ℕ}
    (hm : 0 < m) (hz : z ^ m = 1) (hp : p ≠ 0)
    (d : ℕ) (h : (X - C z : K[X]) ^ d ∣ p.map (algebraMap F K)) :
    Module.finrank F ↥(IntermediateField.adjoin F ({z} : Set K)) * d ≤
      p.natDegree := by
  exact adjoin_finrank_mul_le_of_rootFactor_pow_dvd_charZero
    (isIntegral_of_pow_eq_one hm hz) hp d h

end SimpleExtension

section CyclotomicDegree

variable {K : Type*} [Field K] [CharZero K]

/-- Genuine rational cyclotomic arithmetic: the minimal polynomial of a
primitive root is the cyclotomic polynomial, whose degree is Euler's totient.
No irreducibility or degree equality is assumed. -/
theorem minpoly_rat_natDegree_eq_totient_of_isPrimitiveRoot
    {z : K} {m : ℕ} (hm : 0 < m) (hz : IsPrimitiveRoot z m) :
    (minpoly ℚ z).natDegree = Nat.totient m := by
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hz hm]
  exact Polynomial.natDegree_cyclotomic m ℚ

/-- In particular the rational degree of a primitive `p`th root is `p-1`,
including `p = 2`. Primitivity itself remains an actual input. -/
theorem minpoly_rat_natDegree_eq_prime_sub_one
    {z : K} {p : ℕ} (hp : p.Prime) (hz : IsPrimitiveRoot z p) :
    (minpoly ℚ z).natDegree = p - 1 := by
  rw [minpoly_rat_natDegree_eq_totient_of_isPrimitiveRoot hp.pos hz,
    Nat.totient_prime hp]

/-- The rational cyclotomic degree expressed as the finrank of the actual
simple intermediate field generated by the given primitive scalar. -/
theorem adjoin_rat_finrank_eq_prime_sub_one
    {z : K} {p : ℕ} (hp : p.Prime) (hz : IsPrimitiveRoot z p) :
    Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({z} : Set K)) = p - 1 := by
  rw [adjoin_finrank_eq_minpoly_natDegree
    (isIntegral_of_pow_eq_one (F := ℚ) hp.pos hz.pow_eq_one)]
  exact minpoly_rat_natDegree_eq_prime_sub_one hp hz

end CyclotomicDegree

end FiniteOrderScalarArithmetic
end AdditiveDichotomyRebuild
