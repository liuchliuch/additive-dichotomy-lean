import AdditiveDichotomyRebuild.ScalarEigenvalueDivisibility

/-!
# Simple roots and multiplicity descent in characteristic zero

For `z` integral over a field `F` of characteristic zero, irreducibility of
`minpoly F z` implies separability, which persists after extending scalars.
A Bézout identity then shows that the derivative is nonzero at `z`.

The divisibility equivalence and degree bound of `ScalarEigenvalueDivisibility`
therefore apply under `IsIntegral F z` alone in characteristic zero.
-/

namespace AdditiveDichotomyRebuild
namespace ScalarEigenvalueSeparable

open Polynomial

section SeparableRoot

variable {K : Type*} [Field K]

/-- A separable polynomial cannot vanish together with its derivative.

Evaluating the Bezout identity for the polynomial and its derivative at a
common root would give `0 = 1`. No multiplicity or nonzero derivative is
assumed in the separability-to-simple-root step. -/
theorem derivative_eval_ne_zero_of_separable_of_eval_eq_zero
    {p : K[X]} {z : K} (hsep : p.Separable) (hroot : p.eval z = 0) :
    p.derivative.eval z ≠ 0 := by
  obtain ⟨a, b, hab⟩ := (Polynomial.separable_def' p).mp hsep
  intro hderivative
  have hzero_one : (0 : K) = 1 := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      hroot, hderivative, mul_zero, zero_add] using
      congrArg (Polynomial.eval z) hab
  exact zero_ne_one hzero_one

end SeparableRoot

section CharacteristicZero

variable {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]

/-- Integrality makes the actual minimal polynomial irreducible. Over the
characteristic-zero base field, that irreducible polynomial is separable. -/
theorem minpoly_separable_charZero {z : K} (hz : IsIntegral F z) :
    (minpoly F z).Separable := by
  exact (minpoly.irreducible hz).separable

/-- Separability survives coefficient extension, even when the minimal
polynomial becomes reducible over the extension field. -/
theorem minpoly_map_separable_charZero {z : K} (hz : IsIntegral F z) :
    ((minpoly F z).map (algebraMap F K)).Separable := by
  exact (minpoly_separable_charZero hz).map

/-- The formerly explicit simple-root hypothesis is derived from
characteristic zero and integrality, using the actual minpoly root. -/
theorem minpoly_map_derivative_eval_ne_zero_charZero {z : K}
    (hz : IsIntegral F z) :
    ((minpoly F z).map (algebraMap F K)).derivative.eval z ≠ 0 := by
  have hroot : ((minpoly F z).map (algebraMap F K)).eval z = 0 := by
    exact Polynomial.dvd_iff_isRoot.mp
      (ScalarEigenvalueDivisibility.rootFactor_dvd_map_minpoly (F := F) z)
  exact derivative_eval_ne_zero_of_separable_of_eval_eq_zero
    (minpoly_map_separable_charZero hz) hroot

/-- The mapped minimal polynomial contains exactly one displayed copy of
the root factor, in characteristic zero. -/
theorem minpoly_simple_factor_exists_charZero {z : K}
    (hz : IsIntegral F z) :
    ∃ q : K[X],
      (minpoly F z).map (algebraMap F K) = (X - C z) * q ∧
      ¬ (X - C z : K[X]) ∣ q := by
  exact ScalarEigenvalueDivisibility.minpoly_simple_factor_exists
    (minpoly_map_derivative_eval_ne_zero_charZero hz)

/-- Root-factor powers descend to powers of the entire minimal polynomial
over a characteristic-zero base field. The simple-root condition is proved,
not added to the hypotheses. -/
theorem minpoly_pow_dvd_of_rootFactor_pow_dvd_charZero
    {z : K} {p : F[X]} (hz : IsIntegral F z)
    (d : ℕ) (h : (X - C z : K[X]) ^ d ∣ p.map (algebraMap F K)) :
    (minpoly F z) ^ d ∣ p := by
  exact ScalarEigenvalueDivisibility.minpoly_pow_dvd_of_rootFactor_pow_dvd
    (minpoly_map_derivative_eval_ne_zero_charZero hz) d h

/-- In characteristic zero the two power-divisibility tests agree for every
natural exponent, including zero, and also for the zero target polynomial. -/
theorem rootFactor_pow_dvd_map_iff_minpoly_pow_dvd_charZero
    {z : K} {p : F[X]} (hz : IsIntegral F z) (d : ℕ) :
    (X - C z : K[X]) ^ d ∣ p.map (algebraMap F K) ↔
      (minpoly F z) ^ d ∣ p := by
  exact ScalarEigenvalueDivisibility.rootFactor_pow_dvd_map_iff_minpoly_pow_dvd
    (minpoly_map_derivative_eval_ne_zero_charZero hz) d

/-- Integral roots with the same minimal polynomial have identical
root-power divisibility tests in characteristic zero. No separate derivative
condition is required for either root. -/
theorem rootFactor_pow_dvd_map_iff_of_same_minpoly_charZero
    {z w : K} {p : F[X]} (hz : IsIntegral F z) (hw : IsIntegral F w)
    (hmin : minpoly F z = minpoly F w) (d : ℕ) :
    (X - C z : K[X]) ^ d ∣ p.map (algebraMap F K) ↔
      (X - C w : K[X]) ^ d ∣ p.map (algebraMap F K) := by
  exact ScalarEigenvalueDivisibility.rootFactor_pow_dvd_map_iff_of_same_minpoly
    (minpoly_map_derivative_eval_ne_zero_charZero hz)
    (minpoly_map_derivative_eval_ne_zero_charZero hw) hmin d

/-- The characteristic-zero degree bound for a nonzero polynomial.
Its application to a characteristic polynomial and its interpretation
in terms of a simple extension require separate arguments. -/
theorem minpoly_natDegree_mul_le_of_rootFactor_pow_dvd_charZero
    {z : K} {p : F[X]} (hz : IsIntegral F z) (hp : p ≠ 0)
    (d : ℕ) (h : (X - C z : K[X]) ^ d ∣ p.map (algebraMap F K)) :
    (minpoly F z).natDegree * d ≤ p.natDegree := by
  exact ScalarEigenvalueDivisibility.minpoly_natDegree_mul_le_of_rootFactor_pow_dvd
    hp (minpoly_map_derivative_eval_ne_zero_charZero hz) d h

end CharacteristicZero

end ScalarEigenvalueSeparable
end AdditiveDichotomyRebuild
