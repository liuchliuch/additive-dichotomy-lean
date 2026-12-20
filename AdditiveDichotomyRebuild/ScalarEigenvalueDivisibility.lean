import Mathlib

/-!
# Divisibility by powers of a minimal polynomial

Suppose the derivative of the minimal polynomial of `z` over `F` is nonzero
at `z` after extending coefficients. A polynomial over `F` is divisible by
`(minpoly F z) ^ d` exactly when its image in the extension is divisible by
`(X - C z) ^ d`. For nonzero polynomials this yields a degree bound in terms
of the root multiplicity.
-/

namespace AdditiveDichotomyRebuild
namespace ScalarEigenvalueDivisibility

section PowerDivisibility

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]

/-- A factor not divisible by the prime `a` cannot supply any of the required
copies of `a`. This is proved by repeated cancellation, without using a
factorization or multiplicity API. -/
theorem prime_pow_dvd_of_pow_dvd_mul_left {a b c : B}
    (ha : Prime a) (hab : ¬ a ∣ b) (n : ℕ) (h : a ^ n ∣ b * c) :
    a ^ n ∣ c := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
      have habc : a ∣ b * c := by
        apply dvd_trans _ h
        exact ⟨a ^ n, by rw [pow_succ]; ac_rfl⟩
      have hac : a ∣ c := (ha.dvd_or_dvd habc).resolve_left hab
      obtain ⟨u, hu⟩ := hac
      have hsmaller : a ^ n ∣ b * u := by
        obtain ⟨v, hv⟩ := h
        refine ⟨v, ?_⟩
        apply mul_left_cancel₀ ha.ne_zero
        calc
          a * (b * u) = b * c := by rw [hu]; ac_rfl
          _ = a ^ (n + 1) * v := hv
          _ = a * (a ^ n * v) := by rw [pow_succ]; ac_rfl
      obtain ⟨v, hv⟩ := ih hsmaller
      refine ⟨v, ?_⟩
      calc
        c = a * u := hu
        _ = a * (a ^ n * v) := by rw [hv]
        _ = a ^ (n + 1) * v := by rw [pow_succ]; ac_rfl

/-- Descent of prime powers along a ring homomorphism.

The hypotheses are elementary factor data: the prime `a` occurs exactly
once in the displayed factorization of `φ m`, and divisibility by `a` pulls
back to divisibility by `m`. The conclusion for every power is proved, not
assumed in the pullback hypothesis. -/
theorem power_divisibility_descends (φ : A →+* B) {m : A} {a q : B}
    (ha : Prime a) (hmap : φ m = a * q) (hq : ¬ a ∣ q)
    (hpull : ∀ p : A, a ∣ φ p → m ∣ p)
    {p : A} (n : ℕ) (h : a ^ n ∣ φ p) : m ^ n ∣ p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
      have hap : a ∣ φ p := by
        apply dvd_trans _ h
        exact ⟨a ^ n, by rw [pow_succ]; ac_rfl⟩
      obtain ⟨r, hr⟩ := hpull p hap
      have hsmaller : a ^ n ∣ q * φ r := by
        obtain ⟨s, hs⟩ := h
        refine ⟨s, ?_⟩
        apply mul_left_cancel₀ ha.ne_zero
        calc
          a * (q * φ r) = φ p := by rw [hr, map_mul, hmap]; ac_rfl
          _ = a ^ (n + 1) * s := hs
          _ = a * (a ^ n * s) := by rw [pow_succ]; ac_rfl
      have har : a ^ n ∣ φ r :=
        prime_pow_dvd_of_pow_dvd_mul_left ha hq n hsmaller
      obtain ⟨s, hs⟩ := ih har
      refine ⟨s, ?_⟩
      calc
        p = m * r := hr
        _ = m * (m ^ n * s) := by rw [hs]
        _ = m ^ (n + 1) * s := by rw [pow_succ]; ac_rfl

/-- Divisibility ascends in the opposite direction without a simplicity
assumption. A chosen factor of `φ m` supplies one factor at each power. -/
theorem power_divisibility_ascends (φ : A →+* B) {m p : A} {a : B}
    (hfactor : a ∣ φ m) (n : ℕ) (h : m ^ n ∣ p) : a ^ n ∣ φ p := by
  obtain ⟨q, hq⟩ := hfactor
  obtain ⟨r, hr⟩ := h
  refine ⟨q ^ n * φ r, ?_⟩
  rw [hr, map_mul, map_pow, hq, mul_pow]
  ac_rfl

end PowerDivisibility

section MinimalPolynomial

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

open Polynomial

/-- The linear root factor over the extension field is prime. -/
theorem rootFactor_prime (z : E) : Prime (X - C z : E[X]) :=
  (Polynomial.irreducible_X_sub_C z).prime

/-- Root-factor divisibility after mapping coefficients is exactly vanishing
under the base-field evaluation algebra homomorphism. -/
theorem rootFactor_dvd_map_iff {z : E} {p : F[X]} :
    (X - C z : E[X]) ∣ p.map (algebraMap F E) ↔ aeval z p = 0 := by
  rw [Polynomial.dvd_iff_isRoot]
  change (p.map (algebraMap F E)).eval z = 0 ↔ _
  rw [Polynomial.eval_map]
  rfl

/-- The one-factor pullback used in the descent theorem is the genuine
minimal-polynomial divisibility theorem. It does not assume any power
divisibility or degree bound. -/
theorem minpoly_dvd_of_rootFactor_dvd_map {z : E} {p : F[X]}
    (h : (X - C z : E[X]) ∣ p.map (algebraMap F E)) :
    minpoly F z ∣ p := by
  exact minpoly.dvd F z (rootFactor_dvd_map_iff.mp h)

/-- The minimal polynomial has the expected linear root factor over `E`. -/
theorem rootFactor_dvd_map_minpoly (z : E) :
    (X - C z : E[X]) ∣ (minpoly F z).map (algebraMap F E) := by
  apply rootFactor_dvd_map_iff.mpr
  exact minpoly.aeval F z

/-- A nonzero derivative at a root says precisely that, after extracting
one linear root factor, the quotient does not contain a second copy.

This direct product-rule argument avoids taking a root multiplicity as a
primitive object. -/
theorem rootFactor_not_dvd_quotient_of_derivative_ne_zero {z : E} {p q : E[X]}
    (hfactor : p = (X - C z) * q) (hsimple : p.derivative.eval z ≠ 0) :
    ¬ (X - C z : E[X]) ∣ q := by
  intro hdiv
  have hq : q.eval z = 0 := Polynomial.dvd_iff_isRoot.mp hdiv
  apply hsimple
  rw [hfactor, Polynomial.derivative_mul]
  simp [hq]

/-- Actual simple-factor data for the mapped minimal polynomial, obtained
from its vanishing and derivative value rather than assumed independently. -/
theorem minpoly_simple_factor_exists {z : E}
    (hsimple : ((minpoly F z).map (algebraMap F E)).derivative.eval z ≠ 0) :
    ∃ q : E[X],
      (minpoly F z).map (algebraMap F E) = (X - C z) * q ∧
      ¬ (X - C z : E[X]) ∣ q := by
  obtain ⟨q, hq⟩ := rootFactor_dvd_map_minpoly (F := F) z
  exact ⟨q, hq, rootFactor_not_dvd_quotient_of_derivative_ne_zero hq hsimple⟩

/-- If `z` is a simple root of its minimal polynomial after extending scalars,
divisibility by `(X - C z) ^ d` over the extension implies divisibility by
`(minpoly F z) ^ d` over the base field. -/
theorem minpoly_pow_dvd_of_rootFactor_pow_dvd {z : E} {p : F[X]}
    (hsimple : ((minpoly F z).map (algebraMap F E)).derivative.eval z ≠ 0)
    (d : ℕ) (h : (X - C z : E[X]) ^ d ∣ p.map (algebraMap F E)) :
    (minpoly F z) ^ d ∣ p := by
  obtain ⟨q, hq, hnot⟩ := minpoly_simple_factor_exists hsimple
  exact power_divisibility_descends (Polynomial.mapRingHom (algebraMap F E))
    (rootFactor_prime z) hq hnot
    (fun r hr => minpoly_dvd_of_rootFactor_dvd_map hr) d h

/-- The full equivalence of power divisibility tests. For a nonzero
polynomial, this is equality of its root multiplicity at `z` with the
exponent of `minpoly F z` over `F`, stated without a multiplicity API. -/
theorem rootFactor_pow_dvd_map_iff_minpoly_pow_dvd {z : E} {p : F[X]}
    (hsimple : ((minpoly F z).map (algebraMap F E)).derivative.eval z ≠ 0)
    (d : ℕ) :
    (X - C z : E[X]) ^ d ∣ p.map (algebraMap F E) ↔ (minpoly F z) ^ d ∣ p := by
  constructor
  · exact minpoly_pow_dvd_of_rootFactor_pow_dvd hsimple d
  · exact power_divisibility_ascends (Polynomial.mapRingHom (algebraMap F E))
      (rootFactor_dvd_map_minpoly (F := F) z) d

/-- Roots with the same minimal polynomial satisfy exactly the same
root-power divisibility tests when both are simple roots of that polynomial.
This is the equal-conjugate-multiplicity assertion needed in the source. -/
theorem rootFactor_pow_dvd_map_iff_of_same_minpoly {z w : E} {p : F[X]}
    (hz : ((minpoly F z).map (algebraMap F E)).derivative.eval z ≠ 0)
    (hw : ((minpoly F w).map (algebraMap F E)).derivative.eval w ≠ 0)
    (hmin : minpoly F z = minpoly F w) (d : ℕ) :
    (X - C z : E[X]) ^ d ∣ p.map (algebraMap F E) ↔
      (X - C w : E[X]) ^ d ∣ p.map (algebraMap F E) := by
  rw [rootFactor_pow_dvd_map_iff_minpoly_pow_dvd hz d,
    rootFactor_pow_dvd_map_iff_minpoly_pow_dvd hw d, hmin]

/-- The nonzero target hypothesis is essential: every polynomial power
divides zero, whereas `natDegree 0` is defined to be zero. -/
theorem natDegree_mul_le_of_pow_dvd {q p : F[X]} (hp : p ≠ 0)
    (d : ℕ) (h : q ^ d ∣ p) : q.natDegree * d ≤ p.natDegree := by
  have hdegree : (q ^ d).natDegree ≤ p.natDegree := by
    apply Polynomial.natDegree_le_of_dvd <;> assumption
  simpa [Polynomial.natDegree_pow, Nat.mul_comm] using hdegree

/-- The polynomial degree bound underlying `[F(z) : F] * d ≤ N`.

The field-degree identification and characteristic-polynomial hypotheses
are not smuggled in: this theorem only mentions a literal polynomial over
`F`, its nonzero condition, a simple mapped minimal polynomial, and the
specified power of its linear root factor. -/
theorem minpoly_natDegree_mul_le_of_rootFactor_pow_dvd {z : E} {p : F[X]}
    (hp : p ≠ 0)
    (hsimple : ((minpoly F z).map (algebraMap F E)).derivative.eval z ≠ 0)
    (d : ℕ) (h : (X - C z : E[X]) ^ d ∣ p.map (algebraMap F E)) :
    (minpoly F z).natDegree * d ≤ p.natDegree := by
  exact natDegree_mul_le_of_pow_dvd hp d
    (minpoly_pow_dvd_of_rootFactor_pow_dvd hsimple d h)

end MinimalPolynomial

end ScalarEigenvalueDivisibility
end AdditiveDichotomyRebuild
