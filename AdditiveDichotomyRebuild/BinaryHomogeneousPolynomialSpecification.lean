import AdditiveDichotomyRebuild.BinaryIntegerPolynomial
import AdditiveDichotomyRebuild.Reconstruction.AlgebraicHorner

/-!
# Integer homogeneous Horner semantics

The coefficient list uses ascending degree order. An extra denominator
factor is retained, so a list of length `k` represents `d^k P(n/d)`.
This convention avoids a subtraction in the degree at the empty list.
-/
namespace AdditiveDichotomyRebuild.BinaryHomogeneousPolynomial

open BinaryIntegerPolynomial
open AdditiveDichotomyReconstruction.AlgebraicHorner

def homogeneousValue : List ℤ → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | c :: cs, n, d => c * d ^ (cs.length + 1) + n * homogeneousValue cs n d

theorem evalQ_eq_eval₂ (coeffs : List ℤ) (x : ℚ) :
    evalQ (coeffs.map (fun c : ℤ => (c : ℚ))) x =
      (coefficientPolynomial coeffs).eval₂ (Int.castRingHom ℚ) x := by
  induction coeffs with
  | nil => simp [evalQ, coefficientPolynomial]
  | cons c cs ih =>
      simp only [List.map_cons, evalQ, coefficientPolynomial, Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, ih]
      rfl

/-- Clearing the denominator is exact for every nonzero signed denominator. -/
theorem homogeneousValue_cast (coeffs : List ℤ) (n d : ℤ) (hd : d ≠ 0) :
    (homogeneousValue coeffs n d : ℚ) =
      (d : ℚ) ^ coeffs.length * evalQ (coeffs.map (fun c : ℤ => (c : ℚ))) ((n : ℚ) / d) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  induction coeffs with
  | nil => simp [homogeneousValue, evalQ]
  | cons c cs ih =>
      simp only [homogeneousValue, Int.cast_add, Int.cast_mul, Int.cast_pow, ih,
        List.length_cons, List.map_cons, evalQ, pow_succ]
      field_simp

theorem homogeneousValue_cast_polynomial (coeffs : List ℤ) (n d : ℤ) (hd : d ≠ 0) :
    (homogeneousValue coeffs n d : ℚ) =
      (d : ℚ) ^ coeffs.length *
        (coefficientPolynomial coeffs).eval₂ (Int.castRingHom ℚ) ((n : ℚ) / d) := by
  rw [homogeneousValue_cast coeffs n d hd, evalQ_eq_eval₂]

/-- A positive denominator preserves the nonpositive branch test exactly. -/
theorem homogeneousValue_nonpos_iff (coeffs : List ℤ) (n d : ℤ) (hd : 0 < d) :
    homogeneousValue coeffs n d ≤ 0 ↔
      evalQ (coeffs.map (fun c : ℤ => (c : ℚ))) ((n : ℚ) / d) ≤ 0 := by
  have hp : 0 < (d : ℚ) ^ coeffs.length := pow_pos (by exact_mod_cast hd) _
  have hc : (homogeneousValue coeffs n d : ℚ) ≤ 0 ↔ homogeneousValue coeffs n d ≤ 0 := by
    exact_mod_cast (Iff.rfl : homogeneousValue coeffs n d ≤ 0 ↔ homogeneousValue coeffs n d ≤ 0)
  rw [← hc, homogeneousValue_cast coeffs n d (ne_of_gt hd)]
  exact ⟨fun h => nonpos_of_mul_nonpos_right h hp,
    fun h => mul_nonpos_of_nonneg_of_nonpos hp.le h⟩

theorem homogeneousValue_pos_iff (coeffs : List ℤ) (n d : ℤ) (hd : 0 < d) :
    0 < homogeneousValue coeffs n d ↔
      0 < evalQ (coeffs.map (fun c : ℤ => (c : ℚ))) ((n : ℚ) / d) := by
  simpa only [not_le] using not_congr (homogeneousValue_nonpos_iff coeffs n d hd)

theorem homogeneousValue_nonneg_iff (coeffs : List ℤ) (n d : ℤ) (hd : 0 < d) :
    0 ≤ homogeneousValue coeffs n d ↔
      0 ≤ evalQ (coeffs.map (fun c : ℤ => (c : ℚ))) ((n : ℚ) / d) := by
  have hp : 0 < (d : ℚ) ^ coeffs.length := pow_pos (by exact_mod_cast hd) _
  have hc : (0 : ℚ) ≤ homogeneousValue coeffs n d ↔ 0 ≤ homogeneousValue coeffs n d := by
    exact_mod_cast (Iff.rfl : 0 ≤ homogeneousValue coeffs n d ↔ 0 ≤ homogeneousValue coeffs n d)
  rw [← hc, homogeneousValue_cast coeffs n d (ne_of_gt hd)]
  exact mul_nonneg_iff_of_pos_left hp

theorem homogeneousValue_neg_iff (coeffs : List ℤ) (n d : ℤ) (hd : 0 < d) :
    homogeneousValue coeffs n d < 0 ↔
      evalQ (coeffs.map (fun c : ℤ => (c : ℚ))) ((n : ℚ) / d) < 0 := by
  simpa only [not_le] using not_congr (homogeneousValue_nonneg_iff coeffs n d hd)

theorem homogeneousValue_zero_iff (coeffs : List ℤ) (n d : ℤ) (hd : d ≠ 0) :
    homogeneousValue coeffs n d = 0 ↔
      evalQ (coeffs.map (fun c : ℤ => (c : ℚ))) ((n : ℚ) / d) = 0 := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hc : (homogeneousValue coeffs n d : ℚ) = 0 ↔ homogeneousValue coeffs n d = 0 := by
    exact_mod_cast (Iff.rfl : homogeneousValue coeffs n d = 0 ↔ homogeneousValue coeffs n d = 0)
  rw [← hc, homogeneousValue_cast coeffs n d hd]
  simp only [mul_eq_zero, pow_ne_zero _ hdq, false_or]

end AdditiveDichotomyRebuild.BinaryHomogeneousPolynomial
