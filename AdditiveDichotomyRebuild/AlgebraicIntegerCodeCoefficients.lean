import AdditiveDichotomyRebuild.Reconstruction.AlgebraicHorner

/-!
# Clearing a fixed rational coefficient list with a positive denominator

The common denominator and integer coefficients are explicit finite
recursions. No supplied denominator, integrality witness, or sign
assumption is needed. Empty lists use denominator one.
-/
namespace AdditiveDichotomyRebuild.AlgebraicIntegerCode

open AdditiveDichotomyReconstruction.AlgebraicHorner

def commonDenominator : List ℚ → ℕ
  | [] => 1
  | a :: as => a.den * commonDenominator as

def integerCoefficients : List ℚ → List ℤ
  | [] => []
  | a :: as => a.num * (commonDenominator as : ℤ) ::
      (integerCoefficients as).map (fun z => (a.den : ℤ) * z)

def rationalCoefficients (p : List ℚ) : List ℚ :=
  (integerCoefficients p).map (fun z : ℤ => (z : ℚ))

theorem commonDenominator_pos (p : List ℚ) : 0 < commonDenominator p := by
  induction p with
  | nil => decide
  | cons a as ih => exact Nat.mul_pos a.den_pos ih

@[simp] theorem integerCoefficients_length (p : List ℚ) :
    (integerCoefficients p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [integerCoefficients, ih]

private theorem cast_scaled_coefficients (c : ℤ) (cs : List ℤ) :
    (cs.map (fun z => c * z)).map (fun z : ℤ => (z : ℚ)) =
      (cs.map (fun z : ℤ => (z : ℚ))).map (fun q => (c : ℚ) * q) := by
  simp only [List.map_map, Function.comp_def, Int.cast_mul]

/-- Every resulting coefficient is exactly the same positive scalar times
its original coefficient, not merely a polynomial with the same roots. -/
theorem rationalCoefficients_eq_map (p : List ℚ) :
    rationalCoefficients p = p.map (fun a => (commonDenominator p : ℚ) * a) := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      have ha : (a.den : ℚ) * a = (a.num : ℚ) := by
        calc
          (a.den : ℚ) * a = (a.den : ℚ) * ((a.num : ℚ) / a.den) :=
            congrArg (fun q : ℚ => (a.den : ℚ) * q) a.num_div_den.symm
          _ = (a.num : ℚ) := by field_simp
      change (integerCoefficients (a :: as)).map (fun z : ℤ => (z : ℚ)) = _
      rw [integerCoefficients, List.map_cons, cast_scaled_coefficients]
      change _ :: (rationalCoefficients as).map _ = _
      rw [ih]
      simp only [commonDenominator, List.map_cons, List.map_map, Function.comp_def, Nat.cast_mul,
        Int.cast_mul, Int.cast_natCast]
      congr 1
      · rw [mul_right_comm, ha]
      · congr 1
        funext q
        exact (mul_assoc _ _ _).symm

theorem evalQ_map_scale (p : List ℚ) (scale x : ℚ) :
    evalQ (p.map (fun a => scale * a)) x = scale * evalQ p x := by
  induction p with
  | nil => simp [evalQ]
  | cons a as ih =>
      simp only [List.map_cons, evalQ, ih]
      ring

theorem evalR_map_scale (p : List ℚ) (scale : ℚ) (x : ℝ) :
    evalR (p.map (fun a => scale * a)) x = (scale : ℝ) * evalR p x := by
  induction p with
  | nil => simp [evalR]
  | cons a as ih =>
      simp only [List.map_cons, evalR, Rat.cast_mul, ih]
      ring

theorem evalQ_integerCoefficients (p : List ℚ) (x : ℚ) :
    evalQ (rationalCoefficients p) x = (commonDenominator p : ℚ) * evalQ p x := by
  rw [rationalCoefficients_eq_map, evalQ_map_scale]

theorem polynomial_eval_integerCoefficients (p : List ℚ) (x : ℝ) :
    (polynomial (rationalCoefficients p)).eval x =
      (commonDenominator p : ℝ) * (polynomial p).eval x := by
  rw [rationalCoefficients_eq_map, eval_polynomial, evalR_map_scale, eval_polynomial]
  simp only [Rat.cast_natCast]

theorem evalQ_nonpos_iff (p : List ℚ) (x : ℚ) :
    evalQ (rationalCoefficients p) x ≤ 0 ↔ evalQ p x ≤ 0 := by
  have hp : (0 : ℚ) < commonDenominator p := by exact_mod_cast commonDenominator_pos p
  rw [evalQ_integerCoefficients]
  exact ⟨fun h => nonpos_of_mul_nonpos_right h hp,
    fun h => mul_nonpos_of_nonneg_of_nonpos hp.le h⟩

theorem evalQ_nonneg_iff (p : List ℚ) (x : ℚ) :
    0 ≤ evalQ (rationalCoefficients p) x ↔ 0 ≤ evalQ p x := by
  have hp : (0 : ℚ) < commonDenominator p := by exact_mod_cast commonDenominator_pos p
  rw [evalQ_integerCoefficients]
  exact mul_nonneg_iff_of_pos_left hp

theorem evalQ_pos_iff (p : List ℚ) (x : ℚ) :
    0 < evalQ (rationalCoefficients p) x ↔ 0 < evalQ p x := by
  simpa only [not_le] using not_congr (evalQ_nonpos_iff p x)

theorem evalQ_neg_iff (p : List ℚ) (x : ℚ) :
    evalQ (rationalCoefficients p) x < 0 ↔ evalQ p x < 0 := by
  simpa only [not_le] using not_congr (evalQ_nonneg_iff p x)

theorem polynomial_eval_zero_iff (p : List ℚ) (x : ℝ) :
    (polynomial (rationalCoefficients p)).eval x = 0 ↔ (polynomial p).eval x = 0 := by
  have hp : (commonDenominator p : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (commonDenominator_pos p))
  rw [polynomial_eval_integerCoefficients]
  simp only [mul_eq_zero, hp, false_or]

end AdditiveDichotomyRebuild.AlgebraicIntegerCode
