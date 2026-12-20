import AdditiveDichotomyRebuild.DyadicSquareEstimation
import AdditiveDichotomyRebuild.BinaryDyadicSquareRoot

/-! The quantitative bridge from probability approximants to modulus
approximants. Negative numerical outputs are clipped only inside the target
specification already implemented by the actual dyadic square-root machine.
No new randomized computation or numerical algorithm is assumed. -/
namespace AdditiveDichotomyRebuild.DyadicSquareRootEstimation

open ComputationalBitModel DyadicSquareEstimation BinaryDyadicSquareRoot

/-- A squared input tolerance gives a linear square-root tolerance,
including approximate inputs that are negative. -/
theorem sqrt_perturbation {x y ε : ℝ} (hx : 0 ≤ x) (hε : 0 ≤ ε)
    (h : |y - x| ≤ ε ^ 2) : |Real.sqrt (max 0 y) - Real.sqrt x| ≤ ε := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hcliplo : x - ε ^ 2 ≤ max 0 y := (by linarith : x - ε ^ 2 ≤ y).trans (le_max_right _ _)
  have hcliphi : max 0 y ≤ x + ε ^ 2 := max_le (by nlinarith [sq_nonneg ε]) (by linarith)
  have hu := Real.sqrt_nonneg (max 0 y)
  have hv := Real.sqrt_nonneg x
  have hu2 := Real.sq_sqrt (le_max_left 0 y)
  have hv2 := Real.sq_sqrt hx
  apply abs_le_of_sq_le_sq _ hε
  by_cases hs : Real.sqrt (max 0 y) ≤ Real.sqrt x
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hs)]
  · nlinarith [mul_nonneg hv (sub_nonneg.mpr (le_of_not_ge hs))]

/-- A physical clock whose rounding error is at most `ε`, together with a
source error at most `ε²`, yields total error at most `2ε`. The source word
need only decode successfully; it need not be a canonical dyadic printing. -/
theorem approximates_sqrt {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 ≤ ε)
    (bits clock : Binary) (h : Approximates x (ε ^ 2) bits)
    (hc : (2 : ℝ) ^ (-(clock.length : ℤ)) ≤ ε) :
    Approximates (Real.sqrt x) (2 * ε) (outputSqrt (bits ++ block clock)) := by
  obtain ⟨d, hd, he⟩ := h
  obtain ⟨q, hq, _, _, hround⟩ := outputSqrt_on_decoded bits clock d hd
  refine ⟨q, hq, ?_⟩
  calc
    |q.value - Real.sqrt x| ≤
        |q.value - Real.sqrt (max 0 d.value)| + |Real.sqrt (max 0 d.value) - Real.sqrt x| :=
      abs_sub_le _ _ _
    _ ≤ ε + ε := add_le_add (hround.trans hc) (sqrt_perturbation hx hε he)
    _ = 2 * ε := by ring

def quadraticAccuracy (L : ℕ) : ℕ := 4 * L ^ 2 + 8 * L + 3

theorem quadraticAccuracy_tolerance (a L : ℕ) (ha : a ≤ L) :
    1 / ((quadraticAccuracy L : ℝ) + 1) ≤ (1 / (2 * ((a : ℝ) + 1))) ^ 2 := by
  rw [one_div_pow]
  apply one_div_le_one_div_of_le (by positivity)
  have ha' : (a : ℝ) ≤ (L : ℝ) := by exact_mod_cast ha
  have ha2 := pow_le_pow_left₀ (Nat.cast_nonneg a : (0 : ℝ) ≤ _) ha' 2
  simp only [quadraticAccuracy, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  nlinarith

theorem sqrt_perturbation_inverse_accuracy {x y : ℝ} (hx : 0 ≤ x) (a L : ℕ) (ha : a ≤ L)
    (h : |y - x| ≤ 1 / ((quadraticAccuracy L : ℝ) + 1)) :
    |Real.sqrt (max 0 y) - Real.sqrt x| ≤ 1 / (2 * ((a : ℝ) + 1)) :=
  sqrt_perturbation hx (by positivity) (h.trans (quadraticAccuracy_tolerance a L ha))

theorem approximates_sqrt_inverse_accuracy {x : ℝ} (hx : 0 ≤ x) (a : ℕ)
    (bits clock : Binary)
    (h : Approximates x ((1 / (2 * ((a : ℝ) + 1))) ^ 2) bits)
    (hc : (2 : ℝ) ^ (-(clock.length : ℤ)) ≤ 1 / (2 * ((a : ℝ) + 1))) :
    Approximates (Real.sqrt x) (1 / ((a : ℝ) + 1)) (outputSqrt (bits ++ block clock)) := by
  have ht : 2 * (1 / (2 * ((a : ℝ) + 1))) = 1 / ((a : ℝ) + 1) := by
    field_simp
  simpa only [ht] using approximates_sqrt hx (by positivity) bits clock h hc

/-- The concrete quadratic request used in the source estimator:
`A = 4L² + 8L + 3`, with `a ≤ L`, suffices for requested error `1/(a+1)`
after the actual finite square-root postprocessor. -/
theorem approximates_sqrt_quadratic_accuracy {x : ℝ} (hx : 0 ≤ x) (a L : ℕ) (ha : a ≤ L)
    (bits clock : Binary)
    (h : Approximates x (1 / ((quadraticAccuracy L : ℝ) + 1)) bits)
    (hc : (2 : ℝ) ^ (-(clock.length : ℤ)) ≤ 1 / (2 * ((a : ℝ) + 1))) :
    Approximates (Real.sqrt x) (1 / ((a : ℝ) + 1)) (outputSqrt (bits ++ block clock)) := by
  apply approximates_sqrt_inverse_accuracy hx a bits clock _ hc
  obtain ⟨d, hd, he⟩ := h
  exact ⟨d, hd, he.trans (quadraticAccuracy_tolerance a L ha)⟩

end AdditiveDichotomyRebuild.DyadicSquareRootEstimation
