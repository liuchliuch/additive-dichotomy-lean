import AdditiveDichotomyRebuild.BinaryDyadicArithmetic
import AdditiveDichotomyRebuild.RandomizedBitMachineComposition

/-! Certified deterministic squaring of actual randomized dyadic outputs.
Successful amplitude approximants are squared by the real finite machine,
with all malformed outputs retained as failures of the source event.
-/
namespace AdditiveDichotomyRebuild.DyadicSquareEstimation

open ComputationalBitModel BinaryDyadicArithmetic
noncomputable section

def Approximates (x ε : ℝ) (bits : Binary) : Prop :=
  ∃ d : ComputationalBitModel.Dyadic, dyadicCodec.decode bits = some d ∧ |d.value - x| ≤ ε

theorem square_error {x y ε : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1/4) (hxy : |x-y| ≤ ε) :
    |x^2-y^2| ≤ 3*ε := by
  obtain ⟨hl,hu⟩ := abs_le.mp hxy
  have hsum : |x+y| ≤ 3 := by
    apply abs_le.mpr
    constructor <;> linarith
  calc
    |x^2-y^2| = |x-y| * |x+y| := by rw [← abs_mul]; congr 1; ring
    _ ≤ ε*3 := mul_le_mul hxy hsum (abs_nonneg _) hε0
    _ = _ := by ring

theorem square_error_inverse_accuracy {x y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (a : ℕ) (hxy : |x-y| ≤ 1 / (4*((a:ℝ)+1))) :
    |x^2-y^2| ≤ 1 / ((a:ℝ)+1) := by
  have ha : (0:ℝ) < (a:ℝ)+1 := by positivity
  have he : (1:ℝ)/(4*((a:ℝ)+1)) ≤ 1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have han : (0:ℝ) ≤ (a:ℝ) := Nat.cast_nonneg a
    nlinarith
  have h := square_error hy0 hy1 (by positivity) he hxy
  apply h.trans
  apply (le_div_iff₀ ha).mpr
  field_simp
  norm_num

theorem approximates_square {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (a : ℕ) (bits : Binary)
    (h : Approximates y (1/(4*((a:ℝ)+1))) bits) :
    Approximates (y^2) (1/((a:ℝ)+1)) (squareOutput bits) := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨square d,squareOutput_decode bits d hd,?_⟩
  rw [square_value]
  exact square_error_inverse_accuracy hy0 hy1 a he

theorem square_success_probability (A : RandomizedBitAlgorithm) (request : Binary)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (a : ℕ) :
    fairProbability (A.coins.eval request.length)
        (fun seed => Approximates y (1/(4*((a:ℝ)+1))) (A.output request seed)) ≤
      fairProbability ((A.postprocess bitPolyTime_squareOutput).coins.eval request.length)
        (fun seed => Approximates (y^2) (1/((a:ℝ)+1))
          ((A.postprocess bitPolyTime_squareOutput).output request seed)) :=
  A.postprocess_success_probability bitPolyTime_squareOutput request _ _
    (fun bits h => approximates_square hy0 hy1 a bits h)

end
end AdditiveDichotomyRebuild.DyadicSquareEstimation
