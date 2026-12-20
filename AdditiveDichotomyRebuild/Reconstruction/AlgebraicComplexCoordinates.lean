import AdditiveDichotomyRebuild.Reconstruction.AlgebraicIsolatedRoot
import AdditiveDichotomyRebuild.Reconstruction.MonomialDyadicDisk

/-! Rational approximation of a complex number from two real isolating codes.
The error bound assumes `ComplexCode.ValidFor` for the designated value and
combines the two coordinate errors. The codes are supplied as inputs. -/
namespace AdditiveDichotomyReconstruction.AlgebraicComplexCoordinates
open AdditiveDichotomyReconstruction.AlgebraicHorner
open AdditiveDichotomyReconstruction.AlgebraicBisection
open AdditiveDichotomyReconstruction.AlgebraicIsolatedRoot
open AdditiveDichotomyReconstruction.MonomialProductPrecision

structure RealCode where
  coefficients : List ℚ
  interval : Interval

def RealCode.ValidFor (c : RealCode) (x : ℝ) : Prop :=
  bracket c.coefficients c.interval ∧ isolates c.coefficients c.interval x

def RealCode.approx (c : RealCode) (n : ℕ) : ℚ :=
  AlgebraicBisection.midpoint (refine c.coefficients c.interval n)

structure ComplexCode where
  realCode : RealCode
  imagCode : RealCode

def ComplexCode.ValidFor (c : ComplexCode) (z : ℂ) : Prop :=
  c.realCode.ValidFor z.re ∧ c.imagCode.ValidFor z.im

/-- Actual rational-pair output; no real-number oracle occurs here. -/
def ComplexCode.approx (c : ComplexCode) (n : ℕ) : ℚ × ℚ :=
  (c.realCode.approx n, c.imagCode.approx n)

noncomputable def value (q : ℚ × ℚ) : ℂ :=
  (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

theorem RealCode.error (c : RealCode) (x : ℝ)
    (h : c.ValidFor x) (n : ℕ) :
    |(c.approx n : ℝ) - x| ≤
      ((c.interval.2 : ℝ) - (c.interval.1 : ℝ)) / (2 * 2 ^ n) := by
  exact designated_midpoint_error c.coefficients c.interval h.1 x h.2 n

theorem ComplexCode.error (c : ComplexCode) (z : ℂ)
    (h : c.ValidFor z) (n : ℕ) :
    ‖value (c.approx n) - z‖ ≤
      (((c.realCode.interval.2 : ℝ) - (c.realCode.interval.1 : ℝ)) +
       ((c.imagCode.interval.2 : ℝ) - (c.imagCode.interval.1 : ℝ))) /
        (2 * 2 ^ n) := by
  have hr := c.realCode.error z.re h.1 n
  have hi := c.imagCode.error z.im h.2 n
  have hn := complex_norm_le_coordinate_sum (value (c.approx n) - z)
  simp only [value, ComplexCode.approx, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add] at hn
  calc
    _ ≤ |(c.realCode.approx n : ℝ) - z.re| +
        |(c.imagCode.approx n : ℝ) - z.im| := hn
    _ ≤ _ := by rw [add_div]; exact add_le_add hr hi

end AdditiveDichotomyReconstruction.AlgebraicComplexCoordinates
