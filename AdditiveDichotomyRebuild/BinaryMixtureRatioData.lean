import AdditiveDichotomyRebuild.BinaryMixtureRatioStability
import AdditiveDichotomyRebuild.BinaryComplexRationalArithmetic
import AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionIterationCore
import AdditiveDichotomyRebuild.BinaryProductEndpointRounding
import AdditiveDichotomyRebuild.ProductSimulationErrorRounding

/-! Exact common-precision integer data for the mixture quotient. The
shared denominator cancels two powers before actual rational rounding. -/
namespace AdditiveDichotomyRebuild.BinaryMixtureRatio

open ComputationalBitModel
open BinaryComplexFixedPrecision (Numerator pairCodec value)
open BinaryComplexRationalArithmetic (Data Valid addData multiplyData conjugateData normSqData)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def bareData (a : Numerator) : Data := (a.1,a.2,1)
def rawValue (a : Numerator) : ℂ := BinaryComplexRationalArithmetic.value (bareData a)
def numeratorData (a b ω : Numerator) : Data :=
  multiplyData (2,0,1) (multiplyData (conjugateData (bareData b))
    (multiplyData (bareData ω) (bareData a)))
def numeratorPair (a b ω : Numerator) : Numerator :=
  ((numeratorData a b ω).1,(numeratorData a b ω).2.1)
def sumSquares (a b : Numerator) : ℤ := a.1*a.1+a.2*a.2+(b.1*b.1+b.2*b.2)
def denominator (a b : Numerator) (m : ℕ) : ℕ := 2^m*(sumSquares a b).natAbs

theorem bareData_valid (a : Numerator) : Valid (bareData a) := by norm_num [Valid,bareData]

theorem rawValue_re (a : Numerator) : (rawValue a).re = a.1 := by
  simp [rawValue,bareData,BinaryComplexRationalArithmetic.value]
theorem rawValue_im (a : Numerator) : (rawValue a).im = a.2 := by
  simp [rawValue,bareData,BinaryComplexRationalArithmetic.value]

theorem scaled_value (a : Numerator) (m : ℕ) :
    value a m = rawValue a / (((2:ℝ)^m:ℝ):ℂ) := by
  apply Complex.ext
  · rw [BinaryComplexFixedPrecision.value_re,Complex.div_ofReal_re,rawValue_re]
    rfl
  · rw [BinaryComplexFixedPrecision.value_im,Complex.div_ofReal_im,rawValue_im]
    rfl

theorem rawValue_scaled (a : Numerator) (m : ℕ) :
    rawValue a = (((2:ℝ)^m:ℝ):ℂ)*value a m := by
  rw [scaled_value]
  have hd : (((2:ℝ)^m:ℝ):ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero m (by norm_num : (2:ℝ) ≠ 0))
  field_simp

theorem numeratorPair_rawValue (a b ω : Numerator) :
    rawValue (numeratorPair a b ω) = 2*star (rawValue b)*rawValue ω*rawValue a := by
  apply Complex.ext <;>
    simp [rawValue,numeratorPair,numeratorData,bareData,multiplyData,conjugateData,
      BinaryComplexRationalArithmetic.value,Complex.mul_re,Complex.mul_im] <;> ring

theorem sumSquares_nonneg (a b : Numerator) : 0 ≤ sumSquares a b := by
  unfold sumSquares
  nlinarith [mul_self_nonneg a.1,mul_self_nonneg a.2,mul_self_nonneg b.1,mul_self_nonneg b.2]

theorem sumSquares_abs_cast (a b : Numerator) : ((sumSquares a b).natAbs:ℝ) = (↑(sumSquares a b):ℝ) := by
  have h : ((sumSquares a b).natAbs:ℤ) = sumSquares a b := by
    rw [Int.natCast_natAbs,abs_of_nonneg (sumSquares_nonneg a b)]
  have hh := congrArg (fun z : ℤ => (z : ℝ)) h
  simpa only [Int.cast_natCast] using hh

theorem sumSquares_norm (a b : Numerator) :
    ((sumSquares a b).natAbs:ℝ) = ‖rawValue a‖^2+‖rawValue b‖^2 := by
  rw [sumSquares_abs_cast,Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,rawValue_re,rawValue_im,sumSquares,Int.cast_add,Int.cast_mul]

theorem sumSquares_scaled (a b : Numerator) (m : ℕ) :
    ((sumSquares a b).natAbs:ℝ) = (2:ℝ)^(2*m)*(‖value a m‖^2+‖value b m‖^2) := by
  rw [sumSquares_norm,rawValue_scaled a m,rawValue_scaled b m]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^m)]
  rw [show 2*m = m+m by omega,pow_add]
  ring

theorem rationalPairValue_eq_raw (a : Numerator) (D : ℕ) :
    ProductSimulationError.rationalPairValue a D = rawValue a / (D:ℂ) := by
  apply Complex.ext <;> simp [ProductSimulationError.rationalPairValue_re,
    ProductSimulationError.rationalPairValue_im,rawValue_re,rawValue_im,
    Complex.div_ofReal_re,Complex.div_ofReal_im,← Complex.ofReal_natCast]

theorem rational_quotient_exact (a b ω : Numerator) (m : ℕ) :
    ProductSimulationError.rationalPairValue (numeratorPair a b ω) (denominator a b m) =
      ratio (value a m) (value b m) (value ω m) := by
  let D : ℂ := (((2:ℝ)^m:ℝ):ℂ)
  have hD : D ≠ 0 := by dsimp [D]; exact_mod_cast (pow_ne_zero m (by norm_num : (2:ℝ) ≠ 0))
  have hn : rawValue (numeratorPair a b ω) =
      D^3*(2*star (value b m)*value ω m*value a m) := by
    rw [numeratorPair_rawValue,rawValue_scaled a m,rawValue_scaled b m,rawValue_scaled ω m]
    dsimp only [D]
    simp only [star_mul]
    have hs : star ((((2:ℝ)^m:ℝ):ℂ)) = (((2:ℝ)^m:ℝ):ℂ) := by simp
    rw [hs]
    ring
  have hd : (denominator a b m:ℂ) =
      D^3*((‖value a m‖^2+‖value b m‖^2:ℝ):ℂ) := by
    have hs := congrArg (fun x : ℝ => (x:ℂ)) (sumSquares_scaled a b m)
    push_cast at hs
    simp only [denominator,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [hs]
    dsimp only [D]
    push_cast
    rw [show 2*m = m+m by omega,pow_add]
    ring
  rw [rationalPairValue_eq_raw,hn,hd,mul_div_mul_left _ _ (pow_ne_zero 3 hD)]
  unfold ratio numerator mass
  push_cast
  rw [div_div_eq_mul_div]
  ring

def approximation (a b ω : Numerator) (m : ℕ) : Numerator :=
  if denominator a b m = 0 then (0,0)
  else BinaryProductEndpoint.roundPair (numeratorPair a b ω) (denominator a b m) m

theorem approximation_safe (a b ω : Numerator) (m : ℕ) (hω : ‖value ω m‖ ≤ 1) :
    ‖value (approximation a b ω m) m‖ ≤ 1 ∧
      ‖value (approximation a b ω m) m-ratio (value a m) (value b m) (value ω m)‖ ≤ 2/(2:ℝ)^m := by
  by_cases hd : denominator a b m = 0
  · have hs : (sumSquares a b).natAbs = 0 := by
      have hp : (2:ℕ)^m ≠ 0 := by positivity
      exact (mul_eq_zero.mp hd).resolve_left hp
    have hm : mass (value a m) (value b m) = 0 := by
      have he := sumSquares_scaled a b m
      rw [hs,Nat.cast_zero] at he
      have hp : (0:ℝ) < 2^(2*m) := by positivity
      unfold mass
      nlinarith
    have hz : value ((0,0):Numerator) m = 0 := by simp [value,BinaryDyadicFixedPrecision.fixedValue]
    rw [approximation,ite_eq_left hd,hz]
    have hr : ratio (value a m) (value b m) (value ω m) = 0 := by simp [ratio,hm]
    rw [hr,sub_self,norm_zero]
    constructor <;> positivity

  · have hp : 0 < denominator a b m := Nat.pos_of_ne_zero hd
    have hn := ProductSimulationError.roundedPair_norm_le (numeratorPair a b ω) (denominator a b m) m hp
    have he := ProductSimulationError.roundedPair_error (numeratorPair a b ω) (denominator a b m) m hp
    rw [rational_quotient_exact] at hn he
    refine ⟨?_,?_⟩
    · simpa only [approximation,hd,ite_false,BinaryProductEndpoint.roundPair,ProductSimulationError.roundedPair] using
        hn.trans (ratio_norm_le_one _ _ _ hω)
    · simpa only [approximation,hd,ite_false,BinaryProductEndpoint.roundPair,ProductSimulationError.roundedPair] using he

end
end AdditiveDichotomyRebuild.BinaryMixtureRatio
