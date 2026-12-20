import AdditiveDichotomyRebuild.BinaryDyadicFixedPrecisionMultiply
import AdditiveDichotomyRebuild.BinaryAlgebraicBisectionIntegerSize

/-! Numerical semantics and storage bounds for a varying signed factor
stream. The stream is consumed by the actual integer prefix decoder. The
magnitude bound is valid on every raw word, including malformed words. -/
namespace AdditiveDichotomyRebuild.BinaryDyadicFixedPrecision

open ComputationalBitModel BinaryIntegerArithmetic
open BinaryAlgebraicBisection (afterInteger_length_le partsValue_fits fits_mono)
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits

@[simp] theorem partsValue_put_append (z : ℤ) (tail : Binary) :
    partsValue (integerCodec.put z ++ tail) = z :=
  (integerCodec_get_parts _ tail z (integerCodec.get_put z tail)).1

@[simp] theorem afterInteger_put_append (z : ℤ) (tail : Binary) :
    afterInteger (integerCodec.put z ++ tail) = tail :=
  (integerCodec_get_parts _ tail z (integerCodec.get_put z tail)).2

def roundStream (precision : ℕ) : ℕ → Binary → ℤ → ℤ
  | 0, _, initial => initial
  | count + 1, factors, initial =>
      roundStream precision count (afterInteger factors)
        (multiplyValue (partsValue factors) initial precision)

def roundList (precision : ℕ) : List ℤ → ℤ → ℤ
  | [], initial => initial
  | a :: factors, initial => roundList precision factors (multiplyValue a initial precision)

def encodeFactors (factors : List ℤ) : Binary := factors.flatMap integerCodec.put

theorem roundStream_encoded (precision : ℕ) (factors : List ℤ) (initial : ℤ) :
    roundStream precision factors.length (encodeFactors factors) initial =
      roundList precision factors initial := by
  induction factors generalizing initial with
  | nil => rfl
  | cons a factors ih =>
      simp only [encodeFactors, List.flatMap_cons, List.length_cons, roundStream,
        partsValue_put_append, afterInteger_put_append, roundList]
      exact ih _

theorem natAbs_le_pow_of_fits {b : ℕ} {z : ℤ} (hz : fits b z) : z.natAbs ≤ 2 ^ b := by
  have h : (z.natAbs : ℤ) ≤ (2 : ℤ) ^ b := by
    rw [Int.natCast_natAbs]
    exact abs_le.mpr ⟨hz.1, hz.2.le⟩
  exact_mod_cast h

theorem multiplyValue_fits {a z : ℤ} {b c : ℕ} (ha : fits b a) (hz : fits c z)
    (precision : ℕ) : fits (b + c + 1) (multiplyValue a z precision) := by
  have h := (multiplyValue_natAbs_le a z precision).trans
    (Nat.mul_le_mul (natAbs_le_pow_of_fits ha) (natAbs_le_pow_of_fits hz))
  rw [← pow_add] at h
  have h' : ((multiplyValue a z precision).natAbs : ℤ) ≤ (2 : ℤ) ^ (b + c) := by
    exact_mod_cast h
  rw [Int.natCast_natAbs, abs_le] at h'
  have hp : (0 : ℤ) < 2 ^ (b + c) := pow_pos (by norm_num) _
  simp only [fits, pow_succ]
  constructor <;> omega

/-- The remaining factor word never grows. Each decoded factor therefore
fits the same original linear bound, and every multiplication adds only
that many magnitude bits to the accumulator. -/
theorem roundStream_fits (precision count : ℕ) (factors : Binary) (initial : ℤ)
    (limit bound : ℕ) (hf : factors.length ≤ limit) (hi : fits bound initial) :
    fits (bound + count * (2 * limit + 4)) (roundStream precision count factors initial) := by
  induction count generalizing factors initial bound with
  | zero => simpa only [roundStream, zero_mul, Nat.add_zero] using hi
  | succ count ih =>
      have hfactor : fits (2 * limit + 3) (partsValue factors) :=
        fits_mono (by omega) (partsValue_fits factors)
      have hnext := multiplyValue_fits hfactor hi precision
      have hnext' : fits (bound + (2 * limit + 4)) (multiplyValue (partsValue factors) initial precision) := by
        convert hnext using 1
        omega
      have h := ih (afterInteger factors) (multiplyValue (partsValue factors) initial precision)
        (bound + (2 * limit + 4)) ((afterInteger_length_le factors).trans hf) hnext'
      have he : bound + (count + 1) * (2 * limit + 4) =
          (bound + (2 * limit + 4)) + count * (2 * limit + 4) := by ring
      simpa only [roundStream, Nat.succ_eq_add_one, he] using h

theorem afterInteger_iterate_length (factors : Binary) (count : ℕ) :
    (afterInteger^[count] factors).length ≤ factors.length := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [Function.iterate_succ_apply']
      exact (afterInteger_length_le _).trans ih

end AdditiveDichotomyRebuild.BinaryDyadicFixedPrecision
