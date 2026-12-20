import AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionMachine
import AdditiveDichotomyRebuild.BinaryDyadicFixedPrecision

/-! Varying complex factor-stream semantics and numeric storage bounds.
The factor decoder is the actual two-signed-integer prefix decoder; all
bounds include arbitrary malformed raw words. -/
namespace AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionIteration

open ComputationalBitModel
open BinaryComplexFixedPrecision (Numerator pairCodec value rawNumerator afterPair multiply realProduct imagProduct)
open BinaryAlgebraicBisection (partsValue_fits fits_mono afterInteger_length_le integerCodec_length_of_fits)
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits
noncomputable section

def fitsPair (bound : ℕ) (a : Numerator) : Prop := fits bound a.1 ∧ fits bound a.2

@[simp] theorem rawNumerator_put_append (a : Numerator) (tail : Binary) :
    rawNumerator (pairCodec.put a ++ tail) = a :=
  (BinaryComplexFixedPrecision.pairCodec_get_components _ tail a (pairCodec.get_put a tail)).1

@[simp] theorem afterPair_put_append (a : Numerator) (tail : Binary) :
    afterPair (pairCodec.put a ++ tail) = tail :=
  (BinaryComplexFixedPrecision.pairCodec_get_components _ tail a (pairCodec.get_put a tail)).2

@[simp] theorem rawNumerator_put (a : Numerator) : rawNumerator (pairCodec.put a) = a := by
  simpa only [List.append_nil] using rawNumerator_put_append a []

theorem afterPair_length_le (bits : Binary) : (afterPair bits).length ≤ bits.length :=
  (afterInteger_length_le _).trans (afterInteger_length_le bits)

theorem rawNumerator_fits (bits : Binary) : fitsPair (2 * bits.length + 3) (rawNumerator bits) := by
  refine ⟨partsValue_fits bits, ?_⟩
  exact fits_mono (by have h := afterInteger_length_le bits; omega)
    (partsValue_fits (BinaryIntegerArithmetic.afterInteger bits))

theorem fitsPair_mono {a b : ℕ} {z : Numerator} (hab : a ≤ b) (hz : fitsPair a z) : fitsPair b z :=
  ⟨fits_mono hab hz.1, fits_mono hab hz.2⟩

theorem fits_of_natAbs_le {z : ℤ} {bound : ℕ} (h : z.natAbs ≤ 2 ^ bound) : fits (bound + 1) z := by
  have hz : (z.natAbs : ℤ) ≤ (2 : ℤ) ^ bound := by exact_mod_cast h
  rw [Int.natCast_natAbs, abs_le] at hz
  have hp : (0 : ℤ) < 2 ^ bound := pow_pos (by norm_num) _
  simp only [fits, pow_succ]
  constructor <;> omega

theorem multiply_fits {a z : Numerator} {b c : ℕ} (ha : fitsPair b a) (hz : fitsPair c z)
    (precision : ℕ) : fitsPair (b + c + 2) (multiply a z precision) := by
  have hab (x y : ℤ) (hx : fits b x) (hy : fits c y) : (x * y).natAbs ≤ 2 ^ (b + c) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul (BinaryDyadicFixedPrecision.natAbs_le_pow_of_fits hx)
      (BinaryDyadicFixedPrecision.natAbs_le_pow_of_fits hy)
  have hr : (realProduct a z).natAbs ≤ 2 ^ (b + c + 1) := by
    have h := (Int.natAbs_sub_le (a.1 * z.1) (a.2 * z.2)).trans
      (Nat.add_le_add (hab _ _ ha.1 hz.1) (hab _ _ ha.2 hz.2))
    simpa only [realProduct, pow_succ, Nat.mul_two] using h
  have hi : (imagProduct a z).natAbs ≤ 2 ^ (b + c + 1) := by
    have h := (Int.natAbs_add_le (a.1 * z.2) (a.2 * z.1)).trans
      (Nat.add_le_add (hab _ _ ha.1 hz.2) (hab _ _ ha.2 hz.1))
    simpa only [imagProduct, pow_succ, Nat.mul_two] using h
  exact ⟨fits_of_natAbs_le ((BinaryDyadicFixedPrecision.truncateValue_natAbs_le _ precision).trans hr),
    fits_of_natAbs_le ((BinaryDyadicFixedPrecision.truncateValue_natAbs_le _ precision).trans hi)⟩

theorem pairCodec_length_of_fits {a : Numerator} {bound : ℕ} (h : fitsPair bound a) :
    (pairCodec.put a).length ≤ 4 * bound + 12 := by
  have hr := integerCodec_length_of_fits h.1
  have hi := integerCodec_length_of_fits h.2
  simp only [pairCodec, Codec.pair, List.length_append]
  omega

def roundStream (precision : ℕ) : ℕ → Binary → Numerator → Numerator
  | 0, _, initial => initial
  | count + 1, factors, initial =>
      roundStream precision count (afterPair factors) (multiply (rawNumerator factors) initial precision)

def roundList (precision : ℕ) : List Numerator → Numerator → Numerator
  | [], initial => initial
  | a :: factors, initial => roundList precision factors (multiply a initial precision)

def encodeFactors (factors : List Numerator) : Binary := factors.flatMap pairCodec.put

theorem roundStream_encoded (precision : ℕ) (factors : List Numerator) (initial : Numerator) :
    roundStream precision factors.length (encodeFactors factors) initial = roundList precision factors initial := by
  induction factors generalizing initial with
  | nil => rfl
  | cons a factors ih =>
      simp only [encodeFactors, List.flatMap_cons, List.length_cons, roundStream,
        rawNumerator_put_append, afterPair_put_append, roundList]
      exact ih _

theorem roundStream_fits (precision count : ℕ) (factors : Binary) (initial : Numerator)
    (limit bound : ℕ) (hf : factors.length ≤ limit) (hi : fitsPair bound initial) :
    fitsPair (bound + count * (2 * limit + 5)) (roundStream precision count factors initial) := by
  induction count generalizing factors initial bound with
  | zero => simpa only [roundStream, zero_mul, Nat.add_zero] using hi
  | succ count ih =>
      have hfactor : fitsPair (2 * limit + 3) (rawNumerator factors) :=
        fitsPair_mono (by omega) (rawNumerator_fits factors)
      have hnext := multiply_fits hfactor hi precision
      have hnext' : fitsPair (bound + (2 * limit + 5)) (multiply (rawNumerator factors) initial precision) := by
        convert hnext using 1
        omega
      have h := ih (afterPair factors) (multiply (rawNumerator factors) initial precision)
        (bound + (2 * limit + 5)) ((afterPair_length_le factors).trans hf) hnext'
      have he : bound + (count + 1) * (2 * limit + 5) =
          (bound + (2 * limit + 5)) + count * (2 * limit + 5) := by ring
      simpa only [roundStream, Nat.succ_eq_add_one, he] using h

theorem afterPair_iterate_length (factors : Binary) (count : ℕ) :
    (afterPair^[count] factors).length ≤ factors.length := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [Function.iterate_succ_apply']
      exact (afterPair_length_le _).trans ih

end
end AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionIteration
