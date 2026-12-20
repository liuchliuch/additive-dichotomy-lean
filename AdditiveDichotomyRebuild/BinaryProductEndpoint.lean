import AdditiveDichotomyRebuild.BinaryProductEndpointMachine
import AdditiveDichotomyRebuild.ProductSimulationErrorProduct

/-! Canonical semantics and numerical correctness of the actual product
endpoint. The vector array and the physical basis bits determine all
selected factors. Contraction, fixed-precision multiplication, and modulus
computation are the actual programs proved in the preceding modules. -/
namespace AdditiveDichotomyRebuild.BinaryProductEndpoint

open ComputationalBitModel BinaryIntegerArithmetic
open BinaryNaturalPower (pack)
open BinaryComplexFixedPrecision (Numerator pairCodec value)
open BinaryUnaryFixedPrecisionUpdate (VectorData vectorCodec)
open BinaryComplexFixedPrecisionIteration (roundList roundStream encodeFactors exactProduct)
open BinaryFramedListFold (stream)
open scoped BigOperators
noncomputable section

def roundedFactors (states : List VectorData) (ys : Binary) (precision budget : ℕ) : List Numerator :=
  (selectedFactors states ys).map (fun a => shrinkFactor a precision budget)

@[simp] theorem roundedFactors_length (states : List VectorData) (ys : Binary) (M K : ℕ) :
    (roundedFactors states ys M K).length = states.length := by
  simp only [roundedFactors,List.length_map,selectedFactors_length]

@[simp] theorem initialPair_value (M : ℕ) : value (initialPair M) M = 1 := by
  simp [initialPair,value,BinaryDyadicFixedPrecision.fixedValue]

theorem productOutput_encoded (clock budget ys : Binary) (states : List VectorData)
    (hys : ys.length = states.length) :
    productOutput (request clock (stream (states.map vectorCodec.put)) ys budget) =
      pairCodec.put (roundList (clock.length+2) (roundedFactors states ys (clock.length+2) budget.length)
        (initialPair (clock.length+2))) := by
  rw [productOutput,productRequest,factorsOutput_encoded,initialPairOutput_formula,
    BinaryComplexFixedPrecisionIteration.streamProductOutput_encoded]
  simp only [precisionClock_length,clockInput_request,basisInput_request]
  have hc : ys.length = (roundedFactors states ys (clock.length+2) budget.length).length := by
    rw [roundedFactors_length,hys]
  change pairCodec.put (roundStream (clock.length+2) ys.length
    (encodeFactors (roundedFactors states ys (clock.length+2) budget.length)) (initialPair (clock.length+2))) = _
  rw [hc,BinaryComplexFixedPrecisionIteration.roundStream_encoded]

theorem output_encoded_exact (clock budget ys : Binary) (states : List VectorData)
    (hys : ys.length = states.length) :
    output (request clock (stream (states.map vectorCodec.put)) ys budget) =
      dyadicCodec.put (BinaryDyadicModulus.approximation
        (roundList (clock.length+2) (roundedFactors states ys (clock.length+2) budget.length)
          (initialPair (clock.length+2))).1.natAbs
        (roundList (clock.length+2) (roundedFactors states ys (clock.length+2) budget.length)
          (initialPair (clock.length+2))).2.natAbs (clock.length+2) (clock.length+2)) := by
  let a := roundList (clock.length+2) (roundedFactors states ys (clock.length+2) budget.length)
    (initialPair (clock.length+2))
  rw [output,productOutput_encoded clock budget ys states hys]
  have hc : precisionClock (request clock (stream (states.map vectorCodec.put)) ys budget) =
      clock ++ [true,true] := by simp [precisionClock]
  rw [hc]
  have h := BinaryFixedPrecisionModulus.outputNorm_accepted_exact
    (integerCodec.put a.1 ++ (integerCodec.put a.2 ++ block (clock ++ [true,true])))
    (integerCodec.put a.2 ++ block (clock ++ [true,true])) (block (clock ++ [true,true])) []
    (clock ++ [true,true]) a.1 a.2 (integerCodec.get_put _ _) (integerCodec.get_put _ _)
    (by simpa using readBlock_block_append (clock ++ [true,true]) [])
  simpa only [pairCodec,Codec.pair,List.append_assoc,List.length_append,List.length_cons,
    List.length_nil] using h

theorem selectedFactors_ofFn {n : ℕ} (v : Fin n → VectorData) (ys : Fin n → Bool) :
    selectedFactors (List.ofFn v) (List.ofFn ys) = List.ofFn (fun i => component (v i) (ys i)) := by
  induction n with
  | zero => simp [selectedFactors]
  | succ n ih =>
    simp only [List.ofFn_succ,selectedFactors,List.head?_cons,List.tail_cons]
    rw [ih]
    congr 1
    cases ys 0 <;> rfl

theorem roundedFactors_ofFn {n : ℕ} (v : Fin n → VectorData) (ys : Fin n → Bool) (M K : ℕ) :
    roundedFactors (List.ofFn v) (List.ofFn ys) M K =
      List.ofFn (fun i => shrinkFactor (component (v i) (ys i)) M K) := by
  simp only [roundedFactors,selectedFactors_ofFn,List.map_ofFn,Function.comp_def]

/-- The exact same program input as the quantitative product/modulus
theorem, now produced from the actual framed-array selector and rounding. -/
theorem output_ofFn_formula {n : ℕ} (clock budget : Binary)
    (v : Fin n → VectorData) (ys : Fin n → Bool) :
    output (request clock (stream (List.ofFn (fun i => vectorCodec.put (v i)))) (List.ofFn ys) budget) =
      BinaryFixedPrecisionModulus.outputNorm (ProductSimulationError.modulusInput
        (ProductSimulationError.roundedProduct
          (fun i => ProductSimulationError.roundedPair (component (v i) (ys i))
            (2^(clock.length+2)+48*budget.length) (clock.length+2)) (clock.length+2))
        (clock ++ [true,true])) := by
  have harr : List.ofFn (fun i => vectorCodec.put (v i)) = (List.ofFn v).map vectorCodec.put := by
    simp only [List.map_ofFn,Function.comp_def]
  rw [harr,output,productOutput_encoded clock budget (List.ofFn ys) (List.ofFn v) (by simp),roundedFactors_ofFn]
  simp only [precisionClock,clockInput_request,ProductSimulationError.modulusInput,
    ProductSimulationError.roundedProduct,ProductSimulationError.roundedPair,
    ProductSimulationError.oneNumerator,shrinkFactor,roundPair,initialPair,pairCodec,Codec.pair,List.append_assoc]

/-- The numeric premises concern approximation accuracy only. The machine
itself has the unconditional `bitPolyTime_output` theorem. No root code,
arithmetic oracle, or supplied running-time certificate is an input. -/
theorem output_correct {n : ℕ} (clock budget : Binary)
    (v : Fin n → VectorData) (ys : Fin n → Bool) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1)
    (he : ∀ i, ‖value (component (v i) (ys i)) (clock.length+2) - z i‖ ≤
      48*(budget.length : ℝ)/(2:ℝ)^(clock.length+2)) :
    ∃ d : ComputationalBitModel.Dyadic,
      dyadicCodec.decode (output (request clock
        (stream (List.ofFn (fun i => vectorCodec.put (v i)))) (List.ofFn ys) budget)) = some d ∧
      0 ≤ d.value ∧ |d.value - ‖∏ i : Fin n, z i‖| ≤
        (n:ℝ)*(2*(48*(budget.length:ℝ)/(2:ℝ)^(clock.length+2)) + 4/(2:ℝ)^(clock.length+2)) +
          2/(2:ℝ)^(clock.length+2) := by
  rw [output_ofFn_formula]
  have hc : (clock ++ [true,true]).length = clock.length+2 := by simp
  simpa only [hc] using ProductSimulationError.shrink_roundedProduct_modulus_output
    (fun i => component (v i) (ys i)) z (clock ++ [true,true]) budget.length hz
    (by simpa only [hc] using he)

end
end AdditiveDichotomyRebuild.BinaryProductEndpoint
