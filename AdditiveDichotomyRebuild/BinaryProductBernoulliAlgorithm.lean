import AdditiveDichotomyRebuild.BinaryProductBernoulliTable

/-! One actual bounded-coin machine for variable-length table-index streams.
The random bank has the fixed polynomial size `L*(L+1)`, where `L` is the
raw request length. Every valid wire uses `L+1` consecutive fair bits and
the unused suffix is marginalized by an explicit finite bijection. -/
namespace AdditiveDichotomyRebuild.BinaryProductBernoulliSampler

open ComputationalBitModel DyadicSamplingApproximation
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryFramedListFold (stream)
open BinaryAlgebraicBernoulli
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def coinPolynomial : Polynomial ℕ := Polynomial.X*(Polynomial.X+1)

@[simp] theorem coinPolynomial_eval (m : ℕ) : coinPolynomial.eval m = m*(m+1) := by
  simp [coinPolynomial]

/-- The precision clock is physically generated from the raw request. -/
def randomizedSamplerOutput (entries : List FixedProbability) (bits : Binary) : Binary :=
  samplerOutput (tableKernel entries)
    (pack (BinaryUnaryLengthMachine.lengthClock (firstPayload bits))
      (pack (firstPayload bits) (secondPayload bits)))

theorem bitPolyTime_randomizedSamplerOutput (entries : List FixedProbability) :
    BitPolyTime (randomizedSamplerOutput entries) := by
  have hc := BinaryUnaryLengthMachine.bitPolyTime_lengthClock.comp bitPolyTime_firstPayload
  have hs := hc.pair (bitPolyTime_firstPayload.pair bitPolyTime_secondPayload)
  unfold randomizedSamplerOutput
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_samplerOutput (bitPolyTime_tableKernel entries)).comp hs

theorem randomizedSamplerOutput_pack (entries : List FixedProbability) (request seed : Binary) :
    randomizedSamplerOutput entries (pack request seed) =
      samplerOutput (tableKernel entries)
        (pack (BinaryUnaryLengthMachine.lengthClock request) (pack request seed)) := by
  simp only [randomizedSamplerOutput,firstPayload_pack,secondPayload_pack]

attribute [local irreducible] randomizedSamplerOutput

def tableAlgorithm (entries : List FixedProbability) : RandomizedBitAlgorithm := by
  let M := Classical.choose (bitPolyTime_randomizedSamplerOutput entries)
  let q := Classical.choose (Classical.choose_spec (bitPolyTime_randomizedSamplerOutput entries))
  have hM : ∀ bits, Nonempty (M.OutputsWithin bits (randomizedSamplerOutput entries bits)
      (q.eval bits.length)) :=
    Classical.choose_spec (Classical.choose_spec (bitPolyTime_randomizedSamplerOutput entries))
  refine
    { machine := M
      time := q.comp (2*Polynomial.X+2*coinPolynomial+2)
      coins := coinPolynomial
      output := fun request seed => randomizedSamplerOutput entries (pack request (seedBits seed))
      runs := ?_ }
  intro request seed
  have h := hM (pack request (seedBits seed))
  have hlength : (pack request (seedBits seed)).length =
      2*request.length+2*coinPolynomial.eval request.length+2 := by
    simp only [pack,List.length_append,length_block,seedBits,List.length_ofFn]
    omega
  rw [hlength] at h
  simpa only [Codec.pair,binaryCodec,pack,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X] using h

@[simp] theorem tableAlgorithm_coins (entries : List FixedProbability) :
    (tableAlgorithm entries).coins = coinPolynomial := rfl

@[simp] theorem tableAlgorithm_output (entries : List FixedProbability) (request : Binary)
    (seed : Seed ((tableAlgorithm entries).coins.eval request.length)) :
    (tableAlgorithm entries).output request seed =
      samplerOutput (tableKernel entries)
        (pack (BinaryUnaryLengthMachine.lengthClock request) (pack request (seedBits seed))) :=
  randomizedSamplerOutput_pack entries request (seedBits seed)

theorem indexStream_wireCount_le (entries : List FixedProbability) {n : ℕ}
    (indices : Fin n → Fin entries.length) : n ≤ (indexStream entries indices).length := by
  simpa only [indexStream,List.length_ofFn] using BinaryFramedListFold.length_le_stream_length
    (List.ofFn (fun i => Computability.encodeNat (indices i).val))

theorem usedCoins_le (entries : List FixedProbability) {n : ℕ}
    (indices : Fin n → Fin entries.length) :
    n*((BinaryUnaryLengthMachine.lengthClock (indexStream entries indices)).length+1) ≤
      (tableAlgorithm entries).coins.eval (indexStream entries indices).length := by
  simp only [tableAlgorithm_coins,coinPolynomial_eval,BinaryUnaryLengthMachine.lengthClock,
    List.length_replicate]
  exact Nat.mul_le_mul_right _ (indexStream_wireCount_le entries indices)

/-- The actual polynomial bank is split into exactly the canonical wire
blocks and an unused suffix. The output does not depend on that suffix. -/
theorem tableAlgorithm_output_bankSplit (entries : List FixedProbability) (n : ℕ)
    (indices : Fin n → Fin entries.length)
    (seed : Seed ((tableAlgorithm entries).coins.eval (indexStream entries indices).length)) :
    (tableAlgorithm entries).output (indexStream entries indices) seed =
      List.ofFn (canonicalTableOutput entries
        (BinaryUnaryLengthMachine.lengthClock (indexStream entries indices)) n indices
        ((bankSplitEquiv _ _ (usedCoins_le entries indices) seed).1)) := by
  rw [tableAlgorithm_output,seedBits_bankSplit _ _ (usedCoins_le entries indices) seed]
  exact samplerOutput_table_seedBank entries _ _ n _ indices

def readWires (n : ℕ) (bits : Binary) : Fin n → Bool := fun i => bits[i.val]?.getD false

@[simp] theorem readWires_ofFn {n : ℕ} (f : Fin n → Bool) : readWires n (List.ofFn f) = f := by
  funext i
  simp [readWires]

theorem tableAlgorithm_output_length (entries : List FixedProbability) (n : ℕ)
    (indices : Fin n → Fin entries.length)
    (seed : Seed ((tableAlgorithm entries).coins.eval (indexStream entries indices).length)) :
    ((tableAlgorithm entries).output (indexStream entries indices) seed).length = n := by
  rw [tableAlgorithm_output_bankSplit,List.length_ofFn]

/-- The marginal output law of the actual machine is exactly the canonical
block law, including its physical unused random suffix. -/
theorem tableAlgorithm_outputLaw_eq (entries : List FixedProbability) (n : ℕ)
    (indices : Fin n → Fin entries.length) :
    (outputLaw ((tableAlgorithm entries).coins.eval (indexStream entries indices).length)
      (fun seed => readWires n ((tableAlgorithm entries).output (indexStream entries indices) seed))) =
      outputLaw (n*((BinaryUnaryLengthMachine.lengthClock (indexStream entries indices)).length+1))
        (canonicalTableOutput entries
          (BinaryUnaryLengthMachine.lengthClock (indexStream entries indices)) n indices) := by
  have hout :
      (fun seed => readWires n ((tableAlgorithm entries).output (indexStream entries indices) seed)) =
      (fun seed => canonicalTableOutput entries
        (BinaryUnaryLengthMachine.lengthClock (indexStream entries indices)) n indices
        ((bankSplitEquiv _ _ (usedCoins_le entries indices) seed).1)) := by
    funext seed
    rw [tableAlgorithm_output_bankSplit,readWires_ofFn]
  rw [hout,outputLaw_bankSplit]

/-- Exact product law of the actual machine, proved by finite seed counts. -/
theorem tableAlgorithm_productLaw (entries : List FixedProbability) (n : ℕ)
    (indices : Fin n → Fin entries.length) :
    (outputLaw ((tableAlgorithm entries).coins.eval (indexStream entries indices).length)
      (fun seed => readWires n ((tableAlgorithm entries).output (indexStream entries indices) seed))) =
      FiniteLaw.pi (fun i => outputLaw
        ((BinaryUnaryLengthMachine.lengthClock (indexStream entries indices)).length+1)
        (fun seed => sampleBit (entries.get (indices i)).value (entries.get (indices i)).algebraic
          (BinaryUnaryLengthMachine.lengthClock (indexStream entries indices)) (seedBits seed))) := by
  rw [tableAlgorithm_outputLaw_eq]
  unfold canonicalTableOutput
  exact outputLaw_blocks n
      ((BinaryUnaryLengthMachine.lengthClock (indexStream entries indices)).length+1)
      (fun i seed => sampleBit (entries.get (indices i)).value (entries.get (indices i)).algebraic
        (BinaryUnaryLengthMachine.lengthClock (indexStream entries indices)) (seedBits seed))

/-- Total variation for the actual randomized variable-length machine.
This includes the polynomial coin budget and the exact marginalization
of every unused random bit, rather than an independence premise. -/
theorem tableAlgorithm_outputLaw_tv_le (entries : List FixedProbability) (n : ℕ)
    (indices : Fin n → Fin entries.length) :
    (outputLaw ((tableAlgorithm entries).coins.eval (indexStream entries indices).length)
      (fun seed => readWires n ((tableAlgorithm entries).output (indexStream entries indices) seed))).tv
      (FiniteLaw.pi (fun i => bernoulliLaw (entries.get (indices i)))) ≤
        (n:ℝ)*(2:ℝ)^(-((indexStream entries indices).length:ℤ)) := by
  rw [tableAlgorithm_outputLaw_eq]
  simpa only [BinaryUnaryLengthMachine.lengthClock,List.length_replicate] using
    canonicalTableOutput_tv_le entries
      (BinaryUnaryLengthMachine.lengthClock (indexStream entries indices)) n indices

end
end AdditiveDichotomyRebuild.BinaryProductBernoulliSampler
