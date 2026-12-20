import AdditiveDichotomyRebuild.BinaryMonomialMixtureSampler

/-! A single actual randomized finite machine uses a polynomial-size fair
bank. The physically unused suffix is marginalized explicitly, so the
canonical-seed law is also the law of this certified algorithm. -/
namespace AdditiveDichotomyRebuild.BinaryMonomialMixtureSampler
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open BinaryAlgebraicBasisSampling BinaryProductBernoulliSampler DyadicSamplingApproximation
open BinaryFiniteLocalPermutationCircuit MonomialCircuitEstimator
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem clockSampleOutput_tuple_tail (V : UnaryFrame) (hV : AlgebraicFrame V)
    {S : Signature} (side : Bool) (i : Instance S) (clock tail : Binary)
    (seed : Seed (i.width*(clock.length+1))) :
    clockSampleOutput V hV side (pack clock (pack (encodeInstance i) (seedBits seed ++ tail))) =
      tupleCode (canonicalBasisConfiguration V hV side i clock seed) := by
  simp only [clockSampleOutput,firstPayload_pack,secondPayload_pack,
    instanceIndexStream_encoded V hV]
  rw [samplerOutput_table_seedBank]
  rw [canonicalBasisConfiguration,tupleCode_ofBooleanConfiguration]
  rfl

theorem mixtureOutput_encoded_flag_tail (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock tail : Binary) (flag : Bool)
    (seed : Seed (i.width*(clock.length+1))) :
    mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (flag :: (seedBits seed ++ tail)))) =
      tupleCode (if flag then (circuitTable V h i.circuit).perm.symm
        (canonicalBasisConfiguration V hV true i clock seed)
        else canonicalBasisConfiguration V hV false i clock seed) := by
  cases flag
  · simp only [mixtureOutput,firstPayload_pack,secondPayload_pack,List.head?_cons,
      Bool.false_eq_true,ite_false,branchSampleOutput,List.tail_cons]
    exact clockSampleOutput_tuple_tail V hV false i clock tail seed
  · simp only [mixtureOutput,firstPayload_pack,secondPayload_pack,List.head?_cons,
      decide_true,ite_true,reverseSampleOutput,branchSampleOutput,List.tail_cons]
    rw [clockSampleOutput_tuple_tail]
    exact bitOutput_native_reverse G V h i _

theorem mixtureOutput_encoded_tail (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock tail : Binary)
    (seed : Seed (i.width*(clock.length+1)+1)) :
    mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed ++ tail))) =
      mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed))) := by
  rw [seedBits_flag]
  simp only [List.cons_append]
  rw [mixtureOutput_encoded_flag_tail,mixtureOutput_encoded_flag]

theorem mixtureOutput_eq_tuple_of_enoughSeed (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary) (total : ℕ)
    (hbudget : i.width*(clock.length+1)+1 ≤ total) (seed : Seed total) :
    mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed))) =
      tupleCode (outputConfiguration (n := i.width)
        (mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed))))) := by
  rw [seedBits_bankSplit _ _ hbudget seed,mixtureOutput_encoded_tail,mixtureOutput_encoded,
    outputConfiguration_tupleCode]

def coinPolynomial : Polynomial ℕ := Polynomial.X*(Polynomial.X+1)+1

@[simp] theorem coinPolynomial_eval (L : ℕ) : coinPolynomial.eval L = L*(L+1)+1 := by
  simp [coinPolynomial]

def randomizedOutput (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (bits : Binary) : Binary :=
  mixtureOutput G V h hV
    (pack (firstPayload (firstPayload bits))
      (pack (secondPayload (firstPayload bits)) (secondPayload bits)))

theorem bitPolyTime_randomizedOutput (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V) :
    BitPolyTime (randomizedOutput G V h hV) := by
  have hr := (bitPolyTime_firstPayload.comp bitPolyTime_firstPayload).pair
    ((bitPolyTime_secondPayload.comp bitPolyTime_firstPayload).pair bitPolyTime_secondPayload)
  unfold randomizedOutput
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_mixtureOutput G V h hV).comp hr

attribute [local irreducible] randomizedOutput

def mixtureAlgorithm (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) : RandomizedBitAlgorithm := by
  let M := Classical.choose (bitPolyTime_randomizedOutput G V h hV)
  let q := Classical.choose (Classical.choose_spec (bitPolyTime_randomizedOutput G V h hV))
  have hM : ∀ bits, Nonempty (M.OutputsWithin bits (randomizedOutput G V h hV bits)
      (q.eval bits.length)) :=
    Classical.choose_spec (Classical.choose_spec (bitPolyTime_randomizedOutput G V h hV))
  refine
    { machine := M
      time := q.comp (2*Polynomial.X+2*coinPolynomial+2)
      coins := coinPolynomial
      output := fun request seed => randomizedOutput G V h hV (pack request (seedBits seed))
      runs := ?_ }
  intro request seed
  have hh := hM (pack request (seedBits seed))
  have hlen : (pack request (seedBits seed)).length =
      2*request.length+2*coinPolynomial.eval request.length+2 := by
    simp only [pack,List.length_append,length_block,seedBits,List.length_ofFn]
    omega
  rw [hlen] at hh
  simpa only [Codec.pair,binaryCodec,pack,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X] using hh

@[simp] theorem mixtureAlgorithm_coins (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V) :
    (mixtureAlgorithm G V h hV).coins = coinPolynomial := rfl

theorem mixtureAlgorithm_output (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V) (clock instanceBits : Binary)
    (seed : Seed ((mixtureAlgorithm G V h hV).coins.eval (pack clock instanceBits).length)) :
    (mixtureAlgorithm G V h hV).output (pack clock instanceBits) seed =
      mixtureOutput G V h hV (pack clock (pack instanceBits (seedBits seed))) := by
  unfold mixtureAlgorithm
  simp only [randomizedOutput,firstPayload_pack,secondPayload_pack]

theorem usedCoins_le (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (clock : Binary) :
    i.width*(clock.length+1)+1 ≤
      (mixtureAlgorithm G V h hV).coins.eval (pack clock (encodeInstance i)).length := by
  have hw := ComputationalBitModel.width_le_encoding_length i
  have hn : i.width ≤ (pack clock (encodeInstance i)).length := by
    simp only [pack,List.length_append,length_block]; omega
  have hm : clock.length ≤ (pack clock (encodeInstance i)).length := by
    simp only [pack,List.length_append,length_block]; omega
  rw [mixtureAlgorithm_coins,coinPolynomial_eval]
  exact Nat.add_le_add_right (Nat.mul_le_mul hn (Nat.add_le_add_right hm 1)) 1

theorem mixtureAlgorithm_output_bankSplit (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary)
    (seed : Seed ((mixtureAlgorithm G V h hV).coins.eval (pack clock (encodeInstance i)).length)) :
    (mixtureAlgorithm G V h hV).output (pack clock (encodeInstance i)) seed =
      mixtureOutput G V h hV (pack clock (pack (encodeInstance i)
        (seedBits ((bankSplitEquiv _ _ (usedCoins_le G V h hV i clock) seed).1)))) := by
  rw [mixtureAlgorithm_output,seedBits_bankSplit _ _ (usedCoins_le G V h hV i clock) seed,
    mixtureOutput_encoded_tail]

def algorithmLaw (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (i : Instance (nativeSignature G)) (clock : Binary) :
    FiniteLaw (Bits i.width) :=
  outputLaw ((mixtureAlgorithm G V h hV).coins.eval (pack clock (encodeInstance i)).length)
    (fun seed => outputConfiguration
      ((mixtureAlgorithm G V h hV).output (pack clock (encodeInstance i)) seed))

theorem algorithmLaw_eq_samplerLaw (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary) :
    algorithmLaw G V h hV i clock = samplerLaw G V h hV i clock := by
  unfold algorithmLaw
  simp_rw [mixtureAlgorithm_output_bankSplit]
  exact outputLaw_bankSplit (i.width*(clock.length+1)+1)
    ((mixtureAlgorithm G V h hV).coins.eval (pack clock (encodeInstance i)).length)
    (usedCoins_le G V h hV i clock)
    (fun used : Seed (i.width*(clock.length+1)+1) => outputConfiguration
      (mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits used)))))

/-- The certified bounded-coin algorithm samples the exact manuscript
mixture to the same additive total-variation bound. -/
theorem algorithmLaw_tv_le (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary) :
    (algorithmLaw G V h hV i clock).tv (targetLaw G V h hV i) ≤
      (i.width:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  rw [algorithmLaw_eq_samplerLaw]
  exact samplerLaw_tv_le G V h hV i clock

/-- Any larger physical seed bank gives the same canonical mixture law;
this allows a surrounding estimator to use its own polynomial budget. -/
theorem outputLaw_mixtureOutput_of_enoughSeed (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary) (total : ℕ)
    (hbudget : i.width*(clock.length+1)+1 ≤ total) :
    outputLaw total (fun seed => outputConfiguration (n := i.width)
      (mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed))))) =
        samplerLaw G V h hV i clock := by
  have he (seed : Seed total) :
      mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed))) =
        mixtureOutput G V h hV (pack clock (pack (encodeInstance i)
          (seedBits ((bankSplitEquiv _ _ hbudget seed).1)))) := by
    rw [seedBits_bankSplit _ _ hbudget seed,mixtureOutput_encoded_tail]
  simp_rw [he]
  exact outputLaw_bankSplit (i.width*(clock.length+1)+1) total hbudget
    (fun seed : Seed (i.width*(clock.length+1)+1) => outputConfiguration (n := i.width)
      (mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed)))))

theorem outputLaw_mixtureOutput_tv_le_of_enoughSeed (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary) (total : ℕ)
    (hbudget : i.width*(clock.length+1)+1 ≤ total) :
    (outputLaw total (fun seed => outputConfiguration (n := i.width)
      (mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed)))))).tv
        (targetLaw G V h hV i) ≤ (i.width:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  rw [outputLaw_mixtureOutput_of_enoughSeed G V h hV i clock total hbudget]
  exact samplerLaw_tv_le G V h hV i clock

end
end AdditiveDichotomyRebuild.BinaryMonomialMixtureSampler
