import AdditiveDichotomyRebuild.BinaryAlgebraicPauliSamplingTable
import AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuitGate
import AdditiveDichotomyRebuild.BinaryTakeByLength

/-! A physical scan collapses each three sampled bits into the agreed
two-bit Pauli-label code. Its loop is charged by the input's physical
length, with an internally proved bound on every raw intermediate state. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicPauliSampling
open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const bitPolyTime_tail)
open BinaryFiniteLocalPauliCircuit (localCode tupleCode)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def tripleCode (bits : Binary) : Binary :=
  BinaryTakeByLength.headBit bits ++
    (if bits.headD false then BinaryTakeByLength.headBit bits.tail.tail
      else BinaryTakeByLength.headBit bits.tail)

theorem bitPolyTime_tripleCode : BitPolyTime tripleCode := by
  have hhead := BinaryConditionalMachine.HeadTest.bitPolyTime_output (fun b => b.getD false)
  have he : (fun bits : Binary => [bits.head?.getD false]) = (fun bits => [bits.headD false]) := by
    funext bits; cases bits <;> rfl
  rw [he] at hhead
  have htail := BinaryTakeByLength.bitPolyTime_headBit.comp bitPolyTime_tail
  have htail₂ := htail.comp bitPolyTime_tail
  unfold tripleCode
  exact BinaryTakeByLength.bitPolyTime_headBit.append (hhead.cond htail₂ htail)

@[simp] theorem tripleCode_length (bits : Binary) : (tripleCode bits).length = 2 := by
  unfold tripleCode
  split_ifs <;> rfl

theorem tripleCode_ofFn (t : Fin 3 → Bool) : tripleCode (List.ofFn t) = localCode (treeLabel t) := by
  have h : List.ofFn t = [t 0,t 1,t 2] := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      have hi3 : i < 3 := by simpa using hi
      interval_cases i <;> simp
  rw [h]
  cases h₀ : t 0 <;> cases h₁ : t 1 <;> cases h₂ : t 2 <;>
    simp [tripleCode,BinaryTakeByLength.headBit,treeLabel,localCode,h₀,h₁,h₂]

def collapseStep (bits : Binary) : Binary :=
  pack (firstPayload bits ++ (if secondPayload bits = [] then [] else tripleCode (secondPayload bits)))
    (secondPayload bits).tail.tail.tail

theorem bitPolyTime_collapseStep : BitPolyTime collapseStep := by
  have hg := BinaryConditionalMachine.bitPolyTime_eq_nil.comp bitPolyTime_secondPayload
  have hv := hg.ite (bitPolyTime_const []) (bitPolyTime_tripleCode.comp bitPolyTime_secondPayload)
  unfold collapseStep
  exact (bitPolyTime_firstPayload.append hv).pair
    (bitPolyTime_tail.comp (bitPolyTime_tail.comp (bitPolyTime_tail.comp bitPolyTime_secondPayload)))

theorem collapseStep_sum (bits : Binary) :
    (firstPayload (collapseStep bits)).length + (secondPayload (collapseStep bits)).length ≤
      (firstPayload bits).length + (secondPayload bits).length + 2 := by
  simp only [collapseStep,firstPayload_pack,secondPayload_pack,List.length_append]
  split_ifs <;> simp only [List.length_nil,tripleCode_length,List.length_tail] <;> omega

theorem collapseIterate_sum (bits : Binary) (k : ℕ) :
    (firstPayload (collapseStep^[k] bits)).length + (secondPayload (collapseStep^[k] bits)).length ≤
      (firstPayload bits).length + (secondPayload bits).length + 2*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hh := collapseStep_sum (collapseStep^[k] bits)
    omega

theorem collapseIntermediateSize : PolynomialIntermediateSize collapseStep (6*Polynomial.X+2) := by
  intro bits count stage hs
  cases stage with
  | zero =>
    simp only [Function.iterate_zero_apply,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_X]
    omega
  | succ k =>
    have hh := collapseIterate_sum bits (k+1)
    have hf := BinaryNaturalPower.firstPayload_length_le bits
    have hs₂ := BinaryNaturalPower.secondPayload_length_le bits
    have he : (collapseStep^[k+1] bits).length =
      2*((firstPayload (collapseStep^[k+1] bits)).length+
        (secondPayload (collapseStep^[k+1] bits)).length)+2 := by
      rw [Function.iterate_succ_apply']
      simp only [collapseStep,firstPayload_pack,secondPayload_pack]
      simp only [pack,List.length_append,length_block]
      omega
    rw [he]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    omega

def collapseOutput (bits : Binary) : Binary :=
  firstPayload (unaryIteration collapseStep (pack (pack [] bits)
    (BinaryUnaryLengthMachine.lengthClock bits)))

theorem bitPolyTime_collapseOutput : BitPolyTime collapseOutput := by
  have hi := ((bitPolyTime_const []).pair bitPolyTime_id).pair
    BinaryUnaryLengthMachine.bitPolyTime_lengthClock
  unfold collapseOutput
  simpa only [Function.comp_def,pack,binaryCodec,id_eq] using bitPolyTime_firstPayload.comp
    ((bitPolyTime_collapseStep.unaryIteration _ collapseIntermediateSize).comp hi)

theorem collapseStep_pack_empty (out : Binary) : collapseStep (pack out []) = pack out [] := by
  simp [collapseStep]

theorem collapseStep_pack_triple (out rest : Binary) (t : Fin 3 → Bool) :
    collapseStep (pack out (List.ofFn t ++ rest)) = pack (out ++ localCode (treeLabel t)) rest := by
  have ht : List.ofFn t = [t 0,t 1,t 2] := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      have hi3 : i < 3 := by simpa using hi
      interval_cases i <;> simp
  rw [ht]
  simp only [collapseStep,firstPayload_pack,secondPayload_pack,List.cons_append,
    List.cons_ne_nil,ite_false,List.tail_cons,List.nil_append]
  have he : tripleCode (t 0 :: t 1 :: t 2 :: rest) = tripleCode (List.ofFn t) := by
    rw [ht]
    cases h : t 0 <;> simp [tripleCode,BinaryTakeByLength.headBit]
  rw [he,tripleCode_ofFn]

theorem collapseIterate_items (items : List (Fin 3 → Bool)) (out : Binary) (fuel : ℕ)
    (hfuel : items.length ≤ fuel) :
    collapseStep^[fuel] (pack out ((items.map List.ofFn).flatten)) =
      pack (out ++ (items.map (fun t => localCode (treeLabel t))).flatten) [] := by
  induction items generalizing out fuel with
  | nil =>
    simp only [List.map_nil,List.flatten_nil,List.append_nil]
    induction fuel with
    | zero => rfl
    | succ fuel ih => rw [Function.iterate_succ_apply',ih (by simp),collapseStep_pack_empty]
  | cons t items ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      rw [Function.iterate_succ_apply,List.map_cons,List.flatten_cons,collapseStep_pack_triple]
      rw [ih _ _ (by simpa using hfuel)]
      simp only [List.map_cons,List.flatten_cons,List.append_assoc]

theorem collapseOutput_items (items : List (Fin 3 → Bool)) :
    collapseOutput ((items.map List.ofFn).flatten) =
      (items.map (fun t => localCode (treeLabel t))).flatten := by
  have hlen : ((items.map List.ofFn).flatten).length = 3*items.length := by
    induction items with
    | nil => rfl
    | cons t items ih => simp [ih,Nat.mul_add,Nat.add_comm]; omega
  simp only [collapseOutput,unaryIteration,firstPayload_pack,secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length]
  rw [collapseIterate_items items [] _ (by omega),firstPayload_pack,List.nil_append]

end
end AdditiveDichotomyRebuild.BinaryAlgebraicPauliSampling
