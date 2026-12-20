import AdditiveDichotomyRebuild.BinaryProductBernoulliSamplerMachine
import AdditiveDichotomyRebuild.BinaryAlgebraicBernoulli
import AdditiveDichotomyRebuild.BinaryConditionalMachineLookup

/-! Fixed finite algebraic probability tables. Natural index payloads select
fixed program branches; only the physical escaped stream controls iteration.
The actual output law follows from the explicit finite seed bijection. -/
namespace AdditiveDichotomyRebuild.BinaryProductBernoulliSampler

open ComputationalBitModel Computability DyadicSamplingApproximation
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryFramedListFold (stream)
open BinaryAlgebraicBernoulli
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

structure FixedProbability where
  value : ℝ
  algebraic : IsAlgebraic ℚ value
  nonneg : 0 ≤ value
  le_one : value ≤ 1

def bernoulliLaw (p : FixedProbability) : FiniteLaw Bool where
  mass b := if b then p.value else 1-p.value
  nonneg b := by cases b <;> simp [p.nonneg,p.le_one]
  total := by simp

def tableBitFrom : List FixedProbability → ℕ → Binary → Binary → Binary → Bool
  | [], _, _, _, _ => false
  | p :: ps, offset, clock, seed, item =>
      if decodeNat item = offset then sampleBit p.value p.algebraic clock seed
      else tableBitFrom ps (offset+1) clock seed item

def tableKernelFrom : List FixedProbability → ℕ → Binary → Binary
  | [], _, _ => [false]
  | p :: ps, offset, bits =>
      if decodeNat (secondPayload (secondPayload bits)) = offset then
        sampleOutput p.value p.algebraic
          (pack (firstPayload bits) (firstPayload (secondPayload bits)))
      else tableKernelFrom ps (offset+1) bits

theorem bitPolyTime_tableKernelFrom (entries : List FixedProbability) (offset : ℕ) :
    BitPolyTime (tableKernelFrom entries offset) := by
  induction entries generalizing offset with
  | nil => exact bitPolyTime_const [false]
  | cons p ps ih =>
    have hkey := (BinaryConditionalMachine.bitPolyTime_natPayloadEq_fixed offset).comp
      (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
    have hbranch := (bitPolyTime_sampleOutput p.value p.algebraic).comp
      (bitPolyTime_firstPayload.pair (bitPolyTime_firstPayload.comp bitPolyTime_secondPayload))
    simpa only [tableKernelFrom,Function.comp_def,pack,binaryCodec] using
      hkey.ite hbranch (ih (offset+1))

theorem tableKernelFrom_framed (entries : List FixedProbability) (offset : ℕ)
    (clock seed item : Binary) :
    tableKernelFrom entries offset (pack clock (pack seed item)) =
      [tableBitFrom entries offset clock seed item] := by
  induction entries generalizing offset with
  | nil => rfl
  | cons p ps ih =>
    simp only [tableKernelFrom,tableBitFrom,firstPayload_pack,secondPayload_pack]
    split_ifs <;> simp only [sampleOutput_pack,ih]

theorem tableBitFrom_select (entries : List FixedProbability) (offset : ℕ)
    (clock seed : Binary) (i : Fin entries.length) :
    tableBitFrom entries offset clock seed (encodeNat (offset+i.val)) =
      sampleBit (entries.get i).value (entries.get i).algebraic clock seed := by
  induction entries generalizing offset with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.add_zero,tableBitFrom,decode_encodeNat,ite_true,List.get_cons_zero]
    · have hn : offset+j.succ.val ≠ offset := by simp
      simp only [tableBitFrom,decode_encodeNat,hn,ite_false]
      have he : offset+j.succ.val = (offset+1)+j.val := by simp only [Fin.val_succ]; omega
      rw [he]
      exact ih (offset+1) j

def tableKernel (entries : List FixedProbability) : Binary → Binary := tableKernelFrom entries 0
def tableBit (entries : List FixedProbability) : Binary → Binary → Binary → Bool := tableBitFrom entries 0

theorem bitPolyTime_tableKernel (entries : List FixedProbability) : BitPolyTime (tableKernel entries) :=
  bitPolyTime_tableKernelFrom entries 0

theorem tableKernel_framed (entries : List FixedProbability) (clock seed item : Binary) :
    tableKernel entries (pack clock (pack seed item)) = [tableBit entries clock seed item] :=
  tableKernelFrom_framed entries 0 clock seed item

theorem tableBit_select (entries : List FixedProbability) (clock seed : Binary)
    (i : Fin entries.length) :
    tableBit entries clock seed (encodeNat i.val) =
      sampleBit (entries.get i).value (entries.get i).algebraic clock seed := by
  simpa only [tableBit,Nat.zero_add] using tableBitFrom_select entries 0 clock seed i

def indexStream (entries : List FixedProbability) {n : ℕ} (indices : Fin n → Fin entries.length) : Binary :=
  stream (List.ofFn (fun i => encodeNat (indices i).val))

theorem samplerOutput_table_seedBank (entries : List FixedProbability) (clock tail : Binary)
    (n : ℕ) (seed : Seed (n*(clock.length+1))) (indices : Fin n → Fin entries.length) :
    samplerOutput (tableKernel entries) (pack clock (pack (indexStream entries indices) (seedBits seed ++ tail))) =
      List.ofFn (fun i => sampleBit (entries.get (indices i)).value
        (entries.get (indices i)).algebraic clock (seedBits (blockEquiv n (clock.length+1) seed i))) := by
  rw [indexStream,samplerOutput_framed _ _ (tableKernel_framed entries),sampleItems_seedBank]
  simp only [tableBit_select]

theorem bernoulli_outputLaw_tv_le (p : FixedProbability) (clock : Binary) :
    (outputLaw (clock.length+1) (fun seed => sampleBit p.value p.algebraic clock (seedBits seed))).tv
      (bernoulliLaw p) ≤ (2:ℝ)^(-(clock.length:ℤ)) := by
  rw [FiniteLaw.tv_eq_half_l1]
  have h0 := fairProbability_sampleBit_error p.value p.algebraic p.nonneg p.le_one clock false
  have h1 := fairProbability_sampleBit_error p.value p.algebraic p.nonneg p.le_one clock true
  simp only [outputLaw_mass,bernoulliLaw,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true]
  simp only [Bool.false_eq_true,ite_false,ite_true] at h0 h1
  linarith

def canonicalTableOutput (entries : List FixedProbability) (clock : Binary) (n : ℕ)
    (indices : Fin n → Fin entries.length) (seed : Seed (n*(clock.length+1))) : Fin n → Bool :=
  fun i => sampleBit (entries.get (indices i)).value (entries.get (indices i)).algebraic clock
    (seedBits (blockEquiv n (clock.length+1) seed i))

/-- Product approximation for the exact block map used by the actual program. -/
theorem canonicalTableOutput_tv_le (entries : List FixedProbability) (clock : Binary) (n : ℕ)
    (indices : Fin n → Fin entries.length) :
    (outputLaw (n*(clock.length+1)) (canonicalTableOutput entries clock n indices)).tv
      (FiniteLaw.pi (fun i => bernoulliLaw (entries.get (indices i)))) ≤
        (n:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  unfold canonicalTableOutput
  exact outputLaw_blocks_tv_le_mul n (clock.length+1)
    (fun i seed => sampleBit (entries.get (indices i)).value
      (entries.get (indices i)).algebraic clock (seedBits seed))
    (fun i => bernoulliLaw (entries.get (indices i))) _
    (fun i => bernoulli_outputLaw_tv_le (entries.get (indices i)) clock)

end
end AdditiveDichotomyRebuild.BinaryProductBernoulliSampler
