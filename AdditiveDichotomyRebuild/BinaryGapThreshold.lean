import AdditiveDichotomyRebuild.BinaryGapInput
import AdditiveDichotomyRebuild.RationalToDyadic
import AdditiveDichotomyRebuild.BinaryFramedArrayCore

/-! Exact integer arithmetic for the cutoff in the recorded number of trials. -/
namespace AdditiveDichotomyRebuild.BinaryGapThreshold
open ComputationalBitModel VariableGapSpecification Computability
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryNativeApplicationParser
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack productPayload_pack)
open BinaryNaturalMultiplication (productPayload bitPolyTime_productPayload)
open BinaryNaturalAddition (sumPayload bitPolyTime_sumPayload)
open BinaryNaturalDivision (sumPayload_pack bitPolyTime_const bitPolyTime_divisionBlocks)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryFramedArray (increment decrement bitPolyTime_increment bitPolyTime_decrement)
set_option backward.isDefEq.respectTransparency false

def product (a b : Binary → Binary) : Binary → Binary := productPayload ∘ fun x => pack (a x) (b x)
def sum (a b : Binary → Binary) : Binary → Binary := sumPayload ∘ fun x => pack (a x) (b x)

theorem bitPolyTime_product {a b : Binary → Binary} (ha : BitPolyTime a) (hb : BitPolyTime b) :
    BitPolyTime (product a b) := bitPolyTime_productPayload.comp (bitPolyTime_pack ha hb)
theorem bitPolyTime_sum {a b : Binary → Binary} (ha : BitPolyTime a) (hb : BitPolyTime b) :
    BitPolyTime (sum a b) := bitPolyTime_sumPayload.comp (bitPolyTime_pack ha hb)

@[simp] theorem product_value (a b : Binary → Binary) (x : Binary) :
    product a b x = encodeNat (decodeNat (a x) * decodeNat (b x)) := by
  simp only [product,Function.comp_apply,productPayload_pack]
@[simp] theorem sum_value (a b : Binary → Binary) (x : Binary) :
    sum a b x = encodeNat (decodeNat (a x) + decodeNat (b x)) := by
  simp only [sum,Function.comp_apply,sumPayload_pack]

def power (sq : Bool) : Binary → Binary := if sq then product id id else id
theorem bitPolyTime_power (sq : Bool) : BitPolyTime (power sq) := by
  cases sq
  · exact bitPolyTime_id
  · exact bitPolyTime_product bitPolyTime_id bitPolyTime_id
def powered (sq : Bool) (n : ℕ) : ℕ := if sq then n^2 else n
@[simp] theorem power_decode (sq : Bool) (bits : Binary) :
    decodeNat (power sq bits) = powered sq (decodeNat bits) := by
  cases sq <;> simp [power,powered,pow_two]

def thresholdNumerator (sq : Bool) : Binary → Binary := power sq ∘ firstPayload
def thresholdDenominator (sq : Bool) : Binary → Binary := power sq ∘ increment ∘ secondPayload

theorem bitPolyTime_thresholdNumerator (sq : Bool) : BitPolyTime (thresholdNumerator sq) :=
  (bitPolyTime_power sq).comp bitPolyTime_firstPayload
theorem bitPolyTime_thresholdDenominator (sq : Bool) : BitPolyTime (thresholdDenominator sq) :=
  (bitPolyTime_power sq).comp (bitPolyTime_increment.comp bitPolyTime_secondPayload)

def lowFields : Binary → Binary := secondPayload
def highFields : Binary → Binary := skipBlocks 2 ∘ secondPayload

def midpointNumerator (sq : Bool) : Binary → Binary :=
  sum (product (thresholdNumerator sq ∘ lowFields) (thresholdDenominator sq ∘ highFields))
      (product (thresholdNumerator sq ∘ highFields) (thresholdDenominator sq ∘ lowFields))

def midpointDenominator (sq : Bool) : Binary → Binary :=
  product (fun _ => encodeNat 2)
    (product (thresholdDenominator sq ∘ lowFields) (thresholdDenominator sq ∘ highFields))

theorem bitPolyTime_midpointNumerator (sq : Bool) : BitPolyTime (midpointNumerator sq) := by
  have hl := bitPolyTime_secondPayload
  have hh := (bitPolyTime_skipBlocks 2).comp bitPolyTime_secondPayload
  exact bitPolyTime_sum
    (bitPolyTime_product ((bitPolyTime_thresholdNumerator sq).comp hl)
      ((bitPolyTime_thresholdDenominator sq).comp hh))
    (bitPolyTime_product ((bitPolyTime_thresholdNumerator sq).comp hh)
      ((bitPolyTime_thresholdDenominator sq).comp hl))

theorem bitPolyTime_midpointDenominator (sq : Bool) : BitPolyTime (midpointDenominator sq) := by
  have hl := bitPolyTime_secondPayload
  have hh := (bitPolyTime_skipBlocks 2).comp bitPolyTime_secondPayload
  exact bitPolyTime_product (bitPolyTime_const _)
    (bitPolyTime_product ((bitPolyTime_thresholdDenominator sq).comp hl)
      ((bitPolyTime_thresholdDenominator sq).comp hh))

def dividend (sq : Bool) : Binary → Binary :=
  sum (product (RationalToDyadic.lengthPayload ∘ firstPayload) (midpointNumerator sq))
    (decrement ∘ midpointDenominator sq)

/-- The request is the physical trial clock paired with the threshold suffix. -/
def output (sq : Bool) : Binary → Binary :=
  firstPayload ∘ BinaryNaturalDivision.divisionBlocks ∘
    fun x => pack (dividend sq x) (midpointDenominator sq x)

theorem bitPolyTime_output (sq : Bool) : BitPolyTime (output sq) := by
  have hd := bitPolyTime_midpointDenominator sq
  have ht := RationalToDyadic.bitPolyTime_lengthPayload.comp bitPolyTime_firstPayload
  have hdiv := bitPolyTime_sum (bitPolyTime_product ht (bitPolyTime_midpointNumerator sq))
    (bitPolyTime_decrement.comp hd)
  exact bitPolyTime_firstPayload.comp (bitPolyTime_divisionBlocks.comp (bitPolyTime_pack hdiv hd))

def midpointNaturalNumerator (sq : Bool) (a b : Threshold) : ℕ :=
  powered sq a.1 * powered sq (b.2+1) + powered sq b.1 * powered sq (a.2+1)
def midpointNaturalDenominator (sq : Bool) (a b : Threshold) : ℕ :=
  2 * (powered sq (a.2+1) * powered sq (b.2+1))

theorem midpointNaturalDenominator_pos (sq : Bool) (a b : Threshold) :
    0 < midpointNaturalDenominator sq a b := by
  cases sq <;> simp [midpointNaturalDenominator,powered]

def cutoff (sq : Bool) (M : ℕ) (a b : Threshold) : ℕ :=
  (M * midpointNaturalNumerator sq a b + (midpointNaturalDenominator sq a b-1)) /
    midpointNaturalDenominator sq a b

theorem cutoff_le_iff (sq : Bool) (M count : ℕ) (a b : Threshold) :
    cutoff sq M a b ≤ count ↔ M * midpointNaturalNumerator sq a b ≤
      count * midpointNaturalDenominator sq a b := by
  have h := midpointNaturalDenominator_pos sq a b
  unfold cutoff
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h, Nat.succ_mul]
  omega

noncomputable def probabilityThreshold (sq : Bool) (a : Threshold) : ℝ :=
  if sq then a.value^2 else a.value

theorem probabilityThreshold_eq (sq : Bool) (a : Threshold) :
    probabilityThreshold sq a = (powered sq a.1:ℝ) / (powered sq (a.2+1):ℝ) := by
  cases sq <;>
    simp [probabilityThreshold,Threshold.value,Threshold.rat,powered,div_pow]

noncomputable def midpoint (sq : Bool) (a b : Threshold) : ℝ :=
  (probabilityThreshold sq a + probabilityThreshold sq b)/2

theorem midpoint_eq_ratio (sq : Bool) (a b : Threshold) :
    midpoint sq a b = (midpointNaturalNumerator sq a b:ℝ) / (midpointNaturalDenominator sq a b:ℝ) := by
  have ha : (0:ℝ) < powered sq (a.2+1) := by cases sq <;> simp [powered] <;> positivity
  have hb : (0:ℝ) < powered sq (b.2+1) := by cases sq <;> simp [powered] <;> positivity
  simp only [midpoint,probabilityThreshold_eq,midpointNaturalNumerator,midpointNaturalDenominator,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  field_simp [ha.ne',hb.ne']

theorem cutoff_le_iff_real (sq : Bool) (M count : ℕ) (a b : Threshold) :
    cutoff sq M a b ≤ count ↔ (M:ℝ)*midpoint sq a b ≤ count := by
  rw [cutoff_le_iff,midpoint_eq_ratio,← mul_div_assoc,
    div_le_iff₀ (show (0:ℝ) < midpointNaturalDenominator sq a b by
      exact_mod_cast midpointNaturalDenominator_pos sq a b)]
  exact_mod_cast Iff.rfl

private theorem five_fields (xs : List Binary) (h : xs.length = 5) :
    ∃ a b c d e, xs = [a,b,c,d,e] := by
  rcases xs with _ | ⟨a,xs⟩ <;> simp at h
  rcases xs with _ | ⟨b,xs⟩ <;> simp at h
  rcases xs with _ | ⟨c,xs⟩ <;> simp at h
  rcases xs with _ | ⟨d,xs⟩ <;> simp at h
  rcases xs with _ | ⟨e,xs⟩ <;> simp at h
  subst xs
  exact ⟨a,b,c,d,e,rfl⟩

theorem suffixPayloads {suffix : Binary} {a b : Threshold} {budget : Binary}
    (h : BinaryGapInput.suffixCodec.decode suffix = some (a,b,budget)) :
    ∃ u v w z, suffix = BinaryFramedListFold.stream [u,v,w,z,budget] ∧
      (decodeNat u,decodeNat v) = a ∧ (decodeNat w,decodeNat z) = b := by
  have hg := BinaryGapInput.suffixCodec.get_eq_of_decode_eq h
  obtain ⟨xs,hlen,he,_⟩ := BinaryGapInput.suffixCodec_shape suffix (a,b,budget) [] hg
  obtain ⟨u,v,w,z,e,rfl⟩ := five_fields xs hlen
  simp only [List.append_nil] at he
  rw [he] at hg
  have hlast : readBlock (block e) = some (e,[]) := by
    simpa only [List.append_nil] using readBlock_block_append e []
  have hf : ((decodeNat u,decodeNat v),(decodeNat w,decodeNat z),e) = (a,b,budget) := by
    simpa [BinaryGapInput.suffixCodec,thresholdCodec,Codec.pair,natCodec,binaryCodec,
      BinaryFramedListFold.stream,List.append_assoc,hlast] using hg
  have ha := congrArg (fun p : BinaryGapInput.ThresholdSuffix => p.1) hf
  have hb := congrArg (fun p : BinaryGapInput.ThresholdSuffix => p.2.1) hf
  have he' : e = budget := congrArg (fun p : BinaryGapInput.ThresholdSuffix => p.2.2) hf
  subst e
  exact ⟨u,v,w,z,he,ha,hb⟩

theorem output_decoded (sq : Bool) (clock suffix : Binary) {a b : Threshold} {budget : Binary}
    (h : BinaryGapInput.suffixCodec.decode suffix = some (a,b,budget)) :
    output sq (pack clock suffix) = encodeNat (cutoff sq clock.length a b) := by
  obtain ⟨u,v,w,z,rfl,rfl,rfl⟩ := suffixPayloads h
  let bits := pack clock (BinaryFramedListFold.stream [u,v,w,z,budget])
  have hl : lowFields bits = block u ++ (block v ++ (block w ++ (block z ++ block budget))) := by
    rw [show lowFields bits = secondPayload bits from rfl]
    unfold bits
    rw [secondPayload_pack]
    simp [BinaryFramedListFold.stream]
  have hh : highFields bits = block w ++ (block z ++ block budget) := by
    change skipBlocks 2 (lowFields bits) = _
    rw [hl]
    simp only [skipBlocks, afterFirstBlock_block_append]
  have hls : secondPayload (lowFields bits) = v := by
    rw [hl, ← List.append_assoc, secondPayload_blocks]
  have hhs : secondPayload (highFields bits) = z := by
    rw [hh, ← List.append_assoc, secondPayload_blocks]
  have hn : decodeNat (midpointNumerator sq bits) =
      midpointNaturalNumerator sq (decodeNat u,decodeNat v) (decodeNat w,decodeNat z) := by
    simp only [midpointNumerator,midpointNaturalNumerator,sum_value,product_value,decode_encodeNat,
      Function.comp_apply,thresholdNumerator,thresholdDenominator,power_decode,hl,hh,
      firstPayload_block_append,secondPayload,afterFirstBlock_block_append,
      BinaryFramedArray.increment_formula]
  have hd : decodeNat (midpointDenominator sq bits) =
      midpointNaturalDenominator sq (decodeNat u,decodeNat v) (decodeNat w,decodeNat z) := by
    simp only [midpointDenominator,midpointNaturalDenominator,product_value,decode_encodeNat,
      Function.comp_apply,thresholdDenominator,power_decode,hls,hhs,
      BinaryFramedArray.increment_formula]
  have hD : 0 < decodeNat (secondPayload (pack (dividend sq bits) (midpointDenominator sq bits))) := by
    rw [secondPayload_pack, hd]
    exact midpointNaturalDenominator_pos _ _ _
  change output sq bits = _
  simp only [output, Function.comp_apply, BinaryNaturalDivision.divisionBlocks_formula _ hD,
    natCodec, firstPayload_pack, secondPayload_pack, firstPayload_block_append]
  simp only [dividend,sum_value,product_value, Function.comp_apply,decode_encodeNat,
    BinaryFramedArray.decrement_formula, RationalToDyadic.lengthPayload_formula,
    hn,hd,cutoff,bits,firstPayload_pack]

end AdditiveDichotomyRebuild.BinaryGapThreshold
