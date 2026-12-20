import AdditiveDichotomyRebuild.BinaryNativeApplicationParserStream
import AdditiveDichotomyRebuild.BinaryNaturalComparison
import Mathlib.Data.List.FinRange

/-! Actual validity checks and canonical encoding for one native gate.
The only iteration over ports is compiled at the gate's fixed arity.
Width and port indices use the original total natural decoder. -/
namespace AdditiveDichotomyRebuild.BinaryNativeInstanceSanitize

open ComputationalBitModel Computability BinaryNativeApplicationParser
open BinaryBlockDecoderMachine BinarySecondBlockDecoder BinaryConditionalMachine
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryNaturalComparison

set_option backward.isDefEq.respectTransparency false

private theorem bitPolyTime_compare_le {f g : Binary → Binary} (hf : BitPolyTime f)
    (hg : BitPolyTime g) :
    BitPolyTime (fun bits => [decide (decodeNat (f bits) ≤ decodeNat (g bits))]) := by
  have h := bitPolyTime_compareBlocks.comp (hf.pair hg)
  have he (bits : Binary) :
      compareBlocks (pack (f bits) (g bits)) = [decide (decodeNat (f bits) ≤ decodeNat (g bits))] := by
    apply compareBlocks_accepted_exact _ _ (block (g bits)) _ []
    · exact readBlock_block_append _ _
    · simpa using readBlock_block_append (g bits) []
  have hp : BitPolyTime (fun bits => compareBlocks (pack (f bits) (g bits))) := by
    simpa only [Function.comp_def, pack, binaryCodec] using h
  simpa only [he] using hp

private theorem bitPolyTime_compare_lt {f g : Binary → Binary} (hf : BitPolyTime f)
    (hg : BitPolyTime g) :
    BitPolyTime (fun bits => [decide (decodeNat (f bits) < decodeNat (g bits))]) := by
  have h := (bitPolyTime_compare_le hg hf).ite (bitPolyTime_const [false]) (bitPolyTime_const [true])
  have he (bits : Binary) :
      (if decodeNat (g bits) ≤ decodeNat (f bits) then [false] else [true]) =
        [decide (decodeNat (f bits) < decodeNat (g bits))] := by
    by_cases hp : decodeNat (g bits) ≤ decodeNat (f bits)
    · simp [hp, not_lt_of_ge hp]
    · simp [hp, lt_of_not_ge hp]
  simpa only [he] using h

theorem bitPolyTime_compare_ne {f g : Binary → Binary} (hf : BitPolyTime f)
    (hg : BitPolyTime g) :
    BitPolyTime (fun bits => [decide (decodeNat (f bits) ≠ decodeNat (g bits))]) := by
  have h := (bitPolyTime_compare_le hf hg).ite (bitPolyTime_compare_lt hf hg)
    (bitPolyTime_const [true])
  have he (bits : Binary) :
      (if decodeNat (f bits) ≤ decodeNat (g bits)
        then [decide (decodeNat (f bits) < decodeNat (g bits))] else [true]) =
        [decide (decodeNat (f bits) ≠ decodeNat (g bits))] := by
    by_cases h₁ : decodeNat (f bits) ≤ decodeNat (g bits)
    · by_cases h₂ : decodeNat (f bits) = decodeNat (g bits)
      · simp [h₂]
      · simp [h₁, h₂, lt_of_le_of_ne h₁ h₂]
    · have h₂ : decodeNat (f bits) ≠ decodeNat (g bits) := by omega
      simp [h₁, h₂]
  simpa only [he] using h

private theorem bitPolyTime_all {α : Type} (items : List α) (f : α → Binary → Bool)
    (hf : ∀ a, BitPolyTime (fun bits => [f a bits])) :
    BitPolyTime (fun bits => [items.all (fun a => f a bits)]) := by
  induction items with
  | nil => exact bitPolyTime_const [true]
  | cons a items ih =>
    have h := (hf a).cond ih (bitPolyTime_const [false])
    have he (bits : Binary) :
        (if f a bits then [items.all (fun b => f b bits)] else [false]) =
          [(a :: items).all (fun b => f b bits)] := by
      cases ha : f a bits <;> simp [ha]
    simpa only [he] using h

def indexPayload (bits : Binary) : Binary := firstPayload (secondPayload bits)
def arityPayload (bits : Binary) : Binary := firstPayload (skipBlocks 1 (secondPayload bits))
def portPayload (idx : ℕ) (bits : Binary) : Binary :=
  firstPayload (skipBlocks (idx + 2) (secondPayload bits))

theorem bitPolyTime_indexPayload : BitPolyTime indexPayload :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload

theorem bitPolyTime_arityPayload : BitPolyTime arityPayload := by
  unfold arityPayload
  simpa only [Function.comp_def] using bitPolyTime_firstPayload.comp
    ((bitPolyTime_skipBlocks 1).comp bitPolyTime_secondPayload)

theorem bitPolyTime_portPayload (idx : ℕ) : BitPolyTime (portPayload idx) := by
  unfold portPayload
  simpa only [Function.comp_def] using bitPolyTime_firstPayload.comp
    ((bitPolyTime_skipBlocks (idx + 2)).comp bitPolyTime_secondPayload)

theorem portPayload_pack_length_le (idx : ℕ) (width item : Binary) :
    (portPayload idx (pack width item)).length ≤ item.length := by
  simp only [portPayload, secondPayload_pack]
  exact (BinaryNaturalPower.firstPayload_length_le _).trans
    ((skipBlocks_length_le_sub _ _).trans (Nat.sub_le _ _))

def candidatePorts (arity : ℕ) (bits : Binary) : List ℕ :=
  List.ofFn (fun i : Fin arity => decodeNat (portPayload i.val bits))

def candidate (S : Signature) (g : Fin S.size) (bits : Binary) : RawApplication :=
  (g.val, candidatePorts (S.arity g) bits)

def portAccept (arity : ℕ) (i : Fin arity) (bits : Binary) : Bool :=
  if decodeNat (portPayload i.val bits) < decodeNat (firstPayload bits) then
    (List.finRange arity).all (fun j =>
      if i = j then true else decide (decodeNat (portPayload i.val bits) ≠
        decodeNat (portPayload j.val bits)))
  else false

theorem bitPolyTime_portAccept (arity : ℕ) (i : Fin arity) :
    BitPolyTime (fun bits => [portAccept arity i bits]) := by
  let f (j : Fin arity) (bits : Binary) := if i = j then true else
    decide (decodeNat (portPayload i.val bits) ≠ decodeNat (portPayload j.val bits))
  have hf : BitPolyTime (fun bits => [(List.finRange arity).all (fun j => f j bits)]) := by
    apply bitPolyTime_all
    intro j
    dsimp only [f]
    by_cases h : i = j
    · simpa only [ite_eq_left h] using (bitPolyTime_const [true])
    · simpa only [ite_eq_right h] using bitPolyTime_compare_ne (bitPolyTime_portPayload i.val)
        (bitPolyTime_portPayload j.val)
  have h := (bitPolyTime_compare_lt (bitPolyTime_portPayload i.val) bitPolyTime_firstPayload).ite hf
    (bitPolyTime_const [false])
  have he (bits : Binary) :
      (if decodeNat (portPayload i.val bits) < decodeNat (firstPayload bits)
        then [(List.finRange arity).all (fun j => f j bits)] else [false]) =
          [portAccept arity i bits] := by
    unfold portAccept
    split_ifs <;> rfl
  simpa only [he] using h

def gateAccept (arity : ℕ) (bits : Binary) : Bool :=
  if decodeNat (arityPayload bits) = arity then
    (List.finRange arity).all (fun i => portAccept arity i bits)
  else false

theorem bitPolyTime_gateAccept (arity : ℕ) : BitPolyTime (fun bits => [gateAccept arity bits]) := by
  have hp : BitPolyTime (fun bits => [decide (decodeNat (arityPayload bits) = arity)]) := by
    simpa only [Function.comp_def] using (bitPolyTime_natPayloadEq_fixed arity).comp bitPolyTime_arityPayload
  have ht := hp.ite (bitPolyTime_all (List.finRange arity) (portAccept arity)
    (bitPolyTime_portAccept arity)) (bitPolyTime_const [false])
  have he (bits : Binary) :
      (if decodeNat (arityPayload bits) = arity then
        [(List.finRange arity).all (fun i => portAccept arity i bits)] else [false]) =
          [gateAccept arity bits] := by
    unfold gateAccept
    split_ifs <;> rfl
  simpa only [he] using ht

theorem gateAccept_iff (arity : ℕ) (bits : Binary) :
    gateAccept arity bits = true ↔ decodeNat (arityPayload bits) = arity ∧
      (candidatePorts arity bits).Nodup ∧
      ∀ w ∈ candidatePorts arity bits, w < decodeNat (firstPayload bits) := by
  unfold gateAccept
  by_cases hk : decodeNat (arityPayload bits) = arity
  · rw [ite_eq_left hk]
    simp only [hk, true_and, List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · intro h
      have hspec (i : Fin arity) :
          decodeNat (portPayload i.val bits) < decodeNat (firstPayload bits) ∧
            ∀ j : Fin arity, i ≠ j → decodeNat (portPayload i.val bits) ≠
              decodeNat (portPayload j.val bits) := by
        have hh := h i
        unfold portAccept at hh
        by_cases hb : decodeNat (portPayload i.val bits) < decodeNat (firstPayload bits)
        · refine ⟨hb, fun j hj => ?_⟩
          rw [ite_eq_left hb] at hh
          simpa only [ite_eq_right hj, decide_eq_true_eq] using
            (List.all_eq_true.mp hh j (List.mem_finRange _))
        · simp [hb] at hh
      refine ⟨?_, ?_⟩
      · rw [candidatePorts, List.nodup_ofFn]
        intro i j he
        by_contra hn
        exact (hspec i).2 j hn he
      · intro w hw
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
        exact (hspec i).1
    · rintro ⟨hn, hb⟩ i
      have hi := hb _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simp only [portAccept, ite_eq_left hi, List.all_eq_true, List.mem_finRange, true_implies]
      intro j
      by_cases he : i = j
      · simp [he]
      · rw [ite_eq_right he, decide_eq_true_eq]
        exact fun h => he (List.nodup_ofFn.mp hn h)
  · simp [hk]

private theorem bitPolyTime_encodePortFamily (n : ℕ) (f : Fin n → Binary → Binary)
    (hf : ∀ i, BitPolyTime (f i)) :
    BitPolyTime (fun bits => (List.ofFn (fun i => decodeNat (f i bits))).flatMap natCodec.put) := by
  induction n with
  | zero => exact bitPolyTime_const []
  | succ n ih =>
    have h₀ := BinaryCodecMachine.bitPolyTime_block.comp
      (bitPolyTime_canonicalNatural.comp (hf 0))
    have ht := ih (fun i => f i.succ) (fun i => hf i.succ)
    simpa only [List.ofFn_succ, List.flatMap_cons, Function.comp_def, natCodec] using h₀.append ht

def gateBranch (S : Signature) (g : Fin S.size) (bits : Binary) : Binary :=
  if gateAccept (S.arity g) bits then rawApplicationCodec.put (candidate S g bits) else []

theorem bitPolyTime_gateBranch (S : Signature) (g : Fin S.size) :
    BitPolyTime (gateBranch S g) := by
  have hports := bitPolyTime_encodePortFamily (S.arity g) _
    (fun i => bitPolyTime_portPayload i.val)
  have hcanonical : BitPolyTime (fun bits => rawApplicationCodec.put (candidate S g bits)) := by
    unfold candidate candidatePorts
    simp only [rawApplicationCodec, Codec.pair, Codec.list, List.length_ofFn]
    exact (bitPolyTime_const _).append ((bitPolyTime_const _).append hports)
  exact (bitPolyTime_gateAccept (S.arity g)).cond hcanonical (bitPolyTime_const [])

private theorem dispatch_cases (key : Binary → Binary) (entries : List (ℕ × (Binary → Binary)))
    (bits : Binary) :
    ((∀ e ∈ entries, decodeNat (key bits) ≠ e.1) ∧ dispatchNatural key (fun _ => []) entries bits = []) ∨
      ∃ e ∈ entries, decodeNat (key bits) = e.1 ∧
        dispatchNatural key (fun _ => []) entries bits = e.2 bits := by
  induction entries with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | cons e es ih =>
    obtain ⟨n, branch⟩ := e
    by_cases he : decodeNat (key bits) = n
    · exact Or.inr ⟨(n, branch), by simp, he, by simp [dispatchNatural, he]⟩
    · rcases ih with hnil | ⟨e, hem, hkey, hout⟩
      · refine Or.inl ⟨?_, by simp [dispatchNatural, he, hnil.2]⟩
        intro e hem
        rcases List.mem_cons.mp hem with rfl | hmem
        · exact he
        · exact hnil.1 e hmem
      · exact Or.inr ⟨e, by simp [hem], hkey, by simp [dispatchNatural, he, hout]⟩

private def gateBranches (S : Signature) : List (ℕ × (Binary → Binary)) :=
  List.ofFn (fun g : Fin S.size => (g.val, gateBranch S g))

def gateOutput (S : Signature) : Binary → Binary :=
  dispatchNatural indexPayload (fun _ => []) (gateBranches S)

theorem bitPolyTime_gateOutput (S : Signature) : BitPolyTime (gateOutput S) := by
  apply bitPolyTime_dispatchNatural bitPolyTime_indexPayload (bitPolyTime_const [])
  intro e he
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp he
  exact bitPolyTime_gateBranch S g

theorem gateOutput_cases (S : Signature) (bits : Binary) :
    gateOutput S bits = [] ∨
      ∃ g : Fin S.size, decodeNat (indexPayload bits) = g.val ∧
        gateOutput S bits = gateBranch S g bits := by
  rcases dispatch_cases indexPayload (gateBranches S) bits with hn | ⟨e, he, hk, hv⟩
  · exact Or.inl hn.2
  · obtain ⟨g, rfl⟩ := List.mem_ofFn.mp he
    exact Or.inr ⟨g, hk, hv⟩

theorem gateOutput_gate (S : Signature) (bits : Binary) (g : Fin S.size)
    (hindex : decodeNat (indexPayload bits) = g.val) :
    gateOutput S bits = gateBranch S g bits := by
  rcases dispatch_cases indexPayload (gateBranches S) bits with hn | ⟨e, he, hk, hv⟩
  · exact (hn.1 (g.val, gateBranch S g) (List.mem_ofFn.mpr ⟨g, rfl⟩) hindex).elim
  · obtain ⟨g', rfl⟩ := List.mem_ofFn.mp he
    have hg : g = g' := Fin.ext (hindex.symm.trans hk)
    subst g'
    exact hv

theorem gateOutput_valid (S : Signature) (bits : Binary) :
    gateOutput S bits = [] ∨
      ∃ a, a.Valid S (decodeNat (firstPayload bits)) ∧ gateOutput S bits = rawApplicationCodec.put a := by
  rcases gateOutput_cases S bits with hnil | ⟨g, _, hg⟩
  · exact Or.inl hnil
  · unfold gateBranch at hg
    by_cases ha : gateAccept (S.arity g) bits = true
    · have h := (gateAccept_iff _ _).mp ha
      exact Or.inr ⟨candidate S g bits, ⟨g.isLt, by simp [candidate, candidatePorts], h.2⟩,
        by simpa only [ite_eq_left ha] using hg⟩
    · exact Or.inl (by simpa only [ite_eq_right ha] using hg)

private theorem encodeNat_length_le_nat (n : ℕ) : (encodeNat n).length ≤ n := by
  apply BinaryNaturalPower.canonical_length_le _ (BinaryAdditionMachine.canonical_encodeNat _)
  rw [BinaryAdditionMachine.valueBits_encodeNat]
  exact Nat.lt_two_pow_self

private theorem flatMap_put_length_le (ports : List ℕ) (len : ℕ)
    (h : ∀ a ∈ ports, (natCodec.put a).length ≤ len) :
    (ports.flatMap natCodec.put).length ≤ ports.length * len := by
  induction ports with
  | nil => simp
  | cons a ports ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem gateOutput_pack_length_le (S : Signature) (width item : Binary) :
    (gateOutput S (pack width item)).length ≤
      (2*S.size + 5*blockBudget S + 2) * (item.length + 1) := by
  rcases gateOutput_cases S (pack width item) with hnil | ⟨g, _, hg⟩
  · simp [hnil]
  · rw [hg]
    unfold gateBranch
    split_ifs
    · have hk : S.arity g ≤ blockBudget S :=
        (Finset.le_sup (f := S.arity) (Finset.mem_univ g)).trans (by simp [blockBudget])
      have hports : ((candidatePorts (S.arity g) (pack width item)).flatMap natCodec.put).length ≤
          S.arity g * (2*item.length + 3) := by
        have h := flatMap_put_length_le (candidatePorts (S.arity g) (pack width item))
          (2*item.length + 3) (by
            intro a ha
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
            have h := BinaryNaturalPower.encode_decode_length (portPayload i.val (pack width item))
            have hlen := portPayload_pack_length_le i.val width item
            simp only [natCodec, length_block]
            omega)
        simpa only [candidatePorts, List.length_ofFn] using h
      have hindex := encodeNat_length_le_nat g.val
      have harity := encodeNat_length_le_nat (S.arity g)
      have hmul := Nat.mul_le_mul_right (2*item.length+3) hk
      have hglt := g.isLt
      simp only [rawApplicationCodec, candidate, Codec.pair, Codec.list, candidatePorts,
        List.length_append, List.length_ofFn, natCodec, length_block] at hports ⊢
      nlinarith
    · simp

end AdditiveDichotomyRebuild.BinaryNativeInstanceSanitize
