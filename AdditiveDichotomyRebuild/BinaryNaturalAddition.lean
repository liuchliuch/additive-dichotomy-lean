import AdditiveDichotomyRebuild.BinaryPairPreparationMachine
import AdditiveDichotomyRebuild.BitMachineComposition

/-! Total polynomial-time addition of two escaped natural payloads. Both
accepted noncanonical payloads and malformed inputs have actual finite-machine
execution proofs. The result is a complete escaped output block. -/
namespace AdditiveDichotomyRebuild.BinaryPairPreparation

open ComputationalBitModel Turing TM2

def runtime (bits : Binary) : ℕ :=
  let p := parse bits []
  if p.ok then
    let a := normalizeReverse p.reversed
    let q := parse p.remainder []
    if q.ok then
      finishSteps q.remainder a (normalizeReverse q.reversed) +
        (1 + (parseSteps p.remainder + (1 + parseSteps bits)))
    else
      (q.reversed.length + 1) +
        ((a.length + 1) + (parseSteps p.remainder + (1 + parseSteps bits)))
  else
    1 + ((p.reversed.length + 1) + parseSteps bits)

theorem runtime_le (bits : Binary) : runtime bits ≤ 12 * bits.length + 20 := by
  have hp := parse_bounds bits []
  have hq := parse_bounds (parse bits []).remainder []
  have ha := normalizeReverse_length (parse bits []).reversed
  have hb := normalizeReverse_length (parse (parse bits []).remainder []).reversed
  have hs := parseSteps_le bits
  have ht := parseSteps_le (parse bits []).remainder
  have hf := finishSteps_le (parse (parse bits []).remainder []).remainder
    (normalizeReverse (parse bits []).reversed)
    (normalizeReverse (parse (parse bits []).remainder []).reversed)
  simp only [List.length_nil, Nat.add_zero] at hp hq
  dsimp only [runtime]
  split_ifs <;> omega

theorem run_total (bits : Binary) :
    tick^[runtime bits] (some (cfg (some .first) bits [] [])) =
      some (cfg none (prepare bits) [] []) := by
  have first := first_parse bits [] []
  dsimp only [runtime, prepare]
  generalize hp : parse bits [] = p at first ⊢
  cases hpo : p.ok with
  | false =>
      simp only [hpo, Bool.false_eq_true, ite_false] at first ⊢
      have hempty : p.remainder = [] := by
        have hf : (parse bits []).ok = false := by rw [hp, hpo]
        simpa only [hp] using parse_failure_remainder bits [] hf
      rw [hempty] at first
      rw [Function.iterate_add_apply,
        Function.iterate_add_apply tick (p.reversed.length + 1), first, rejectFirst_pass]
      simp
  | true =>
      simp only [hpo, ite_true] at first ⊢
      have firstNormalized :
          tick^[1 + parseSteps bits] (some (cfg (some .first) bits [] [])) =
            some (cfg (some .second) p.remainder (normalizeReverse p.reversed) []) := by
        rw [Function.iterate_add_apply, first]
        simp
      have second := second_parse p.remainder [] (normalizeReverse p.reversed)
      generalize hq : parse p.remainder [] = q at second ⊢
      cases hqo : q.ok with
      | false =>
          simp only [hqo, Bool.false_eq_true, ite_false] at second ⊢
          have hempty : q.remainder = [] := by
            have hf : (parse p.remainder []).ok = false := by rw [hq, hqo]
            simpa only [hq] using parse_failure_remainder p.remainder [] hf
          rw [hempty] at second
          rw [Function.iterate_add_apply,
            Function.iterate_add_apply tick ((normalizeReverse p.reversed).length + 1),
            Function.iterate_add_apply tick (parseSteps p.remainder),
            firstNormalized, second, rejectFirst_pass, rejectSecond_pass]
      | true =>
          simp only [hqo, ite_true] at second ⊢
          rw [Function.iterate_add_apply,
            Function.iterate_add_apply tick 1,
            Function.iterate_add_apply tick (parseSteps p.remainder), firstNormalized, second]
          simp only [Function.iterate_one, tick_normalize_second]
          exact finish_run _ _ _

@[simp] theorem init_eq (bits : Binary) : initList tm bits = cfg (some .first) bits [] [] := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

@[simp] theorem halt_eq (bits : Binary) : haltList tm bits = cfg none bits [] [] := by
  unfold haltList cfg
  congr 1
  funext k
  cases k <;> rfl

def outputsWithin (bits : Binary) :
    machine.OutputsWithin bits (prepare bits) (12 * bits.length + 20) where
  steps := runtime bits
  evals_in_steps := by
    change tick^[runtime bits] (some (initList tm (bits.map id))) =
      some (haltList tm ((prepare bits).map id))
    simp only [List.map_id_fun]
    dsimp only [id]
    rw [init_eq, halt_eq]
    exact run_total bits
  steps_le_m := runtime_le bits

theorem bitPolyTime_prepare : BitPolyTime prepare := by
  refine ⟨machine, 12 * Polynomial.X + 20, ?_⟩
  intro bits
  simpa using (show Nonempty (machine.OutputsWithin bits (prepare bits)
    (12 * bits.length + 20)) from ⟨outputsWithin bits⟩)

end AdditiveDichotomyRebuild.BinaryPairPreparation

namespace AdditiveDichotomyRebuild.BinaryNaturalAddition

open ComputationalBitModel Computability BinaryAdditionMachine BinaryPairPreparation

/-- A total parser/preparation machine followed by the actual finite adder. -/
def sumPayload (bits : Binary) : Binary := addRaw false (prepare bits)

/-- One complete escaped output block; malformed inputs produce the encoding
of zero. Accepted inputs need not be canonical natural encodings. -/
def sumBlocks (bits : Binary) : Binary := block (sumPayload bits)

theorem bitPolyTime_sumPayload : BitPolyTime sumPayload :=
  bitPolyTime_addRaw.comp bitPolyTime_prepare

theorem bitPolyTime_sumBlocks : BitPolyTime sumBlocks :=
  BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_sumPayload

theorem sumPayload_accepted (bits a tail b suffix : Binary)
    (ha : readBlock bits = some (a, tail))
    (hb : readBlock tail = some (b, suffix)) :
    decodeNat (sumPayload bits) = decodeNat a + decodeNat b := by
  change decodeNat (addRaw false (prepare bits)) = _
  rw [prepare_accepted bits a tail b suffix ha hb]
  change decodeNat (addBits (normalizePayload a) (normalizePayload b)) = _
  rw [decodeNat_addBits _ _ (normalizePayload_canonical a) (normalizePayload_canonical b),
    normalizePayload_decodeNat, normalizePayload_decodeNat]

theorem sumBlocks_accepted (bits a tail b suffix : Binary)
    (ha : readBlock bits = some (a, tail))
    (hb : readBlock tail = some (b, suffix)) :
    natCodec.decode (sumBlocks bits) = some (decodeNat a + decodeNat b) := by
  have hsum := sumPayload_accepted bits a tail b suffix ha hb
  have hr : readBlock (block (sumPayload bits)) = some (sumPayload bits, []) := by
    simpa using readBlock_block_append (sumPayload bits) []
  simp [Codec.decode, sumBlocks, natCodec, hr, hsum]

/-- Correct for every input accepted by the actual natural codec, including
zero-ended payloads whose decoder supplies an implicit high one bit. -/
theorem sumBlocks_natCodec_accepted (bits tail suffix : Binary) (a b : ℕ)
    (ha : natCodec.get bits = some (a, tail))
    (hb : natCodec.get tail = some (b, suffix)) :
    natCodec.decode (sumBlocks bits) = some (a + b) := by
  cases hp : readBlock bits with
  | none => simp [natCodec, hp] at ha
  | some p =>
      rcases p with ⟨x, rest⟩
      simp only [natCodec, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      cases hq : readBlock rest with
      | none => simp [natCodec, hq] at hb
      | some q =>
          rcases q with ⟨y, final⟩
          simp only [natCodec, hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact sumBlocks_accepted bits x rest y final hp hq

theorem sumBlocks_natCodec_put (a b : ℕ) :
    natCodec.decode (sumBlocks (natCodec.put a ++ natCodec.put b)) = some (a + b) := by
  apply sumBlocks_natCodec_accepted _ (natCodec.put b) [] a b
  · exact natCodec.get_put a _
  · simpa using natCodec.get_put b []

theorem canonical_value_positive (bits : Binary) :
    Canonical bits → bits ≠ [] → 0 < valueBits bits := by
  induction bits with
  | nil => intro _ h; contradiction
  | cons b bits ih =>
      intro hc _
      cases bits with
      | nil =>
          have hb : b = true := hc
          subst b
          decide
      | cons c cs =>
          have ht := ih (canonical_tail hc) (List.cons_ne_nil _ _)
          simp only [valueBits] at ht ⊢
          omega

theorem canonical_value_injective (as bs : Binary)
    (ha : Canonical as) (hb : Canonical bs) (hv : valueBits as = valueBits bs) : as = bs := by
  induction as generalizing bs with
  | nil =>
      by_cases he : bs = []
      · exact he.symm
      · have hp := canonical_value_positive bs hb he
        simp only [valueBits] at hv
        omega
  | cons a as ih =>
      cases bs with
      | nil =>
          have hp := canonical_value_positive (a :: as) ha (List.cons_ne_nil _ _)
          simp only [valueBits] at hv hp
          omega
      | cons b bs =>
          have hab : a = b := by
            cases a <;> cases b <;> simp_all [valueBits, bitValue] <;> omega
          subst b
          have htail : valueBits as = valueBits bs := by
            simp only [valueBits] at hv
            omega
          exact congrArg (a :: ·) (ih bs (canonical_tail ha) (canonical_tail hb) htail)

theorem canonical_encode_decode (bits : Binary) (h : Canonical bits) :
    encodeNat (decodeNat bits) = bits := by
  apply canonical_value_injective _ _ (canonical_encodeNat _) h
  rw [valueBits_encodeNat, decodeNat_eq_valueBits bits h]

/-- The machine returns the exact canonical natural-code output, even when
the two accepted input payloads used noncanonical implicit leading bits. -/
theorem sumBlocks_accepted_exact (bits a tail b suffix : Binary)
    (ha : readBlock bits = some (a, tail))
    (hb : readBlock tail = some (b, suffix)) :
    sumBlocks bits = natCodec.put (decodeNat a + decodeNat b) := by
  have hc : Canonical (sumPayload bits) := by
    unfold sumPayload
    rw [prepare_accepted bits a tail b suffix ha hb]
    exact canonical_addBits _ _ (normalizePayload_canonical a) (normalizePayload_canonical b)
  have he := canonical_encode_decode (sumPayload bits) hc
  rw [sumPayload_accepted bits a tail b suffix ha hb] at he
  exact congrArg block he.symm

theorem sumBlocks_natCodec_exact (bits tail suffix : Binary) (a b : ℕ)
    (ha : natCodec.get bits = some (a, tail))
    (hb : natCodec.get tail = some (b, suffix)) :
    sumBlocks bits = natCodec.put (a + b) := by
  cases hp : readBlock bits with
  | none => simp [natCodec, hp] at ha
  | some p =>
      rcases p with ⟨x, rest⟩
      simp only [natCodec, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      cases hq : readBlock rest with
      | none => simp [natCodec, hq] at hb
      | some q =>
          rcases q with ⟨y, final⟩
          simp only [natCodec, hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact sumBlocks_accepted_exact bits x rest y final hp hq

theorem sumBlocks_on_encoded_pair (a b : ℕ) :
    sumBlocks (natCodec.put a ++ natCodec.put b) = natCodec.put (a + b) := by
  apply sumBlocks_natCodec_exact _ (natCodec.put b) [] a b
  · exact natCodec.get_put a _
  · simpa using natCodec.get_put b []

end AdditiveDichotomyRebuild.BinaryNaturalAddition
