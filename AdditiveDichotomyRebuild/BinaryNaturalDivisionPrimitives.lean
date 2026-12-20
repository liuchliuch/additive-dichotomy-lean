import AdditiveDichotomyRebuild.BinaryNaturalPower

/-! Small actual finite-machine primitives used in the division compiler. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalDivision

open ComputationalBitModel Computability BinaryAdditionMachine
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open Turing TM2 TM2.Stmt
set_option backward.isDefEq.respectTransparency false

/-- A single actual pop computes the tail, including the empty input. -/
def tailTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := pop () (fun _ _ => ()) halt

def tailMachine : BitMachine where
  machine :=
    { tm := tailTM
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

theorem tail_run (bits : Binary) :
    tailTM.step (initList tailTM bits) = some (haltList tailTM bits.tail) := by
  simp [FinTM2.step, TM2.step, tailTM, initList, haltList, TM2.stepAux]

theorem bitPolyTime_tail : BitPolyTime (fun bits : Binary => bits.tail) := by
  refine ⟨tailMachine, 1, ?_⟩
  intro bits
  refine ⟨{ steps := 1, evals_in_steps := ?_, steps_le_m := by simp }⟩
  change (some (initList tailTM (bits.map id))).bind tailTM.step =
    some (haltList tailTM (bits.tail.map id))
  simpa using tail_run bits

/-- A machine can output any fixed binary word in polynomial time by
discarding the encoded input and appending the word to the empty stream. -/
theorem bitPolyTime_const (word : Binary) : BitPolyTime (fun _ : Binary => word) := by
  have hzero := bitPolyTime_afterFirstBlock.comp BinaryCodecMachine.bitPolyTime_block
  have h := (BinarySuffixMachine.bitPolyTime_append_fixed word).comp hzero
  have hz (bits : Binary) : afterFirstBlock (block bits) = [] := by
    simpa using afterFirstBlock_block_append bits []
  simpa only [Function.comp_def, hz, List.nil_append] using h

theorem canonical_tail_list (bits : Binary) (hc : Canonical bits) : Canonical bits.tail := by
  cases bits with
  | nil => trivial
  | cons b bits => exact canonical_tail hc

theorem valueBits_tail (bits : Binary) : valueBits bits.tail = valueBits bits / 2 := by
  cases bits with
  | nil => rfl
  | cons b bits =>
      cases b
      · simp [valueBits, bitValue]
      · simp [valueBits, bitValue]
        omega

theorem tail_encodeNat (n : ℕ) : (encodeNat n).tail = encodeNat (n / 2) := by
  have hc := canonical_tail_list (encodeNat n) (canonical_encodeNat n)
  have hv : decodeNat (encodeNat n).tail = n / 2 := by
    rw [decodeNat_eq_valueBits _ hc, valueBits_tail, valueBits_encodeNat]
  have he := BinaryNaturalAddition.canonical_encode_decode _ hc
  rw [hv] at he
  exact he.symm

end AdditiveDichotomyRebuild.BinaryNaturalDivision
