import AdditiveDichotomyRebuild.BinaryConditionalMachineCore

/-! Actual conditional closure in the original finite bit-machine model.
Both branch programs run on retained copies of the original input, after
which literal finite guards retain the selected output and erase the other.
Composition, copying, erasure, and concatenation all use proved machines.
This eager implementation keeps the sum of two polynomial branch costs. -/
namespace AdditiveDichotomyRebuild.ComputationalBitModel

open BinaryConditionalMachine

/-- A Boolean predicate is represented by its one-bit output on every raw
input. No input validity or well-formedness assumption occurs here. -/
theorem BitPolyTime.cond {p : Binary → Bool} {f g : Binary → Binary}
    (hp : BitPolyTime (fun bits => [p bits])) (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun bits => if p bits then f bits else g bits) := by
  have ht := (Guard.bitPolyTime_output true).comp (hp.append hf)
  have he := (Guard.bitPolyTime_output false).comp (hp.append hg)
  have h := ht.append he
  have hformula (bits : Binary) :
      Guard.output true ([p bits] ++ f bits) ++ Guard.output false ([p bits] ++ g bits) =
        (if p bits then f bits else g bits) := by
    cases p bits <;> simp
  simpa only [Function.comp_def, hformula] using h

theorem BitPolyTime.ite {p : Binary → Prop} [DecidablePred p] {f g : Binary → Binary}
    (hp : BitPolyTime (fun bits => [decide (p bits)])) (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun bits => if p bits then f bits else g bits) := by
  simpa only [decide_eq_true_eq] using hp.cond hf hg

end AdditiveDichotomyRebuild.ComputationalBitModel

namespace AdditiveDichotomyRebuild.BinaryConditionalMachine

open ComputationalBitModel
open BinaryNaturalDivision (bitPolyTime_const bitPolyTime_tail)

theorem bitPolyTime_eq_nil : BitPolyTime (fun bits : Binary => [decide (bits = [])]) := by
  have he : (fun bits : Binary => [bits.isEmpty]) = (fun bits : Binary => [decide (bits = [])]) := by
    funext bits
    cases bits <;> rfl
  rw [← he]
  exact bitPolyTime_isEmpty

/-- A fixed binary word is compiled to finitely many actual head tests,
tail pops, and conditional gates. The final emptiness test rejects every
proper extension; this is exact equality, not prefix recognition. -/
theorem bitPolyTime_eq_fixed (word : Binary) :
    BitPolyTime (fun bits : Binary => [decide (bits = word)]) := by
  induction word with
  | nil => exact bitPolyTime_eq_nil
  | cons b word ih =>
      have h := (bitPolyTime_headEq b).cond (ih.comp bitPolyTime_tail) (bitPolyTime_const [false])
      have hformula (bits : Binary) :
          (if decide (bits.head? = some b) then [decide (bits.tail = word)] else [false]) =
            [decide (bits = b :: word)] := by
        cases bits with
        | nil => simp
        | cons c bits => by_cases hc : c = b <;> simp [hc]
      simpa only [Function.comp_def, hformula] using h

end AdditiveDichotomyRebuild.BinaryConditionalMachine
