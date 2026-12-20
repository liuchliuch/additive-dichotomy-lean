import AdditiveDichotomyRebuild.BitMachineIterationRun
import AdditiveDichotomyRebuild.BitMachineFanout
import AdditiveDichotomyRebuild.BitMachineComposition
import AdditiveDichotomyRebuild.BinarySecondBlockDecoder

/-!
# Polynomial-time iteration with a physically charged unary clock

The intermediate-size hypothesis is a numeric property of iterates, not
an algorithm or runtime assumption. The actual finite machine first uses
the total block decoders to normalize arbitrary input, copies the two
payloads into canonical frames, then parses a physical clock stack and
runs the source machine once per clock token. All parsing, copying,
clock consumption, and output-to-input transfers are charged.
-/
namespace AdditiveDichotomyRebuild.ComputationalBitModel

open BinaryBlockDecoderMachine BinarySecondBlockDecoder

/-- Uniform polynomial control on all intermediate words, charged to both
the initial data and the requested unary iteration count. This property
does not follow from polynomial time of one application alone. -/
def PolynomialIntermediateSize (f : Binary → Binary) (q : Polynomial ℕ) : Prop :=
  ∀ (input : Binary) (count stage : ℕ), stage ≤ count →
    (f^[stage] input).length ≤ q.eval (input.length + count)

/-- Total prefix-decoding semantics. A malformed first block yields empty
data; a malformed second block yields a zero clock. Clock payload bits
are tokens, so canonical unary counts use `List.replicate count true`. -/
def unaryIteration (f : Binary → Binary) (bits : Binary) : Binary :=
  f^[(secondPayload bits).length] (firstPayload bits)

@[simp] theorem unaryIteration_encode (f : Binary → Binary) (input : Binary) (count : ℕ) :
    unaryIteration f (block input ++ block (List.replicate count true)) = f^[count] input := by
  have hdecode : firstPayload (block (List.replicate count true)) = List.replicate count true := by
    simpa using firstPayload_block_append (List.replicate count true) []
  simp [unaryIteration, secondPayload, afterFirstBlock, hdecode]

end AdditiveDichotomyRebuild.ComputationalBitModel

namespace AdditiveDichotomyRebuild.BitMachineIteration

open ComputationalBitModel BitMachineIterationCore BitMachineIterationRun
open BitMachineComposition
set_option backward.isDefEq.respectTransparency false

/-- An explicit natural-coefficient polynomial for the canonical loop. -/
noncomputable def loopBound (p q : Polynomial ℕ) : Polynomial ℕ :=
  3 * Polynomial.X + 4 + Polynomial.X * (p.comp q + 2 * q + 3)

theorem canonical_polynomial_run (M : BitMachine) (f : Binary → Binary)
    (p q : Polynomial ℕ)
    (hM : ∀ input, Nonempty (M.OutputsWithin input (f input) (p.eval input.length)))
    (hsize : PolynomialIntermediateSize f q) (input clock : Binary) :
    Nonempty ((machine M).OutputsWithin (block input ++ block clock)
      (f^[clock.length] input) ((loopBound p q).eval (block input ++ block clock).length)) := by
  let n := (block input ++ block clock).length
  have hcharge : input.length + clock.length ≤ n := by simp [n]; omega
  have hi : input.length ≤ n := by omega
  have hk : clock.length ≤ n := by omega
  have hlen (j : ℕ) (hj : j < clock.length) : (f^[j] input).length ≤ q.eval n :=
    (hsize input clock.length j (by omega)).trans (natPolynomial_eval_mono q hcharge)
  have hrun (j : ℕ) (hj : j < clock.length) :
      Nonempty (M.OutputsWithin (f^[j] input) (f^[j + 1] input) (p.eval (q.eval n))) := by
    obtain ⟨r⟩ := hM (f^[j] input)
    have hr : Nonempty (M.OutputsWithin (f^[j] input) (f (f^[j] input))
        (p.eval (q.eval n))) :=
      ⟨{ r with steps_le_m := r.steps_le_m.trans (natPolynomial_eval_mono p (hlen j hj)) }⟩
    simpa only [Function.iterate_succ_apply'] using hr
  obtain ⟨run⟩ := canonical_outputsWithin M f input clock (q.eval n) (p.eval (q.eval n)) hlen hrun
  refine ⟨{ run with steps_le_m := ?_ }⟩
  have hs := run.steps_le_m
  change run.steps ≤ (loopBound p q).eval n
  simp only [loopBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_comp]
  have hm := Nat.mul_le_mul_right (p.eval (q.eval n) + 2 * q.eval n + 3) hk
  omega

end AdditiveDichotomyRebuild.BitMachineIteration

namespace AdditiveDichotomyRebuild.ComputationalBitModel

open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BitMachineIteration BitMachineComposition BitMachineCompositionTransfer
set_option backward.isDefEq.respectTransparency false

/-- Bounded-size unary iteration is polynomial time in the original actual
bit-machine model. The machine includes total decoding, canonical framing,
a finite clock dispatcher, both transfer passes on every call, and all
source executions. The only extra premise is the stated numeric size
property; no iteration-runtime closure is assumed. -/
theorem BitPolyTime.unaryIteration {f : Binary → Binary} (hf : BitPolyTime f)
    (q : Polynomial ℕ) (hsize : PolynomialIntermediateSize f q) :
    BitPolyTime (unaryIteration f) := by
  obtain ⟨M, p, hM⟩ := hf
  obtain ⟨P, r, hP⟩ := bitPolyTime_firstPayload.pair bitPolyTime_secondPayload
  let size : Polynomial ℕ := Polynomial.X + Polynomial.C P.pushBudget * r
  let bound := loopBound p q
  refine ⟨combinedMachine P (BitMachineIterationCore.machine M),
    r + 2 * size + 2 + bound.comp size, ?_⟩
  intro bits
  obtain ⟨first⟩ := hP bits
  obtain ⟨second⟩ := canonical_polynomial_run M f p q hM hsize
    (firstPayload bits) (secondPayload bits)
  have hlen : (block (firstPayload bits) ++ block (secondPayload bits)).length ≤
      size.eval bits.length := by
    simpa [size, binaryCodec] using P.output_length_le first
  have hbound : bound.eval (block (firstPayload bits) ++ block (secondPayload bits)).length ≤
      bound.eval (size.eval bits.length) := natPolynomial_eval_mono bound hlen
  let run := BitMachineComposition.outputsWithin P (BitMachineIterationCore.machine M) first second
  refine ⟨{ run with steps_le_m := ?_ }⟩
  have hsteps := run.steps_le_m
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_comp]
  change run.steps ≤ r.eval bits.length + 2 * size.eval bits.length + 2 +
    bound.eval (size.eval bits.length)
  change run.steps ≤ r.eval bits.length +
    (2 * (block (firstPayload bits) ++ block (secondPayload bits)).length + 2) +
    bound.eval (block (firstPayload bits) ++ block (secondPayload bits)).length at hsteps
  omega

end AdditiveDichotomyRebuild.ComputationalBitModel
