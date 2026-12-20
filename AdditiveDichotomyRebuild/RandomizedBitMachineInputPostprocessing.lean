import AdditiveDichotomyRebuild.RandomizedBitMachineComposition
import AdditiveDichotomyRebuild.BitMachineFanout
import AdditiveDichotomyRebuild.BinaryBlockDecoderMachine

/-! Actual randomized bit machines retain their original request by running
its real decoder beside the source machine on the same canonical framed
input. This supports deterministic postprocessing which also reads the input. -/
namespace AdditiveDichotomyRebuild.ComputationalBitModel
open BinaryBlockDecoderMachine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RandomizedBitAlgorithm

/-- Decoder time, original runtime, and every input-copy/output-framing pass.
The source output length comes from its actual machine push budget. -/
def retainInputTime (A : RandomizedBitAlgorithm) : Polynomial ℕ :=
  bitPolyTime_firstPayload.choose_spec.choose.comp A.framedInputSize + A.time +
    2 * A.framedInputSize + 2 * Polynomial.X + 2 * A.outputSizeBound + 6

/-- Run the total first-payload decoder alongside the original machine only
on its certified canonical request/seed inputs. No global halting premise
for the original randomized machine is used. -/
def retainInput (A : RandomizedBitAlgorithm) : RandomizedBitAlgorithm where
  machine := BitMachineFanoutMachine.machine bitPolyTime_firstPayload.choose A.machine
  time := A.retainInputTime
  coins := A.coins
  output x seed := (binaryCodec.pair binaryCodec).put (x, A.output x seed)
  runs x seed := by
    obtain ⟨first⟩ := bitPolyTime_firstPayload.choose_spec.choose_spec
      ((binaryCodec.pair binaryCodec).put (x, seedBits seed))
    have hfirst : firstPayload ((binaryCodec.pair binaryCodec).put (x, seedBits seed)) = x := by
      simp only [Codec.pair, binaryCodec, firstPayload_block_append]
    rw [hfirst] at first
    obtain ⟨second⟩ := A.runs x seed
    let run := BitMachineFanout.outputsWithin bitPolyTime_firstPayload.choose A.machine first second
    have hlen := A.output_length_le x seed
    refine ⟨{ run with steps_le_m := ?_ }⟩
    have hsteps := run.steps_le_m
    simp only [retainInputTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_comp,
      framedInputSize_eval A x seed]
    omega

@[simp] theorem retainInput_coins (A : RandomizedBitAlgorithm) : A.retainInput.coins = A.coins := rfl

@[simp] theorem retainInput_output (A : RandomizedBitAlgorithm) (x : Binary)
    (seed : Seed (A.coins.eval x.length)) :
    A.retainInput.output x seed = (binaryCodec.pair binaryCodec).put (x, A.output x seed) := rfl

@[simp] theorem retainInput_machine (A : RandomizedBitAlgorithm) :
    A.retainInput.machine = BitMachineFanoutMachine.machine bitPolyTime_firstPayload.choose A.machine := rfl

@[simp] theorem retainInput_time (A : RandomizedBitAlgorithm) :
    A.retainInput.time = A.retainInputTime := rfl

/-- Exact canonical output from the concrete fanout machine on every original
request and unchanged fair seed, with the internally derived polynomial bound. -/
theorem retainInput_runs (A : RandomizedBitAlgorithm) (x : Binary)
    (seed : Seed (A.coins.eval x.length)) :
    Nonempty ((BitMachineFanoutMachine.machine bitPolyTime_firstPayload.choose A.machine).OutputsWithin
      ((binaryCodec.pair binaryCodec).put (x, seedBits seed))
      ((binaryCodec.pair binaryCodec).put (x, A.output x seed))
      (A.retainInputTime.eval x.length)) :=
  A.retainInput.runs x seed

/-- Actual deterministic postprocessing may now read both the request and
its randomized output as a real encoded pair. -/
def postprocessWithInput (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) : RandomizedBitAlgorithm := A.retainInput.postprocess hf

@[simp] theorem postprocessWithInput_coins (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) : (A.postprocessWithInput hf).coins = A.coins := rfl

@[simp] theorem postprocessWithInput_output (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (x : Binary) (seed : Seed (A.coins.eval x.length)) :
    (A.postprocessWithInput hf).output x seed =
      f ((binaryCodec.pair binaryCodec).put (x, A.output x seed)) := rfl

/-- The composed concrete machine has a certified run without any additional
machine or timing hypotheses. -/
theorem postprocessWithInput_runs (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (x : Binary) (seed : Seed (A.coins.eval x.length)) :
    Nonempty ((A.postprocessWithInput hf).machine.OutputsWithin
      ((binaryCodec.pair binaryCodec).put (x, seedBits seed))
      (f ((binaryCodec.pair binaryCodec).put (x, A.output x seed)))
      ((A.postprocessWithInput hf).time.eval x.length)) :=
  (A.postprocessWithInput hf).runs x seed

/-- Retention preserves the exact finite seed space and its full output law. -/
theorem retainInput_fairProbability (A : RandomizedBitAlgorithm) (x : Binary)
    (event : Binary → Prop) :
    fairProbability (A.retainInput.coins.eval x.length)
        (fun seed => event (A.retainInput.output x seed)) =
      fairProbability (A.coins.eval x.length)
        (fun seed => event ((binaryCodec.pair binaryCodec).put (x, A.output x seed))) := rfl

/-- Exact event pullback through the actual input-dependent postprocessor. -/
theorem postprocessWithInput_fairProbability (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (x : Binary) (event : Binary → Prop) :
    fairProbability ((A.postprocessWithInput hf).coins.eval x.length)
        (fun seed => event ((A.postprocessWithInput hf).output x seed)) =
      fairProbability (A.coins.eval x.length)
        (fun seed => event (f ((binaryCodec.pair binaryCodec).put (x, A.output x seed)))) := rfl

/-- A semantic success implication transfers source success without any
probability loss, even when the postprocessor depends on the request. -/
theorem postprocessWithInput_success_probability (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (x : Binary) (sourceEvent targetEvent : Binary → Prop)
    (hgood : ∀ y, sourceEvent y → targetEvent (f ((binaryCodec.pair binaryCodec).put (x, y)))) :
    fairProbability (A.coins.eval x.length) (fun seed => sourceEvent (A.output x seed)) ≤
      fairProbability ((A.postprocessWithInput hf).coins.eval x.length)
        (fun seed => targetEvent ((A.postprocessWithInput hf).output x seed)) :=
  fairProbability_mono _ (fun seed => hgood (A.output x seed))

theorem postprocessWithInput_success_lowerBound (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (x : Binary) (sourceEvent targetEvent : Binary → Prop)
    (hgood : ∀ y, sourceEvent y → targetEvent (f ((binaryCodec.pair binaryCodec).put (x, y))))
    (q : ℝ) (hq : q ≤ fairProbability (A.coins.eval x.length)
      (fun seed => sourceEvent (A.output x seed))) :
    q ≤ fairProbability ((A.postprocessWithInput hf).coins.eval x.length)
      (fun seed => targetEvent ((A.postprocessWithInput hf).output x seed)) :=
  hq.trans (A.postprocessWithInput_success_probability hf x sourceEvent targetEvent hgood)

end RandomizedBitAlgorithm
end
end AdditiveDichotomyRebuild.ComputationalBitModel
