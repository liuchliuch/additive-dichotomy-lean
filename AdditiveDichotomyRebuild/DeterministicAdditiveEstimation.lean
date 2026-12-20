import AdditiveDichotomyRebuild.DyadicSquareEstimation
import AdditiveDichotomyRebuild.BinaryBlockDecoderMachine

/-! A genuine polynomial-time deterministic bit program is a zero-coin
randomized machine. Exact pointwise dyadic error bounds therefore give the
actual additive-estimation complexity predicate with success probability one. -/
namespace AdditiveDichotomyRebuild.ComputationalBitModel
open BinaryBlockDecoderMachine
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace RandomizedBitAlgorithm

/-- The source program runs after an actual first-payload decoder. Its time
polynomial is evaluated at the exact canonical zero-seed framing length. -/
def ofDeterministic {f : Binary → Binary} (hf : BitPolyTime f) : RandomizedBitAlgorithm where
  machine := (hf.comp bitPolyTime_firstPayload).choose
  time := (hf.comp bitPolyTime_firstPayload).choose_spec.choose.comp (2 * Polynomial.X + 2)
  coins := 0
  output x _ := f x
  runs x seed := by
    obtain ⟨run⟩ := (hf.comp bitPolyTime_firstPayload).choose_spec.choose_spec
      ((binaryCodec.pair binaryCodec).put (x, seedBits seed))
    have hdecode : firstPayload ((binaryCodec.pair binaryCodec).put (x, seedBits seed)) = x := by
      simp only [Codec.pair, binaryCodec, firstPayload_block_append]
    change (hf.comp bitPolyTime_firstPayload).choose.OutputsWithin
      ((binaryCodec.pair binaryCodec).put (x, seedBits seed))
      (f (firstPayload ((binaryCodec.pair binaryCodec).put (x, seedBits seed))))
      ((hf.comp bitPolyTime_firstPayload).choose_spec.choose.eval
        ((binaryCodec.pair binaryCodec).put (x, seedBits seed)).length) at run
    rw [hdecode] at run
    have hsize : ((binaryCodec.pair binaryCodec).put (x, seedBits seed)).length =
        (2 * Polynomial.X + 2 : Polynomial ℕ).eval x.length := by
      simp [Codec.pair, binaryCodec, seedBits, length_block]
    refine ⟨{ run with steps_le_m := ?_ }⟩
    simpa only [Polynomial.eval_comp, hsize] using run.steps_le_m

@[simp] theorem ofDeterministic_coins {f : Binary → Binary} (hf : BitPolyTime f) :
    (ofDeterministic hf).coins = 0 := rfl

@[simp] theorem ofDeterministic_output {f : Binary → Binary} (hf : BitPolyTime f)
    (x : Binary) (seed : Seed ((ofDeterministic hf).coins.eval x.length)) :
    (ofDeterministic hf).output x seed = f x := rfl

@[simp] theorem ofDeterministic_machine {f : Binary → Binary} (hf : BitPolyTime f) :
    (ofDeterministic hf).machine = (hf.comp bitPolyTime_firstPayload).choose := rfl

@[simp] theorem ofDeterministic_time {f : Binary → Binary} (hf : BitPolyTime f) :
    (ofDeterministic hf).time =
      (hf.comp bitPolyTime_firstPayload).choose_spec.choose.comp (2 * Polynomial.X + 2) := rfl

/-- Every canonical request has an actual terminating execution, with the
empty fair-seed string and the unchanged deterministic output. -/
theorem ofDeterministic_runs {f : Binary → Binary} (hf : BitPolyTime f)
    (x : Binary) (seed : Seed ((ofDeterministic hf).coins.eval x.length)) :
    Nonempty ((hf.comp bitPolyTime_firstPayload).choose.OutputsWithin
      ((binaryCodec.pair binaryCodec).put (x, seedBits seed)) (f x)
      ((hf.comp bitPolyTime_firstPayload).choose_spec.choose.comp
        (2 * Polynomial.X + 2) |>.eval x.length)) :=
  (ofDeterministic hf).runs x seed

/-- The sole zero-coin seed succeeds whenever the actual deterministic output
satisfies the event. Fair probability is computed by finite seed counting. -/
theorem ofDeterministic_success_probability {f : Binary → Binary} (hf : BitPolyTime f)
    (x : Binary) (event : Binary → Prop) (hevent : event (f x)) :
    fairProbability ((ofDeterministic hf).coins.eval x.length)
      (fun seed => event ((ofDeterministic hf).output x seed)) = 1 := by
  simp only [ofDeterministic_output]
  rw [fairProbability_congr _ (fun _ => iff_true_intro hevent), fairProbability_true]

end RandomizedBitAlgorithm
end
end AdditiveDichotomyRebuild.ComputationalBitModel

namespace AdditiveDichotomyRebuild.DeterministicAdditiveEstimation
open ComputationalBitModel DyadicSquareEstimation
noncomputable section

/-- Pointwise certified dyadic approximation by an actual polynomial-time
program gives AdditiveFBPP. The witness uses no random coins and succeeds
with probability one at every requested accuracy and confidence. -/
theorem deterministic_error_gives_additiveFBPP {S : Signature} {f : Instance S → ℝ}
    {program : Binary → Binary} (hf : BitPolyTime program)
    (herr : ∀ (i : Instance S) (a s : ℕ), Approximates (f i) (1 / ((a : ℝ) + 1))
      (program (estimationRequest (encodeInstance i) a s))) : AdditiveFBPP f := by
  refine ⟨RandomizedBitAlgorithm.ofDeterministic hf, ?_⟩
  intro i a s
  change 1 - (1 : ℝ) / 2 ^ (s + 1) ≤
    fairProbability ((RandomizedBitAlgorithm.ofDeterministic hf).coins.eval
      (estimationRequest (encodeInstance i) a s).length)
      (fun seed => Approximates (f i) (1 / ((a : ℝ) + 1))
        ((RandomizedBitAlgorithm.ofDeterministic hf).output
          (estimationRequest (encodeInstance i) a s) seed))
  rw [RandomizedBitAlgorithm.ofDeterministic_success_probability hf _ _ (herr i a s)]
  have hnonneg : 0 ≤ (1 : ℝ) / 2 ^ (s + 1) := by positivity
  linarith

end
end AdditiveDichotomyRebuild.DeterministicAdditiveEstimation
