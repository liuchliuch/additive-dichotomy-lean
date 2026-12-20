import AdditiveDichotomyRebuild.BitMachineComposition

/-! Actual randomized bit-machine closure under deterministic polynomial-time
postprocessing. Coin strings are unchanged; output size and composition time
are derived from the real source execution and finite machine syntax. -/
namespace AdditiveDichotomyRebuild.ComputationalBitModel
open BitMachineComposition BitMachineCompositionTransfer
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace RandomizedBitAlgorithm

/-- Exact length polynomial for the framed request and the existing fair seed. -/
def framedInputSize (A : RandomizedBitAlgorithm) : Polynomial ℕ :=
  2 * Polynomial.X + 2 * A.coins + 2

@[simp] theorem framedInputSize_eval (A : RandomizedBitAlgorithm) (x : Binary)
    (seed : Seed (A.coins.eval x.length)) :
    (framedInputSize A).eval x.length =
      ((binaryCodec.pair binaryCodec).put (x, seedBits seed)).length := by
  simp [framedInputSize, Codec.pair, binaryCodec, seedBits, length_block]
  omega

/-- Output size follows from the finite source machine's push budget. -/
def outputSizeBound (A : RandomizedBitAlgorithm) : Polynomial ℕ :=
  framedInputSize A + Polynomial.C A.machine.pushBudget * A.time

theorem output_length_le (A : RandomizedBitAlgorithm) (x : Binary)
    (seed : Seed (A.coins.eval x.length)) :
    (A.output x seed).length ≤ (outputSizeBound A).eval x.length := by
  have h := A.machine.output_length_le_of_nonempty (A.runs x seed)
  simpa only [outputSizeBound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, framedInputSize_eval A x seed] using h

/-- Actual time polynomial, including both transfer passes and the second
machine's polynomial evaluated at the proved output-size bound. -/
def postprocessTime (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) : Polynomial ℕ :=
  A.time + 2 * outputSizeBound A + 2 + hf.choose_spec.choose.comp (outputSizeBound A)

/-- Concrete deterministic machine composition on every original seed. The
only extra hypothesis is membership of the postprocessor in actual BitPolyTime. -/
def postprocess (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) : RandomizedBitAlgorithm where
  machine := combinedMachine A.machine hf.choose
  time := postprocessTime A hf
  coins := A.coins
  output x seed := f (A.output x seed)
  runs x seed := by
    obtain ⟨first⟩ := A.runs x seed
    obtain ⟨second⟩ := hf.choose_spec.choose_spec (A.output x seed)
    let run := BitMachineComposition.outputsWithin A.machine hf.choose first second
    have hlen := A.output_length_le x seed
    have hq : hf.choose_spec.choose.eval (A.output x seed).length ≤
        hf.choose_spec.choose.eval ((outputSizeBound A).eval x.length) :=
      natPolynomial_eval_mono hf.choose_spec.choose hlen
    refine ⟨{ run with steps_le_m := ?_ }⟩
    have hsteps := run.steps_le_m
    simp only [postprocessTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_comp]
    change run.steps ≤ A.time.eval x.length + 2 * (outputSizeBound A).eval x.length + 2 +
      hf.choose_spec.choose.eval ((outputSizeBound A).eval x.length)
    omega

@[simp] theorem postprocess_coins (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) : (A.postprocess hf).coins = A.coins := rfl

@[simp] theorem postprocess_output (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (x : Binary) (seed : Seed (A.coins.eval x.length)) :
    (A.postprocess hf).output x seed = f (A.output x seed) := rfl

@[simp] theorem postprocess_machine (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) : (A.postprocess hf).machine = combinedMachine A.machine hf.choose := rfl

@[simp] theorem postprocess_time (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) : (A.postprocess hf).time = postprocessTime A hf := rfl

/-- An actual halting run on the identical framed request and identical seed,
with the deterministic postprocessed output and the derived time polynomial. -/
theorem postprocess_runs (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (x : Binary) (seed : Seed (A.coins.eval x.length)) :
    Nonempty ((combinedMachine A.machine hf.choose).OutputsWithin
      ((binaryCodec.pair binaryCodec).put (x, seedBits seed))
      (f (A.output x seed)) ((postprocessTime A hf).eval x.length)) :=
  (A.postprocess hf).runs x seed

/-- Exact trace concatenation, with no seed consumption during postprocessing.
The finite two-pass transfer is charged at its exact length. -/
theorem postprocess_exact_trace (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (x : Binary) (seed : Seed (A.coins.eval x.length)) :
    ∃ first : A.machine.OutputsWithin
        ((binaryCodec.pair binaryCodec).put (x, seedBits seed))
        (A.output x seed) (A.time.eval x.length),
      ∃ second : hf.choose.OutputsWithin (A.output x seed) (f (A.output x seed))
          (hf.choose_spec.choose.eval (A.output x seed).length),
        (BitMachineComposition.outputsWithin A.machine hf.choose first second).steps =
          second.steps + ((2 * (A.output x seed).length + 2) + first.steps) := by
  obtain ⟨first⟩ := A.runs x seed
  obtain ⟨second⟩ := hf.choose_spec.choose_spec (A.output x seed)
  exact ⟨first, second, rfl⟩

end RandomizedBitAlgorithm

/-- Event inclusion increases exact finite fair-seed probability. -/
theorem fairProbability_mono (m : ℕ) {P Q : Seed m → Prop}
    (hPQ : ∀ s, P s → Q s) : fairProbability m P ≤ fairProbability m Q := by
  classical
  unfold fairProbability
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Fintype.card_le_of_injective
    (fun s : {s : Seed m // P s} => (⟨s.val, hPQ s.val s.property⟩ : {s : Seed m // Q s}))
    (by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun s : {s : Seed m // Q s} => s.val) h)

theorem fairProbability_congr (m : ℕ) {P Q : Seed m → Prop}
    (hPQ : ∀ s, P s ↔ Q s) : fairProbability m P = fairProbability m Q :=
  le_antisymm (fairProbability_mono m (fun s => (hPQ s).mp))
    (fairProbability_mono m (fun s => (hPQ s).mpr))

/-- Pullback by a bijection of the finite seed space preserves fair counting. -/
theorem fairProbability_reindex (m : ℕ) (e : Seed m ≃ Seed m) (P : Seed m → Prop) :
    fairProbability m (fun s => P (e s)) = fairProbability m P := by
  classical
  unfold fairProbability
  congr 1
  exact_mod_cast Fintype.card_congr
    (e.subtypeEquiv (fun s => Iff.rfl) : {s : Seed m // P (e s)} ≃ {s : Seed m // P s})

/-- A finite output event is counted by its actual preimage among fair seeds. -/
theorem fairProbability_pullback_finset {α : Type*} [DecidableEq α] (m : ℕ)
    (output : Seed m → α) (event : Finset α) :
    fairProbability m (fun seed => output seed ∈ event) =
      ((Finset.univ.filter (fun seed => output seed ∈ event)).card : ℝ) / 2 ^ m := by
  classical
  simp only [fairProbability, Fintype.card_subtype]

namespace RandomizedBitAlgorithm

/-- The exact output law is the pullback of the requested event through the
deterministic postprocessor, with the same finite seed space. -/
theorem postprocess_fairProbability (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (x : Binary) (event : Binary → Prop) :
    fairProbability ((A.postprocess hf).coins.eval x.length)
        (fun seed => event ((A.postprocess hf).output x seed)) =
      fairProbability (A.coins.eval x.length) (fun seed => event (f (A.output x seed))) := rfl

/-- A semantic success implication transports a source probability bound to
the actual composed randomized algorithm. -/
theorem postprocess_success_probability (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (x : Binary) (sourceEvent targetEvent : Binary → Prop)
    (hgood : ∀ y, sourceEvent y → targetEvent (f y)) :
    fairProbability (A.coins.eval x.length) (fun seed => sourceEvent (A.output x seed)) ≤
      fairProbability ((A.postprocess hf).coins.eval x.length)
        (fun seed => targetEvent ((A.postprocess hf).output x seed)) :=
  fairProbability_mono _ (fun seed => hgood (A.output x seed))

end RandomizedBitAlgorithm
end
end AdditiveDichotomyRebuild.ComputationalBitModel
