import AdditiveDichotomyRebuild.BitMachineCompositionTransfer
import AdditiveDichotomyRebuild.BitMachineOutputLength

/-!
# Polynomial-time closure under actual finite-machine composition

The composite runs the first embedded machine, transfers its complete
output through the Boolean scratch stack, and runs the second embedded
machine. Output length is bounded from the first machine's finite syntax
and actual runtime. No composition, output-length, or computational oracle
is part of the hypotheses.
-/
namespace AdditiveDichotomyRebuild.BitMachineComposition

open ComputationalBitModel Turing TM2
open BitMachineCompositionCore BitMachineCompositionTransfer
set_option backward.isDefEq.respectTransparency false

/-- The physical initial configuration contains only the first input. -/
theorem init_embedding (M N : BitMachine) (input : Binary) :
    initList (combinedTM M N) (input.map M.machine.inputAlphabet.invFun) =
      embedFirst M.machine.tm N.machine.tm
        (initList M.machine.tm (input.map M.machine.inputAlphabet.invFun))
        (N.machine.tm.initialState, none) [] (fun _ => []) := by
  unfold initList embedFirst
  congr 1
  funext k
  rcases k with k | (_ | k) <;> simp [combinedTM, tape]

/-- The final configuration has the second output and all other stacks empty. -/
theorem halt_embedding (M N : BitMachine) (output : Binary) :
    embedSecond M.machine.tm N.machine.tm M.machine.tm.initialState (fun _ => []) [] none
      (haltList N.machine.tm (output.map N.machine.outputAlphabet.invFun)) =
        haltList (combinedTM M N) (output.map N.machine.outputAlphabet.invFun) := by
  unfold haltList embedSecond
  congr 1
  funext k
  rcases k with k | (_ | k) <;> simp [combinedTM, tape]

/-- Exact first-machine simulation, including replacement of its halt by
the start of the transfer phase. -/
theorem first_run (M N : BitMachine) {input middle : Binary} {time : ℕ}
    (run : M.OutputsWithin input middle time) :
    (fun c => c.bind (combinedTM M N).step)^[run.steps]
        (some (initList (combinedTM M N) (input.map M.machine.inputAlphabet.invFun))) =
      some (embedFirst M.machine.tm N.machine.tm
        (haltList M.machine.tm (middle.map M.machine.outputAlphabet.invFun))
        (N.machine.tm.initialState, none) [] (fun _ => [])) := by
  rw [init_embedding]
  apply iterate_simulation M.machine.tm.step (combinedTM M N).step
    (fun c => embedFirst M.machine.tm N.machine.tm c
      (N.machine.tm.initialState, none) [] (fun _ => []))
  · intro c d h
    exact step_embedFirst M.machine.tm N.machine.tm (copyProgram M N) c d h
      (N.machine.tm.initialState, none) [] (fun _ => [])
  · exact run.evals_in_steps

/-- Exact second-machine simulation from the transferred clean input. -/
theorem second_run (M N : BitMachine) {middle output : Binary} {time : ℕ}
    (run : N.OutputsWithin middle output time) :
    (fun c => c.bind (combinedTM M N).step)^[run.steps]
        (some (embedSecond M.machine.tm N.machine.tm M.machine.tm.initialState
          (fun _ => []) [] none
          (initList N.machine.tm (middle.map N.machine.inputAlphabet.invFun)))) =
      some (haltList (combinedTM M N) (output.map N.machine.outputAlphabet.invFun)) := by
  rw [← halt_embedding M N output]
  apply iterate_simulation N.machine.tm.step (combinedTM M N).step
    (embedSecond M.machine.tm N.machine.tm M.machine.tm.initialState (fun _ => []) [] none)
  · intro c d h
    exact step_embedSecond M.machine.tm N.machine.tm (copyProgram M N) c d h
      M.machine.tm.initialState (fun _ => []) [] none
  · exact run.evals_in_steps

/-- Concatenation of the three concrete execution traces, with the actual
intermediate bit length charged twice for the two transfer passes. -/
def outputsWithin (M N : BitMachine) {input middle output : Binary} {s t : ℕ}
    (first : M.OutputsWithin input middle s) (second : N.OutputsWithin middle output t) :
    (combinedMachine M N).OutputsWithin input output (s + (2 * middle.length + 2) + t) where
  steps := second.steps + ((2 * middle.length + 2) + first.steps)
  evals_in_steps := by
    change (fun c => c.bind (combinedTM M N).step)^[second.steps +
      ((2 * middle.length + 2) + first.steps)]
        (some (initList (combinedTM M N) (input.map M.machine.inputAlphabet.invFun))) =
      some (haltList (combinedTM M N) (output.map N.machine.outputAlphabet.invFun))
    rw [Function.iterate_add_apply, Function.iterate_add_apply,
      first_run M N first, transfer_between_embeddings M N middle]
    exact second_run M N second
  steps_le_m := by
    have hfirst := first.steps_le_m
    have hsecond := second.steps_le_m
    omega

/-- Evaluation of a natural-coefficient polynomial is monotone on naturals. -/
theorem natPolynomial_eval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      gcongr

end AdditiveDichotomyRebuild.BitMachineComposition

namespace AdditiveDichotomyRebuild.ComputationalBitModel

open BitMachineComposition BitMachineCompositionTransfer

/-- A real finite machine for function composition. The polynomial bound
uses the output-size theorem proved from finite machine syntax. -/
theorem BitPolyTime.comp {f g : Binary → Binary} (hg : BitPolyTime g) (hf : BitPolyTime f) :
    BitPolyTime (g ∘ f) := by
  obtain ⟨M, p, hM⟩ := hf
  obtain ⟨N, q, hN⟩ := hg
  let size : Polynomial ℕ := Polynomial.X + Polynomial.C M.pushBudget * p
  refine ⟨combinedMachine M N, p + 2 * size + 2 + q.comp size, ?_⟩
  intro input
  obtain ⟨first⟩ := hM input
  obtain ⟨second⟩ := hN (f input)
  have hlen : (f input).length ≤ size.eval input.length := by
    simpa [size] using M.output_length_le first
  have hq : q.eval (f input).length ≤ q.eval (size.eval input.length) :=
    natPolynomial_eval_mono q hlen
  let run := outputsWithin M N first second
  refine ⟨{ run with steps_le_m := ?_ }⟩
  have hsteps := run.steps_le_m
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_comp]
  change run.steps ≤ p.eval input.length + 2 * size.eval input.length + 2 +
    q.eval (size.eval input.length)
  omega

/-- Classical polynomial-time many-one reductions are transitive in the
actual bit-machine model, with no closure axiom. -/
theorem manyOneReduction_trans {P Q R : PromiseProblem}
    (hPQ : ManyOneReduction P Q) (hQR : ManyOneReduction Q R) : ManyOneReduction P R := by
  obtain ⟨f, hf, hfy, hfn⟩ := hPQ
  obtain ⟨g, hg, hgy, hgn⟩ := hQR
  exact ⟨g ∘ f, hg.comp hf, fun x hx => hgy (f x) (hfy x hx),
    fun x hx => hgn (f x) (hfn x hx)⟩

end AdditiveDichotomyRebuild.ComputationalBitModel
