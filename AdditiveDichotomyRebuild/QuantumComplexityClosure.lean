import AdditiveDichotomyRebuild.BitMachineComposition
import AdditiveDichotomyRebuild.FixedGapMachineReduction

/-!
# Reduction closure in the uniform quantum model

Composing the classical preprocessing machines preserves uniformity. The
polynomial bound on the output length of the reduction gives a polynomial
circuit-size bound for the composite family.

For both modulus and probability promises, a reduction from fixed to variable
gaps transfers hardness to the variable-gap problem and BQP membership to the
fixed-gap problem.
-/
namespace AdditiveDichotomyRebuild.MainDichotomySpecification

open ComputationalBitModel GateSemantics
open VariableGapSpecification FixedGapMachineReduction

/-- Promise-BQP is closed under the actual polynomial-time bit reductions. -/
theorem InBQP.of_manyOneReduction {P Q : PromiseProblem}
    (hQ : InBQP Q) (hPQ : ManyOneReduction P Q) : InBQP P := by
  obtain ⟨f, hf, hyes, hno⟩ := hPQ
  obtain ⟨family, hn, hy⟩ := hQ
  obtain ⟨p, hp⟩ := hf.output_length_bound
  let preprocessed : UniformQuantumFamily :=
    { circuit := fun x => family.circuit (f x)
      uniform := family.uniform.comp hf
      size := family.size.comp p
      size_bound := by
        intro x
        exact (family.size_bound (f x)).trans (by
          simpa only [Polynomial.eval_comp] using
            BitMachineComposition.natPolynomial_eval_mono family.size (hp x)) }
  exact ⟨preprocessed, fun x hx => hn (f x) (hno x hx),
    fun x hx => hy (f x) (hyes x hx)⟩

theorem BQPHard.of_manyOneReduction {P Q : PromiseProblem}
    (hP : BQPHard P) (hPQ : ManyOneReduction P Q) : BQPHard Q := by
  intro R hR
  exact manyOneReduction_trans (hP R hR) hPQ

theorem BQPComplete.of_mutual_reductions {P Q : PromiseProblem}
    (hP : BQPComplete P) (hPQ : ManyOneReduction P Q)
    (hQP : ManyOneReduction Q P) : BQPComplete Q :=
  ⟨hP.1.of_manyOneReduction hQP, hP.2.of_manyOneReduction hPQ⟩

theorem modulus_variable_hard_of_fixed {G : GateLibrary}
    (h : BQPHard (nativeModulusGap G)) : BQPHard (nativeVariableModulusGap G) :=
  h.of_manyOneReduction (modulus_fixed_to_variable G)

theorem probability_variable_hard_of_fixed {G : GateLibrary}
    (h : BQPHard (nativeProbabilityGap G)) : BQPHard (nativeVariableProbabilityGap G) :=
  h.of_manyOneReduction (probability_fixed_to_variable G)

theorem modulus_fixed_inBQP_of_variable {G : GateLibrary}
    (h : InBQP (nativeVariableModulusGap G)) : InBQP (nativeModulusGap G) :=
  h.of_manyOneReduction (modulus_fixed_to_variable G)

theorem probability_fixed_inBQP_of_variable {G : GateLibrary}
    (h : InBQP (nativeVariableProbabilityGap G)) : InBQP (nativeProbabilityGap G) :=
  h.of_manyOneReduction (probability_fixed_to_variable G)

end AdditiveDichotomyRebuild.MainDichotomySpecification
