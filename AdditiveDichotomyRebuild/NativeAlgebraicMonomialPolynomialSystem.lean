import AdditiveDichotomyRebuild.NativeAlgebraicMonomialAxisEquations

/-!
# Polynomial equations for a common monomial frame

A common monomial frame exists exactly when a finite system of quadratic
equations in three variables, including the unit sphere equation, has a
real solution. The coefficients lie in `RealAlgebraic`, the field of real
numbers algebraic over `ℚ`. The solution is quantified over `ℝ`.
-/
namespace AdditiveDichotomyRebuild.NativeAlgebraicMonomialPolynomialSystem
open GateSemantics OneSitePauliAlgebra CollectiveConservation
open NativeAlgebraicMonomialAxisEquations
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev RealAlgebraic := algebraicClosure ℚ ℝ
abbrev EquationIndex (G : GateLibrary) := Option (AxisEquationIndex G)

def quadraticPolynomial (G : GateLibrary) (e : AxisEquationIndex G) :
    MvPolynomial (Fin 3) RealAlgebraic :=
  ∑ a, ∑ b, MvPolynomial.C
    ⟨quadraticCoefficient G e a b, mem_algebraicClosure_iff.mpr (quadraticCoefficient_algebraic G e a b)⟩ *
      MvPolynomial.X a * MvPolynomial.X b

def spherePolynomial : MvPolynomial (Fin 3) RealAlgebraic :=
  (∑ a, MvPolynomial.X a * MvPolynomial.X a) - 1

def equationPolynomial (G : GateLibrary) : EquationIndex G → MvPolynomial (Fin 3) RealAlgebraic
  | none => spherePolynomial
  | some e => quadraticPolynomial G e

theorem quadraticPolynomial_eval (G : GateLibrary) (e : AxisEquationIndex G) (v : Fin 3 → ℝ) :
    MvPolynomial.eval₂ (algebraMap RealAlgebraic ℝ) v (quadraticPolynomial G e) =
      ∑ a, ∑ b, quadraticCoefficient G e a b * v a * v b := by
  simp [quadraticPolynomial]

theorem spherePolynomial_eval (v : Fin 3 → ℝ) :
    MvPolynomial.eval₂ (algebraMap RealAlgebraic ℝ) v spherePolynomial =
      normSq (coordinatesOf v) - 1 := by
  simp [spherePolynomial, normSq, dot, coordinatesOf, Fin.sum_univ_succ, add_assoc]

/-- The entire equation type is finite. All coefficients are actual real
algebraic numbers, not an additional predicate supplied by the caller. -/
theorem satisfiesMonomialCondition_iff_real_polynomial_zero (G : GateLibrary) :
    SatisfiesMonomialCondition G ↔ ∃ v : Fin 3 → ℝ,
      ∀ e : EquationIndex G,
        MvPolynomial.eval₂ (algebraMap RealAlgebraic ℝ) v (equationPolynomial G e) = 0 := by
  rw [satisfiesMonomialCondition_iff_quadratic]
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨v, ?_⟩
    rintro (_ | e)
    · change MvPolynomial.eval₂ (algebraMap RealAlgebraic ℝ) v spherePolynomial = 0
      rw [spherePolynomial_eval, hv, sub_self]
    · exact (quadraticPolynomial_eval G e v).trans (he e)
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_, ?_⟩
    · exact sub_eq_zero.mp ((spherePolynomial_eval v).symm.trans (hv none))
    · intro e
      exact (quadraticPolynomial_eval G e v).symm.trans (hv (some e))

end
end AdditiveDichotomyRebuild.NativeAlgebraicMonomialPolynomialSystem
