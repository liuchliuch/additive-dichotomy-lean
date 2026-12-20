import AdditiveDichotomyRebuild.HomogeneousChartReconstruction

/-! Algebraic directional derivatives, actual substitution chain rule, and vacuum chart. -/
namespace AdditiveDichotomyRebuild.PolynomialDirectionalDerivative
open scoped BigOperators
noncomputable section
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The actual Jacobian applied to a direction, computed from polynomial partial derivatives. -/
def derivativeAt (f : MvPolynomial α ℂ) (z v : α → ℂ) : ℂ :=
  ∑ i, v i * MvPolynomial.eval z (MvPolynomial.pderiv i f)

@[simp] theorem derivativeAt_C (c : ℂ) (z v : α → ℂ) :
    derivativeAt (MvPolynomial.C c) z v = 0 := by simp [derivativeAt]

@[simp] theorem derivativeAt_X (j : α) (z v : α → ℂ) :
    derivativeAt (MvPolynomial.X j) z v = v j := by
  simp [derivativeAt, MvPolynomial.pderiv_X, Pi.single_apply]

theorem derivativeAt_add (f g : MvPolynomial α ℂ) (z v : α → ℂ) :
    derivativeAt (f + g) z v = derivativeAt f z v + derivativeAt g z v := by
  simp [derivativeAt, mul_add, Finset.sum_add_distrib]

theorem derivativeAt_mul (f g : MvPolynomial α ℂ) (z v : α → ℂ) :
    derivativeAt (f * g) z v = derivativeAt f z v * MvPolynomial.eval z g +
      MvPolynomial.eval z f * derivativeAt g z v := by
  simp only [derivativeAt, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem derivativeAt_smul (c : ℂ) (f : MvPolynomial α ℂ) (z v : α → ℂ) :
    derivativeAt (c • f) z v = c * derivativeAt f z v := by
  rw [MvPolynomial.smul_eq_C_mul, derivativeAt_mul]
  simp

theorem derivativeAt_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial α ℂ)
    (z v : α → ℂ) : derivativeAt (∑ i ∈ s, f i) z v = ∑ i ∈ s, derivativeAt (f i) z v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [derivativeAt]
  | @insert i s hi ih => simp [hi, derivativeAt_add, ih]

theorem eval_aeval (g : α → MvPolynomial β ℂ) (f : MvPolynomial α ℂ) (z : β → ℂ) :
    MvPolynomial.eval z (MvPolynomial.aeval g f) =
      MvPolynomial.eval (fun j => MvPolynomial.eval z (g j)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f h hf hh => simp only [map_add, hf, hh]
  | mul_X f j hf => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hf]

/-- Full finite polynomial chain rule, including the actual transformed base point. -/
theorem derivativeAt_aeval (g : α → MvPolynomial β ℂ) (f : MvPolynomial α ℂ)
    (z v : β → ℂ) :
    derivativeAt (MvPolynomial.aeval g f) z v =
      derivativeAt f (fun j => MvPolynomial.eval z (g j))
        (fun j => derivativeAt (g j) z v) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f h hf hh => simp only [map_add, derivativeAt_add, hf, hh]
  | mul_X f j hf => simp only [map_mul, MvPolynomial.aeval_X, derivativeAt_mul,
      derivativeAt_X, MvPolynomial.eval_X, hf, eval_aeval]

/-- Linearity in the tangent vector is proved from the partial derivative sum. -/
def derivativeLinear (f : MvPolynomial α ℂ) (z : α → ℂ) : (α → ℂ) →ₗ[ℂ] ℂ where
  toFun := derivativeAt f z
  map_add' v w := by simp [derivativeAt, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [derivativeAt, Finset.mul_sum, mul_assoc]

/-- The actual affine chart is substitution of one for the vacuum variable. -/
theorem chartRestriction_eq_aeval : HomogeneousChartReconstruction.chartRestriction (β := β) =
    MvPolynomial.aeval (fun j : Option β => j.elim 1 MvPolynomial.X) := by
  apply MvPolynomial.algHom_ext
  intro j
  cases j <;> simp

def transverseDirection (v : β → ℂ) : Option β → ℂ := fun j => j.elim 0 v

theorem derivativeAt_chart (f : MvPolynomial (Option β) ℂ) (v : β → ℂ) :
    derivativeAt (HomogeneousChartReconstruction.chartRestriction f) (fun _ => 0) v =
      derivativeAt f HomogeneousChartReconstruction.vacuumPoint (transverseDirection v) := by
  rw [chartRestriction_eq_aeval, derivativeAt_aeval]
  congr 1
  · funext j
    cases j <;> simp [HomogeneousChartReconstruction.vacuumPoint]
  · funext j
    cases j with
    | none => exact derivativeAt_C 1 _ _
    | some j => exact derivativeAt_X j _ _

end
end AdditiveDichotomyRebuild.PolynomialDirectionalDerivative
