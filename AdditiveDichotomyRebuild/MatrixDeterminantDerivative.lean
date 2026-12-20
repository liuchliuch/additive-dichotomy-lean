import Mathlib

/-! The derivative of the actual finite determinant along a real matrix
curve through identity is the trace of its actual derivative. The proof
uses the finite Leibniz formula and the determinant polynomial at identity.
-/
namespace AdditiveDichotomyRebuild.MatrixDeterminantDerivative

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def entryLinear (i j : ι) : Mat →ₗ[ℝ] ℂ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def entryCLM (i j : ι) : Mat →L[ℝ] ℂ := (entryLinear i j).toContinuousLinearMap

omit [DecidableEq ι] in
@[simp] theorem entryCLM_apply (i j : ι) (M : Mat) : entryCLM i j M = M i j := rfl

theorem hasDerivAt_entry {F : ℝ → Mat} {A : Mat} {t : ℝ}
    (hF : HasDerivAt F A t) (i j : ι) :
    HasDerivAt (fun s => F s i j) (A i j) t := by
  simpa only [Function.comp_def, entryCLM_apply] using!
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt t hF

private def leibnizDerivative (A : Mat) : ℂ :=
  ∑ σ : Equiv.Perm ι, ((σ.sign : ℤ) : ℂ) *
    ∑ i : ι, (∏ j ∈ Finset.univ.erase i, (1 : Mat) (σ j) j) * A (σ i) i

private theorem hasDerivAt_det_leibniz {F : ℝ → Mat} {A : Mat}
    (hF0 : F 0 = 1) (hF : HasDerivAt F A 0) :
    HasDerivAt (fun t => Matrix.det (F t)) (leibnizDerivative A) 0 := by
  classical
  have hp (σ : Equiv.Perm ι) :
      HasDerivAt (fun t => ∏ i : ι, F t (σ i) i)
        (∑ i : ι, (∏ j ∈ Finset.univ.erase i, (1 : Mat) (σ j) j) * A (σ i) i) 0 := by
    simpa only [hF0, smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u := Finset.univ)
        (fun i _ => hasDerivAt_entry hF (σ i) i))
  simpa only [Matrix.det_apply', leibnizDerivative] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ =>
      (hp σ).const_mul (((σ.sign : ℤ) : ℂ))))

theorem hasDerivAt_det_one_add_smul (A : Mat) :
    HasDerivAt (fun t : ℝ => Matrix.det (1 + t • A)) (Matrix.trace A) 0 := by
  let p : Polynomial ℂ := Matrix.det
    ((1 : Matrix ι ι (Polynomial ℂ)) + (Polynomial.X : Polynomial ℂ) • A.map Polynomial.C)
  have heval (t : ℝ) : p.eval (t : ℂ) = Matrix.det (1 + t • A) := by
    change (Polynomial.evalRingHom (t : ℂ))
      (Matrix.det ((1 : Matrix ι ι (Polynomial ℂ)) + (Polynomial.X : Polynomial ℂ) • A.map Polynomial.C)) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.map_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul]
    by_cases hij : i = j <;>
      simp only [hij, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_zero] <;> ring
  have htrace : p.derivative.eval 0 = Matrix.trace A :=
    Matrix.derivative_det_one_add_X_smul A
  simpa only [heval, htrace] using (p.hasDerivAt (0 : ℂ)).comp_ofReal

private theorem leibnizDerivative_eq_trace (A : Mat) : leibnizDerivative A = Matrix.trace A := by
  have ha : HasDerivAt (fun t : ℝ => (1 : Mat) + t • A) A 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add (1 : Mat)
  exact (hasDerivAt_det_leibniz (by simp) ha).unique (hasDerivAt_det_one_add_smul A)

/-- The real derivative at identity of the actual determinant is trace.
No determinant/exponential differential identity is assumed. -/
theorem hasDerivAt_det_at_identity {F : ℝ → Mat} {A : Mat}
    (hF0 : F 0 = 1) (hF : HasDerivAt F A 0) :
    HasDerivAt (fun t => Matrix.det (F t)) (Matrix.trace A) 0 := by
  simpa only [leibnizDerivative_eq_trace] using hasDerivAt_det_leibniz hF0 hF

theorem trace_eq_zero_of_det_eq_one {F : ℝ → Mat} {A : Mat}
    (hF0 : F 0 = 1) (hF : HasDerivAt F A 0)
    (hdet : ∀ t, Matrix.det (F t) = 1) : Matrix.trace A = 0 := by
  have hc : HasDerivAt (fun t : ℝ => Matrix.det (F t)) 0 0 := by
    simpa only [hdet] using hasDerivAt_const (0 : ℝ) (1 : ℂ)
  exact (hasDerivAt_det_at_identity hF0 hF).unique hc

end
end AdditiveDichotomyRebuild.MatrixDeterminantDerivative
