import AdditiveDichotomyRebuild.PolynomialFrechetJacobian
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The actual analytic Jacobian descends to the radial quotient at a
homogeneous common zero. Its injectivity is exactly the orthogonal tangent
condition used in coherent localization. -/
namespace AdditiveDichotomyRebuild.ProjectiveTangentJacobian
open PolynomialFrechetJacobian ArbitraryVacuumExcitationDecay
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {α ν : Type*} [Fintype α] [DecidableEq α]

def jacobianLinear (F : ν → MvPolynomial α ℂ) (z : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ α →ₗ[ℂ] (ν → ℂ) :=
  LinearMap.pi (fun j => (euclideanDerivativeCLM (F j) z).toLinearMap)

@[simp] theorem jacobianLinear_apply (F : ν → MvPolynomial α ℂ)
    (z v : EuclideanSpace ℂ α) (j : ν) :
    jacobianLinear F z v j = euclideanDerivativeCLM (F j) z v := rfl

/-- Homogeneous Euler identity makes the full radial line lie in the kernel. -/
theorem radialLine_le_kernel (d : ν → ℕ) (F : ν → MvPolynomial α ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (d j)) (z : EuclideanSpace ℂ α)
    (hzero : ∀ j, MvPolynomial.eval z.ofLp (F j) = 0) :
    Submodule.span ℂ {z} ≤ LinearMap.ker (jacobianLinear F z) := by
  rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
  funext j
  simp [homogeneous_radial_derivative (F j) (d j) (hF j), hzero j]

/-- The actual derivative on the quotient by the scalar radial direction. -/
def quotientJacobian (d : ν → ℕ) (F : ν → MvPolynomial α ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (d j)) (z : EuclideanSpace ℂ α)
    (hzero : ∀ j, MvPolynomial.eval z.ofLp (F j) = 0) :
    (EuclideanSpace ℂ α ⧸ Submodule.span ℂ {z}) →ₗ[ℂ] (ν → ℂ) :=
  (Submodule.span ℂ {z}).liftQ (jacobianLinear F z) (radialLine_le_kernel d F hF z hzero)

@[simp] theorem quotientJacobian_mk (d : ν → ℕ) (F : ν → MvPolynomial α ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (d j)) (z : EuclideanSpace ℂ α)
    (hzero : ∀ j, MvPolynomial.eval z.ofLp (F j) = 0) (v : EuclideanSpace ℂ α) :
    quotientJacobian d F hF z hzero (Submodule.Quotient.mk v) = jacobianLinear F z v := rfl

/-- Literal analytic quotient-tangent injectivity and the orthogonal model
are equivalent, rather than separately assumed interfaces. -/
theorem quotientJacobian_injective_iff (d : ν → ℕ) (F : ν → MvPolynomial α ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (d j)) (z : EuclideanSpace ℂ α)
    (hz : ‖z‖ = 1) (hzero : ∀ j, MvPolynomial.eval z.ofLp (F j) = 0) :
    Function.Injective (quotientJacobian d F hF z hzero) ↔ ProjectiveJacobianInjective F z := by
  rw [projectiveJacobianInjective_iff_radial_kernel d F hF z hz hzero]
  constructor
  · intro hinj v
    constructor
    · intro hv
      have he : quotientJacobian d F hF z hzero (Submodule.Quotient.mk v) =
          quotientJacobian d F hF z hzero 0 := by
        rw [map_zero, quotientJacobian_mk]
        funext j
        exact hv j
      have hm : v ∈ Submodule.span ℂ {z} := (Submodule.Quotient.mk_eq_zero _).mp (hinj he)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩ j
      rw [map_smul, homogeneous_radial_derivative (F j) (d j) (hF j), hzero j]
      simp
  · intro h
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.ker_liftQ_eq_bot
    intro v hv
    apply Submodule.mem_span_singleton.mpr
    obtain ⟨c, hc⟩ := (h v).mp (fun j => congrFun hv j)
    exact ⟨c, hc.symm⟩

end
end AdditiveDichotomyRebuild.ProjectiveTangentJacobian
