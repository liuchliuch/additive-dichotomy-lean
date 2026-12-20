import AdditiveDichotomyRebuild.ProductPreserverGeometryRuling
import AdditiveDichotomyRebuild.HomogeneousRayReflection

namespace AdditiveDichotomyRebuild.ProductPreserverGeometry
noncomputable section
open GateSemantics TensorProductReflection HomogeneousRayReflection
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Each nonzero actual unary vector is a nonzero scalar times a normalized
one, using its genuine Euclidean norm. -/
theorem exists_normalized_unary (v : UnaryState) (hv : v ≠ 0) :
    ∃ (c : ℂ) (w : UnaryState), c ≠ 0 ∧ UnaryNormalized w ∧ v = c • w := by
  let e : EuclideanSpace ℂ Bit := WithLp.toLp 2 v
  have he : e ≠ 0 := by
    intro h
    apply hv
    exact congrArg WithLp.ofLp h
  have hn : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  have hc : (‖e‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  refine ⟨(‖e‖ : ℂ), (‖e‖ : ℂ)⁻¹ • v, hc, ?_, ?_⟩
  · change (∑ b : Bit, ‖(‖e‖ : ℂ)⁻¹ * v b‖ ^ 2) = 1
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg e), mul_pow]
    rw [← Finset.mul_sum]
    have hs : (∑ b : Bit, ‖v b‖ ^ 2) = ‖e‖ ^ 2 :=
      (EuclideanSpace.norm_sq_eq e).symm
    rw [hs]
    field_simp
  · rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Normalize all actual unary factors before applying the source's
normalized pure-product preservation condition. -/
theorem tensorState_eq_normalized_scale {n : ℕ} (u : Fin n → UnaryState)
    (hu : ∀ i, u i ≠ 0) :
    ∃ (c : ℂ) (v : Fin n → UnaryState), c ≠ 0 ∧
      (∀ i, UnaryNormalized (v i)) ∧ tensorState u = c • tensorState v := by
  have hex := fun i => exists_normalized_unary (u i) (hu i)
  choose c v hc hv he using hex
  refine ⟨∏ i, c i, v, Finset.prod_ne_zero_iff.mpr (fun i _ => hc i), hv, ?_⟩
  funext x
  simp only [tensorState, he, Pi.smul_apply, smul_eq_mul]
  exact Finset.prod_mul_distrib

/-- The original normalized source predicate already implies preservation
of every algebraic product vector and zero, including arity zero. -/
theorem preserves_productTensor_of_preservesPureProducts {n : ℕ} (U : QubitMatrix n)
    (hU : PreservesPureProducts U) {ψ : State n} (hψ : IsProductTensor ψ) :
    IsProductTensor (applyMatrix U ψ) := by
  obtain ⟨c,u,rfl⟩ := hψ
  by_cases hu : tensorState u = 0
  · simp only [hu, smul_zero, applyMatrix_zero_state]
    exact isProductTensor_zero n
  · obtain ⟨d,v,_,hv,he⟩ := tensorState_eq_normalized_scale u
      (tensorState_factors_ne_zero u hu)
    rw [he, smul_smul, applyMatrix_smul_state]
    exact (isProductTensor_of_pure (hU _ (isPureProductState_tensorState hv))).smul (c*d)

/-- Native library hypothesis with its actual gate matrix; no extra linear
product-preserver assumption is needed downstream. -/
theorem native_preserves_productTensor (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (g : Fin G.size) {ψ : State (G.arity g)} (hψ : IsProductTensor ψ) :
    IsProductTensor (applyMatrix (G.matrix g) ψ) :=
  preserves_productTensor_of_preservesPureProducts (G.matrix g) (hG g) hψ

end
end AdditiveDichotomyRebuild.ProductPreserverGeometry
