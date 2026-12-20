import AdditiveDichotomyRebuild.ProductPreserverGeometryNormalization
import AdditiveDichotomyRebuild.ProductPreserverDecompositionNormalization

namespace AdditiveDichotomyRebuild.ProductPreserverGeometry
noncomputable section
open GateSemantics ProductPreserverDecomposition HomogeneousRayReflection
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The literal standard unary zero vector at each physical site. -/
def zeroFactors (n : ℕ) : Fin n → UnaryState := fun _ b => if b=0 then 1 else 0

/-- Varying one unary factor is an actual linear map into the full register. -/
def rulingLinear {n : ℕ} (u : Fin n → UnaryState) (i : Fin n) :
    UnaryState →ₗ[ℂ] State n where
  toFun w := tensorState (Function.update u i w)
  map_add' a b := by
    funext x
    change partialTensor Finset.univ (Function.update u i (a+b)) x =
      partialTensor Finset.univ (Function.update u i a) x +
        partialTensor Finset.univ (Function.update u i b) x
    rw [partialTensor_update_factor _ _ (Finset.mem_univ i),
      partialTensor_update_factor _ _ (Finset.mem_univ i),
      partialTensor_update_factor _ _ (Finset.mem_univ i)]
    exact add_mul _ _ _
  map_smul' c a := by
    funext x
    change partialTensor Finset.univ (Function.update u i (c • a)) x =
      c * partialTensor Finset.univ (Function.update u i a) x
    rw [partialTensor_update_factor _ _ (Finset.mem_univ i),
      partialTensor_update_factor _ _ (Finset.mem_univ i)]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

@[simp] theorem tensorState_zeroFactors (n : ℕ) :
    tensorState (zeroFactors n) = basisState (vacuum n) :=
  (basisState_tensor (vacuum n)).symm

theorem zeroFactors_ne_zero {n : ℕ} (i : Fin n) : zeroFactors n i ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [zeroFactors] at h0

@[simp] theorem rulingLinear_zero {n : ℕ} (i : Fin n) :
    rulingLinear (zeroFactors n) i (fun b => if b=0 then 1 else 0) =
      basisState (vacuum n) := by
  change tensorState (Function.update (zeroFactors n) i (zeroFactors n i)) = _
  rw [Function.update_eq_self,tensorState_zeroFactors]

@[simp] theorem rulingLinear_one {n : ℕ} (i : Fin n) :
    rulingLinear (zeroFactors n) i (fun b => if b=1 then 1 else 0) =
      basisState (single i) := by
  rw [basisState_tensor]
  change tensorState (Function.update (zeroFactors n) i (fun b => if b=1 then 1 else 0)) = _
  congr 1
  funext j b
  by_cases hji : j=i
  · subst j
    simp [single]
  · simp [zeroFactors,single,vacuum,Function.update_of_ne hji]

/-- The standard one-site ruling is exactly the span of vacuum and that
site's single-flip state, with its actual unary coordinates. -/
theorem rulingLinear_zeroFactors_apply {n : ℕ} (i : Fin n) (w : UnaryState) :
    rulingLinear (zeroFactors n) i w =
      w 0 • basisState (vacuum n) + w 1 • basisState (single i) := by
  have hw : w = w 0 • (fun b : Bit => if b=0 then (1:ℂ) else 0) +
      w 1 • (fun b : Bit => if b=1 then (1:ℂ) else 0) := by
    funext b
    fin_cases b <;> simp
  conv_lhs => rw [hw]
  rw [map_add,map_smul,map_smul,rulingLinear_zero,rulingLinear_one]

theorem single_ne_vacuum {n : ℕ} (i : Fin n) : single i ≠ vacuum n := by
  intro h
  have hi := congrFun h i
  simp [single,vacuum] at hi

/-- A standard vacuum-plus-single vector is product before any gate acts. -/
theorem vacuum_add_single_product {n : ℕ} (i : Fin n) :
    IsProductTensor (basisState (vacuum n) + basisState (single i)) := by
  have h := isProductTensor_tensorState
    (Function.update (zeroFactors n) i (fun _ => (1:ℂ)))
  change IsProductTensor (rulingLinear (zeroFactors n) i (fun _ => (1:ℂ))) at h
  simpa only [rulingLinear_zeroFactors_apply,one_smul] using h

/-- Fixing the vacuum and preserving all pure products forces every
single-flip column onto one physical single-flip ray. The selected phase
has norm one by the actual unitary column identity. -/
theorem unitary_product_single_column {n : ℕ} {R : QubitMatrix n}
    (hR : IsUnitary R) (hP : PreservesPureProducts R)
    (hzero : ∀ y, R y (vacuum n) = (1 : QubitMatrix n) y (vacuum n))
    (i : Fin n) :
    ∃ (j : Fin n) (α : ℂ), ‖α‖ = 1 ∧
      ∀ y, R y (single i) = α * (if y=single j then 1 else 0) := by
  classical
  let : Nonempty (Fin n) := ⟨i⟩
  let ψ : State n := applyMatrix R (basisState (single i))
  have hψ : IsProductTensor ψ := isProductTensor_of_pure (hP _ (basisState_pure _))
  have hn : ψ ≠ 0 := applyMatrix_ne_zero_of_unitary hR (by
    intro h
    have h1 := congrFun h (single i)
    simp [basisState] at h1)
  obtain ⟨v,hv⟩ := hψ.exists_factors
  have hvn : ∀ j, v j ≠ 0 := tensorState_factors_ne_zero v (by simpa [← hv] using hn)
  have hrow := row_eq_of_unitary_column hR (vacuum n) hzero
  have hψ0 : ψ (vacuum n) = 0 := by
    rw [show ψ = fun y => R y (single i) from applyMatrix_basisState R _]
    change R (vacuum n) (single i) = 0
    rw [hrow]
    simp [(single_ne_vacuum i).symm]
  have hnot : ¬ SameRay (tensorState (zeroFactors n)) (tensorState v) := by
    rintro ⟨c,hc,he⟩
    have he0 := congrFun he (vacuum n)
    rw [← hv,hψ0,tensorState_zeroFactors] at he0
    have : c = 0 := by simpa [basisState] using he0.symm
    exact hc this
  have hsum : IsProductTensor (tensorState (zeroFactors n) + tensorState v) := by
    have hh := preserves_productTensor_of_preservesPureProducts R hP
      (vacuum_add_single_product i)
    have hlin : applyMatrix R (basisState (vacuum n) + basisState (single i)) =
        basisState (vacuum n) + ψ := by
      funext y
      simp only [applyMatrix,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      change applyMatrix R (basisState (vacuum n)) y + ψ y = _
      rw [applyMatrix_basisState]
      change R y (vacuum n) + ψ y = _
      rw [hzero]
      rfl
    rw [hlin,← tensorState_zeroFactors,hv] at hh
    exact hh
  obtain ⟨j,w,_,hw⟩ := sum_product_actual_ruling (zeroFactors n) v
    zeroFactors_ne_zero hvn hsum hnot
  have hψw : ψ = w 0 • basisState (vacuum n) + w 1 • basisState (single j) := by
    rw [hv,hw]
    exact rulingLinear_zeroFactors_apply j w
  have hw0 : w 0 = 0 := by
    have hh := congrFun hψw (vacuum n)
    rw [hψ0] at hh
    simpa [basisState,(single_ne_vacuum j).symm] using hh.symm
  have hcol : ∀ y, R y (single i) = w 1 * (if y=single j then 1 else 0) := by
    intro y
    have hh := congrFun hψw y
    rw [show ψ = fun y => R y (single i) from applyMatrix_basisState R _] at hh
    simpa [hw0,basisState] using hh
  have hnorm := LocalAdjointProductRigidity.unitary_mulVec_norm_sq hR (basisState (single i))
  have heval : R.mulVec (basisState (single i)) = fun y => R y (single i) :=
    applyMatrix_basisState R _
  rw [heval] at hnorm
  simp only [hcol] at hnorm
  have hs : ‖w 1‖ ^ 2 = 1 := by
    simpa only [basisState,mul_ite,mul_one,mul_zero,apply_ite,norm_zero,norm_one,ite_pow,
      zero_pow (by decide : (2:ℕ) ≠ 0),one_pow,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hnorm
  refine ⟨j,w 1,?_,hcol⟩
  nlinarith [norm_nonneg (w 1)]

end
end AdditiveDichotomyRebuild.ProductPreserverGeometry
