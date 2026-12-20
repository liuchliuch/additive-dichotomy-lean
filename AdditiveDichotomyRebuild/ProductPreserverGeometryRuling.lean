import AdditiveDichotomyRebuild.ProductPreserverGeometry

namespace AdditiveDichotomyRebuild.ProductPreserverGeometry
noncomputable section
open GateSemantics
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Literal evaluation after replacing one factor. -/
theorem partialTensor_update_factor {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → UnaryState) {i : ι} (hi : i ∈ s)
    (w : UnaryState) (x : ι → Bit) :
    partialTensor s (Function.update u i w) x =
      w (x i) * partialTensor (s.erase i) u x := by
  rw [partialTensor_factor s _ x hi, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem tensorState_scale_factor {n : ℕ} (u : Fin n → UnaryState) (i : Fin n) (c : ℂ) :
    tensorState (Function.update u i (c • u i)) = c • tensorState u := by
  funext x
  change partialTensor Finset.univ (Function.update u i (c • u i)) x =
    c * partialTensor Finset.univ u x
  rw [partialTensor_update_factor _ _ (Finset.mem_univ i),
    partialTensor_factor _ _ _ (Finset.mem_univ i)]
  simp [mul_assoc]

/-- At positive arity the explicit global scalar can be absorbed into one
actual unary factor, without normalization assumptions. -/
theorem IsProductTensor.exists_factors {n : ℕ} [Nonempty (Fin n)] {ψ : State n}
    (h : IsProductTensor ψ) : ∃ u : Fin n → UnaryState, ψ = tensorState u := by
  obtain ⟨c,u,rfl⟩ := h
  let i : Fin n := Classical.choice inferInstance
  exact ⟨Function.update u i (c • u i), (tensorState_scale_factor u i c).symm⟩

theorem tensorState_factors_ne_zero {n : ℕ} (u : Fin n → UnaryState)
    (hu : tensorState u ≠ 0) (i : Fin n) : u i ≠ 0 := by
  intro hi
  apply hu
  funext x
  change partialTensor Finset.univ u x = 0
  rw [partialTensor_factor _ _ _ (Finset.mem_univ i), hi]
  simp

/-- Independent nonzero changes of scalar in the factors give precisely
the corresponding nonzero scalar change of the actual full tensor. -/
theorem tensorState_sameRay {n : ℕ} (u v : Fin n → UnaryState)
    (h : ∀ i, SameRay (u i) (v i)) : SameRay (tensorState u) (tensorState v) := by
  choose c hc hv using h
  refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.mpr (fun i _ => hc i), ?_⟩
  funext x
  simp only [tensorState, hv, Pi.smul_apply, smul_eq_mul]
  exact Finset.prod_mul_distrib

/-- A nonproportional product pair has at least one genuinely different
factor ray; this includes a proof that the zero-wire case is impossible. -/
theorem exists_factor_det_ne_zero {n : ℕ} (u v : Fin n → UnaryState)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hne : ¬ SameRay (tensorState u) (tensorState v)) :
    ∃ i, unaryDet (u i) (v i) ≠ 0 := by
  by_contra h
  apply hne
  apply tensorState_sameRay u v
  intro i
  apply (sameRay_iff_det_eq_zero (hu i) (hv i)).mpr
  simpa using not_exists.mp h i

/-- The source's local ruling statement, derived from actual tensor coordinates. -/
theorem sum_product_single_site {n : ℕ} (u v : Fin n → UnaryState)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hsum : IsProductTensor (tensorState u + tensorState v))
    (hne : ¬ SameRay (tensorState u) (tensorState v)) :
    ∃ i : Fin n, unaryDet (u i) (v i) ≠ 0 ∧
      ∀ j : Fin n, j ≠ i → SameRay (u j) (v j) := by
  obtain ⟨i,hi⟩ := exists_factor_det_ne_zero u v hu hv hne
  exact ⟨i,hi,fun j hji => (sameRay_iff_det_eq_zero (hu j) (hv j)).mpr
    (sum_product_other_det_zero u v hu hv hsum hi hji)⟩

/-- When all other factor rays agree, their scalar changes can be absorbed
into the one varying factor. The resulting equality is of actual vectors. -/
theorem tensorState_eq_update_of_other_rays {n : ℕ} (u v : Fin n → UnaryState)
    (i : Fin n) (h : ∀ j : Fin n, j ≠ i → SameRay (u j) (v j)) :
    ∃ w : UnaryState, tensorState v = tensorState (Function.update u i w) := by
  classical
  have hex : ∀ j : Fin n, ∃ c : ℂ, c ≠ 0 ∧ (j ≠ i → v j = c • u j) := by
    intro j
    by_cases hji : j = i
    · exact ⟨1,one_ne_zero,fun hn => (hn hji).elim⟩
    · obtain ⟨c,hc,he⟩ := h j hji
      exact ⟨c,hc,fun _ => he⟩
  choose c _ hc using hex
  let d : ℂ := ∏ j ∈ Finset.univ.erase i, c j
  refine ⟨d • v i, ?_⟩
  funext x
  have htail : partialTensor (Finset.univ.erase i) v x =
      d * partialTensor (Finset.univ.erase i) u x := by
    dsimp [partialTensor,d]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    rw [hc j (Finset.ne_of_mem_erase hj)]
    rfl
  change partialTensor Finset.univ v x =
    partialTensor Finset.univ (Function.update u i (d • v i)) x
  rw [partialTensor_factor _ _ _ (Finset.mem_univ i),
    partialTensor_update_factor _ _ (Finset.mem_univ i), htail]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- A nonproportional pair whose sum is product lies in one literal unary
ruling through the first tensor. No output ruling is supplied as input. -/
theorem sum_product_actual_ruling {n : ℕ} (u v : Fin n → UnaryState)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hsum : IsProductTensor (tensorState u + tensorState v))
    (hne : ¬ SameRay (tensorState u) (tensorState v)) :
    ∃ (i : Fin n) (w : UnaryState), unaryDet (u i) (v i) ≠ 0 ∧
      tensorState v = tensorState (Function.update u i w) := by
  obtain ⟨i,hi,hother⟩ := sum_product_single_site u v hu hv hsum hne
  obtain ⟨w,hw⟩ := tensorState_eq_update_of_other_rays u v i hother
  exact ⟨i,w,hi,hw⟩

end
end AdditiveDichotomyRebuild.ProductPreserverGeometry
