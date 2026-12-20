import AdditiveDichotomyRebuild.GroupCommutatorBounds

/-! The finite-product error used in one semisimple commutator correction.
All exponentials and norms are actual Hilbert operator ones. -/
namespace AdditiveDichotomyRebuild.FiniteExponentialProducts
open WeakCompressionBounds LieProductFormulaBounds
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
abbrev Op := E →L[ℂ] E

def sumNorm (xs : List (Op (E := E))) : ℝ := (xs.map norm).sum
def flowProduct (xs : List (Op (E := E))) : Op (E := E) := (xs.map NormedSpace.exp).prod

omit [CompleteSpace E] in
theorem sumNorm_nonneg (xs : List (Op (E := E))) : 0 ≤ sumNorm xs := by
  induction xs with
  | nil => simp [sumNorm]
  | cons X xs ih => simpa [sumNorm] using add_nonneg (norm_nonneg X) ih

omit [CompleteSpace E] in
theorem norm_sum_le_sumNorm (xs : List (Op (E := E))) : ‖xs.sum‖ ≤ sumNorm xs := by
  induction xs with
  | nil => simp [sumNorm]
  | cons X xs ih =>
      simpa only [List.sum_cons, sumNorm, List.map_cons] using
        (norm_add_le X xs.sum).trans (add_le_add le_rfl ih)

theorem sum_mem_skew (xs : List (Op (E := E)))
    (h : ∀ X ∈ xs, X ∈ skewAdjoint (Op (E := E))) :
    xs.sum ∈ skewAdjoint (Op (E := E)) := by
  induction xs with
  | nil => exact (skewAdjoint _).zero_mem
  | cons X xs ih =>
      exact (skewAdjoint _).add_mem (h X (by simp)) (ih (by intro Y hY; exact h Y (by simp [hY])))

theorem flowProduct_norm_le_one (xs : List (Op (E := E)))
    (h : ∀ X ∈ xs, X ∈ skewAdjoint (Op (E := E))) : ‖flowProduct xs‖ ≤ 1 := by
  induction xs with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons X xs ih =>
      exact contraction_mul_norm _ _ (skew_exp_norm_le_one X (h X (by simp)))
        (ih (by intro Y hY; exact h Y (by simp [hY])))

/-- A quadratic estimate with a fixed finite number of factors. The
length factor is harmless for the fixed bracket family of the compiler. -/
theorem flowProduct_sum_error (xs : List (Op (E := E)))
    (h : ∀ X ∈ xs, X ∈ skewAdjoint (Op (E := E))) (hsmall : sumNorm xs ≤ 1) :
    ‖flowProduct xs - NormedSpace.exp xs.sum‖ ≤
      3 * (xs.length : ℝ) * (sumNorm xs)^2 := by
  induction xs with
  | nil => simp [flowProduct, sumNorm]
  | cons X xs ih =>
      have hx : X ∈ skewAdjoint (Op (E := E)) := h X (by simp)
      have ht : ∀ Y ∈ xs, Y ∈ skewAdjoint (Op (E := E)) := by
        intro Y hY; exact h Y (by simp [hY])
      have htot : sumNorm (X::xs) = ‖X‖ + sumNorm xs := rfl
      have htn : 0 ≤ sumNorm xs := sumNorm_nonneg xs
      have htx : sumNorm xs ≤ sumNorm (X::xs) := by rw [htot]; linarith [norm_nonneg X]
      have he := ih ht (htx.trans hsmall)
      have hlocal := exp_mul_exp_error X xs.sum
        ((add_le_add le_rfl (norm_sum_le_sumNorm xs)).trans (by simpa only [htot] using hsmall))
      have hlocal' : ‖NormedSpace.exp X * NormedSpace.exp xs.sum -
          NormedSpace.exp (X+xs.sum)‖ ≤ 3*(sumNorm (X::xs))^2 := by
        apply hlocal.trans
        rw [htot]
        gcongr
        exact norm_sum_le_sumNorm xs
      have hid : flowProduct (X::xs) - NormedSpace.exp (X+xs.sum) =
          NormedSpace.exp X * (flowProduct xs - NormedSpace.exp xs.sum) +
          (NormedSpace.exp X * NormedSpace.exp xs.sum - NormedSpace.exp (X+xs.sum)) := by
        change NormedSpace.exp X * flowProduct xs - _ = _
        noncomm_ring
      rw [List.sum_cons, hid]
      have hsquare : (sumNorm xs)^2 ≤ (sumNorm (X::xs))^2 := by gcongr
      calc
        _ ≤ ‖NormedSpace.exp X * (flowProduct xs-NormedSpace.exp xs.sum)‖ +
            ‖NormedSpace.exp X * NormedSpace.exp xs.sum-NormedSpace.exp (X+xs.sum)‖ := norm_add_le _ _
        _ ≤ (3*(xs.length : ℝ)*(sumNorm xs)^2) + 3*(sumNorm (X::xs))^2 :=
          add_le_add ((norm_mul_le _ _).trans ((mul_le_mul
            (skew_exp_norm_le_one X hx) he (norm_nonneg _) zero_le_one).trans_eq (one_mul _))) hlocal'
        _ ≤ (3*(xs.length : ℝ)*(sumNorm (X::xs))^2) + 3*(sumNorm (X::xs))^2 := by
          gcongr
        _ = _ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

end
end AdditiveDichotomyRebuild.FiniteExponentialProducts
