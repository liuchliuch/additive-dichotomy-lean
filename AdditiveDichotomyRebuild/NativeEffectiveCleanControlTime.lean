import AdditiveDichotomyRebuild.NativeEffectiveCleanControl
import AdditiveDichotomyRebuild.LieProductFormulaBounds

/-! The exact dyadic family can be used with a sufficiently close numerical
time for an analytic target. The original comparison phase is retained. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open GateSemantics WeakCompressionBounds LieProductFormulaBounds
open NativeFreshAncillaComposition
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {G : GateLibrary} {n : ℕ}

theorem exp_time_error (A : Operator (Bits n)) (hA : A ∈ skewAdjoint (Operator (Bits n)))
    (s t : ℝ) (hlocal : |s-t| * ‖A‖ ≤ 1) :
    ‖NormedSpace.exp (s • A)-NormedSpace.exp (t • A)‖ ≤ 2*(|s-t| * ‖A‖) := by
  let : CompleteSpace (Hilbert (Bits n)) := inferInstance
  let : CompleteSpace (Operator (Bits n)) := inferInstance
  let : NormedAlgebra ℚ (Operator (Bits n)) := .restrictScalars ℚ ℂ _
  have hc : Commute ((s-t) • A) (t • A) := by
    have h := ((Commute.refl A).smul_left (algebraMap ℝ ℂ (s-t))).smul_right (algebraMap ℝ ℂ t)
    simpa only [IsScalarTower.algebraMap_smul] using h
  have hadd : (s-t) • A + t • A = s • A := by
    calc
      _ = ((s-t)+t) • A := (add_smul (s-t) t A).symm
      _ = _ := by rw [sub_add_cancel]
  have hsplit : NormedSpace.exp (s • A) =
      NormedSpace.exp ((s-t) • A) * NormedSpace.exp (t • A) := by
    rw [← NormedSpace.exp_add_of_commute hc,hadd]
  have hd : NormedSpace.exp (s • A)-NormedSpace.exp (t • A) =
      (NormedSpace.exp ((s-t) • A)-1)*NormedSpace.exp (t • A) := by
    rw [hsplit,sub_mul,one_mul]
  have hn : ‖((s-t) • A : Operator (Bits n))‖ = |s-t| * ‖A‖ := by
    rw [norm_smul,Real.norm_eq_abs]
  have hExp : ‖NormedSpace.exp ((s-t) • A)-1‖ ≤ 2*‖((s-t) • A : Operator (Bits n))‖ := by
    let : NormedAlgebra ℝ (Operator (Bits n)) := .restrictScalars ℝ ℂ _
    exact norm_exp_sub_one_le _ (hn.trans_le hlocal)
  rw [hd]
  apply (norm_mul_le _ _).trans
  calc
    _ ≤ (2 * |s-t| * ‖A‖)*1 := mul_le_mul
      (by rw [hn] at hExp; linarith) (skew_exp_norm_le_one _ (real_smul_skewAdjoint A hA t))
      (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem approximates_of_time_error (A : Operator (Bits n))
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (u : NativeBlock G n) (s t ε : ℝ)
    (hu : u.Approximates (NormedSpace.exp (s • A)) ε) (hlocal : |s-t| * ‖A‖ ≤ 1) :
    u.Approximates (NormedSpace.exp (t • A)) (ε+2*(|s-t| * ‖A‖)) := by
  obtain ⟨ζ,hζ,he⟩ := hu
  refine ⟨ζ,hζ,?_⟩
  have hp : ‖ζ • NormedSpace.exp (s • A)-ζ • NormedSpace.exp (t • A)‖ ≤
      2*(|s-t| * ‖A‖) := by
    have he' := smul_sub ζ (NormedSpace.exp (s • A)) (NormedSpace.exp (t • A))
    rw [← he',norm_smul,hζ,one_mul]
    exact exp_time_error A hA s t hlocal
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hp)

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
