import AdditiveDichotomyRebuild.NativeCompactFlowWitness

/-! A generic tangent-to-flow theorem for closed subgroups of finite complex
matrix units. No flow convergence or one-parameter membership is assumed. -/
namespace AdditiveDichotomyRebuild.NativeCompactFlowTangent
open Filter Set Topology
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _

/-- The literal matrix exponential and its explicit inverse. -/
def matrixExpUnit (A : Matrix ι ι ℂ) : (Matrix ι ι ℂ)ˣ where
  val := NormedSpace.exp A
  inv := NormedSpace.exp (-A)
  val_inv := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl A).neg_right]
    simp
  inv_val := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl A).neg_left]
    simp

@[simp] theorem matrixExpUnit_val (A : Matrix ι ι ℂ) :
    (matrixExpUnit A : Matrix ι ι ℂ) = NormedSpace.exp A := rfl

@[simp] theorem matrixExpUnit_neg (A : Matrix ι ι ℂ) :
    matrixExpUnit (-A) = (matrixExpUnit A)⁻¹ := by
  apply Units.ext
  rfl

theorem matrixExpUnit_nsmul (k : ℕ) (A : Matrix ι ι ℂ) :
    matrixExpUnit (k • A) = matrixExpUnit A ^ k := by
  apply Units.ext
  exact NormedSpace.exp_nsmul k A

theorem matrixExpUnit_zsmul (k : ℤ) (A : Matrix ι ι ℂ) :
    matrixExpUnit (k • A) = matrixExpUnit A ^ k := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [natCast_zsmul, matrixExpUnit_nsmul, zpow_natCast]
  · rw [neg_smul, natCast_zsmul, matrixExpUnit_neg, matrixExpUnit_nsmul,
      zpow_neg, zpow_natCast]

theorem continuous_matrixExpUnit : Continuous (matrixExpUnit (ι := ι)) := by
  apply Units.continuous_iff.mpr
  exact ⟨NormedSpace.exp_continuous, NormedSpace.exp_continuous.comp continuous_neg⟩

/-- Every real-time flow point is a limit of actual integer powers in `H`.
Skew-adjointness is unnecessary for this implication; it may be established
separately when selecting the normalized limiting direction. -/
theorem closed_subgroup_tangent_flow (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix ι ι ℂ)ˣ))
    (Z : ℕ → Matrix ι ι ℂ) (hne : ∀ j, Z j ≠ 0)
    (hzero : Tendsto Z atTop (𝓝 0))
    (hmem : ∀ j, matrixExpUnit (Z j) ∈ H) (X : Matrix ι ι ℂ)
    (hdir : Tendsto (fun j => ‖Z j‖⁻¹ • Z j) atTop (𝓝 X)) :
    ∀ t : ℝ, matrixExpUnit (t • X) ∈ H := by
  intro t
  have hr : Tendsto (fun j => ‖Z j‖) atTop (𝓝 0) := by simpa using hzero.norm
  have hc := NativeCompactFlowWitness.tendsto_floor_multiple
    (fun j => norm_pos_iff.mpr (hne j)) hr t
  have harg : Tendsto (fun j => (⌊t / ‖Z j‖⌋ : ℤ) • Z j) atTop (𝓝 (t • X)) := by
    have h := hc.smul hdir
    convert h using 1
    funext j
    simp only [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hne j)),
      mul_one, Int.cast_smul_eq_zsmul]
  apply hH.mem_of_tendsto (continuous_matrixExpUnit.continuousAt.tendsto.comp harg)
  apply Eventually.of_forall
  intro j
  change matrixExpUnit ((⌊t / ‖Z j‖⌋ : ℤ) • Z j) ∈ H
  rw [matrixExpUnit_zsmul]
  exact H.zpow_mem (hmem j) _

/-- Matrix-coordinate variant for a closed submonoid, with the necessary
positive and negative time-one memberships explicitly supplied. -/
theorem closed_submonoid_tangent_flow (H : Submonoid (Matrix ι ι ℂ))
    (hH : IsClosed (H : Set (Matrix ι ι ℂ)))
    (Z : ℕ → Matrix ι ι ℂ) (hne : ∀ j, Z j ≠ 0)
    (hzero : Tendsto Z atTop (𝓝 0))
    (hplus : ∀ j, NormedSpace.exp (Z j) ∈ H)
    (hminus : ∀ j, NormedSpace.exp (-Z j) ∈ H) (X : Matrix ι ι ℂ)
    (hdir : Tendsto (fun j => ‖Z j‖⁻¹ • Z j) atTop (𝓝 X)) :
    ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H := by
  intro t
  have hr : Tendsto (fun j => ‖Z j‖) atTop (𝓝 0) := by simpa using hzero.norm
  have hc := NativeCompactFlowWitness.tendsto_floor_multiple
    (fun j => norm_pos_iff.mpr (hne j)) hr t
  have harg : Tendsto (fun j => (⌊t / ‖Z j‖⌋ : ℤ) • Z j) atTop (𝓝 (t • X)) := by
    have h := hc.smul hdir
    convert h using 1
    funext j
    simp only [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hne j)),
      mul_one, Int.cast_smul_eq_zsmul]
  apply hH.mem_of_tendsto harg.exp
  apply Eventually.of_forall
  intro j
  obtain ⟨k, hk | hk⟩ := (⌊t / ‖Z j‖⌋).eq_nat_or_neg
  · rw [hk, natCast_zsmul, NormedSpace.exp_nsmul]
    exact H.pow_mem (hplus j) k
  · rw [hk, neg_smul, natCast_zsmul, ← smul_neg, NormedSpace.exp_nsmul]
    exact H.pow_mem (hminus j) k

end
end AdditiveDichotomyRebuild.NativeCompactFlowTangent
