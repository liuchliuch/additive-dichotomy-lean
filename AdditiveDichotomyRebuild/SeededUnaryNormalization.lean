import AdditiveDichotomyRebuild.SeededUnaryGeneration
import AdditiveDichotomyRebuild.AxisLineNormalization

namespace AdditiveDichotomyRebuild.SeededControlRecipe
open GateSemantics ComputationalSlicing OneSitePauliAlgebra NoncommutingUnaryNativeControl
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Removing the real scalar part and rescaling produces a genuine unit
Bloch axis in the same finite recipe, with no externally chosen frame. -/
theorem normalized_unary_recipe {G : GateLibrary} {s : ℕ} {S : QubitMatrix s}
    {A : QubitMatrix 1} (hH : A.conjTranspose=A) (hn : ¬ IsScalar A)
    (rA : SeededControlRecipe G S A) :
    ∃ u : Coordinates, normSq u=1 ∧
      Nonempty (SeededControlRecipe G S (unaryMatrixEquiv (axis u))) := by
  let M := unaryMatrixEquiv.symm A
  have hM : Hermitian M := by
    change star (unaryMatrixEquiv.symm A) = unaryMatrixEquiv.symm A
    rw [← map_star]
    exact congrArg unaryMatrixEquiv.symm hH
  have he : M = (scalarPart M : ℂ) • (1 : OneSitePauliAlgebra.UnaryMatrix) +
      axis (vectorPart M) := by
    rw [← hermitian_reconstruct hM]
    simpa only [scalarPart_matrix, vectorPart_matrix, scale_one, Complex.ofReal_one, one_smul] using
      affine_axis_eq (scalarPart M) 1 (vectorPart M)
  have hv : vectorPart M ≠ zeroCoordinates := by
    intro hz
    apply hn
    refine ⟨(scalarPart M : ℂ), ?_⟩
    have hm : M = (scalarPart M : ℂ) • (1 : OneSitePauliAlgebra.UnaryMatrix) := by
      simpa only [hz, axis, matrix_zero, add_zero] using he
    have hp := congrArg unaryMatrixEquiv hm
    simpa only [map_smul, map_one, StarAlgEquiv.apply_symm_apply, M] using hp
  refine ⟨normalizedCoordinates (vectorPart M), normSq_normalized hv, ?_⟩
  let c : ℝ := (Real.sqrt (normSq (vectorPart M)))⁻¹
  have ha : axis (normalizedCoordinates (vectorPart M)) =
      (c : ℂ) • (M - (scalarPart M : ℂ) • 1) := by
    change axis (OneSitePauliAlgebra.scale c (vectorPart M)) = _
    have hr : M - (scalarPart M : ℂ) • 1 = axis (vectorPart M) :=
      sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))
    rw [axis_scale, hr]
  have hmap := congrArg unaryMatrixEquiv ha
  simp only [map_smul, map_sub, map_one, StarAlgEquiv.apply_symm_apply, M] at hmap
  exact ⟨(scale c (rA.sub (scale (scalarPart M) (identity 1)))).cast hmap.symm⟩

end
end AdditiveDichotomyRebuild.SeededControlRecipe
