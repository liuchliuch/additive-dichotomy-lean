import AdditiveDichotomyRebuild.ObliqueUnaryControlCompression

/-! The oblique unary branch uses the original native gates and actual
computational endpoint recipes for all four tomography projectors. -/
namespace AdditiveDichotomyRebuild.ObliqueUnaryControlClassification
open GateSemantics GlobalCommonDiagonal ObliqueProductTomography ProductProjectorTomography
open ComputationalSlicing HomogeneousPowerActivation
open OneSitePauliAlgebra hiding UnaryMatrix
open NoncommutingUnaryNativeControl
noncomputable section

theorem oblique_noncommuting_unary_recipe {G : GateLibrary} {s : ℕ} {S : QubitMatrix s}
    (hm : ¬ SatisfiesMonomialCondition G) (u : Coordinates) (hu : normSq u=1)
    (hz : 0 < |u.z|) (hzt : |u.z| < 1)
    (rN : SeededControlRecipe G S (unaryQubitMatrix (axis u))) :
    ∃ M : UnaryMatrix, M.conjTranspose=M ∧ axis u*M ≠ M*axis u ∧
      Nonempty (SeededControlRecipe G S (unaryQubitMatrix M)) := by
  obtain ⟨g,i,j,q,hM,hcomm⟩ := oblique_nonmonomial_noncommuting_witness G hm u hu hz hzt
  have rP : SeededControlRecipe G S (siteOperator i (axis u)) :=
    (rN.place (singlePort i)).cast (siteOperator_eq_place i (axis u)).symm
  let a : GateApplication G (G.arity g) := ⟨g,Function.Embedding.refl _⟩
  have rA : SeededControlRecipe G S
      (G.matrix g * siteOperator i (axis u) * (G.matrix g).conjTranspose) :=
    (rP.nativeConjugate a).cast (by simp [a,GateApplication.matrix])
  exact ⟨_,hM,hcomm,recipe_productCompression u hu rN rA j q⟩

/-- A supplied strict oblique unary axis and the original nonmonomial
library generate every Hermitian unary matrix through finite actual recipes. -/
theorem oblique_full_unary_generation {G : GateLibrary} {s : ℕ} {S : QubitMatrix s}
    (hm : ¬ SatisfiesMonomialCondition G) (u : Coordinates) (hu : normSq u=1)
    (hz : 0 < |u.z|) (hzt : |u.z| < 1)
    (rN : SeededControlRecipe G S (unaryQubitMatrix (axis u)))
    (C : QubitMatrix 1) (hC : C.conjTranspose=C) :
    Nonempty (SeededControlRecipe G S C) := by
  obtain ⟨M,hM,hcomm,⟨rM⟩⟩ := oblique_noncommuting_unary_recipe hm u hu hz hzt rN
  have hNH : (unaryQubitMatrix (axis u)).conjTranspose=unaryQubitMatrix (axis u) :=
    NonscalarControlActivation.unaryQubitMatrix_hermitian (matrix_hermitian 0 u)
  have hMH := NonscalarControlActivation.unaryQubitMatrix_hermitian hM
  have hQ : unaryQubitMatrix (axis u)*unaryQubitMatrix M ≠
      unaryQubitMatrix M*unaryQubitMatrix (axis u) := by
    intro h
    apply hcomm
    apply unaryMatrixEquiv.injective
    change unaryMatrixEquiv (axis u*M) = unaryMatrixEquiv (M*axis u)
    rw [map_mul,map_mul]
    exact h
  exact ⟨rN.noncommuting_unary_generate hNH hMH hQ rM C hC⟩

end
end AdditiveDichotomyRebuild.ObliqueUnaryControlClassification
