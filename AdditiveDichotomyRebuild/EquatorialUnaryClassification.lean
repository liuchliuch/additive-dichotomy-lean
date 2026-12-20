import AdditiveDichotomyRebuild.EquatorialUnaryControlClosure
import AdditiveDichotomyRebuild.FullUnaryHoppingAssembly

/-! Arbitrary equatorial unary axes in the original native library.
The diagonal analysis frame and the axis may have arbitrary complex
entries. Normalized matrices are never packaged as a new GateLibrary. -/
namespace AdditiveDichotomyRebuild.EquatorialUnaryClassification
open GateSemantics CommonUnaryFrame GlobalCommonDiagonal TensorFrameReflection
open OneSitePauliAlgebra hiding UnaryMatrix
open HomogeneousPowerActivation UnaryAxisTensorAlgebra UnaryAxisDiagonalNormalizer
open EquatorialYExtraction EquatorialYCoordinates
open TransverseControlReduction
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- A common diagonal coordinate change sends every unit equatorial axis
to Y, preserves computational rays, and is independent of all gate entries. -/
theorem equatorial_diagonal_frame_Y {P : UnaryMatrix} (hP : IsEquatorialAxis P) :
    ∃ V : UnaryFrame, IsDiagonalFrame V ∧ unaryConj V P = pauliY := by
  obtain ⟨V,hV,hVP⟩ := equatorial_diagonal_frame hP
  have hY : IsDiagonalFrame phaseToY := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [phaseToY,phaseFrame,phaseCorrection]
  refine ⟨composeFrame V phaseToY,?_,?_⟩
  · intro i j hij
    change (V.matrix * phaseToY.matrix) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hik : i = k
    · subst k
      rw [hY i j hij,mul_zero]
    · rw [hV i k hik,zero_mul]
  · rw [unaryConj_compose,hVP,phaseToY_X]

theorem inFrame_unaryQubitMatrix (V : UnaryFrame) (P : UnaryMatrix) :
    inFrame V (unaryQubitMatrix P) = unaryQubitMatrix (unaryConj V P) := by
  have ht (Q : UnaryMatrix) : unaryQubitMatrix Q =
      PortTensorFactorization.tensorFactors (fun _ : Fin 1 => Q) := by
    ext y x
    simp [unaryQubitMatrix,PortTensorFactorization.tensorFactors]
  rw [ht,inFrame_tensorFactors,←ht]

theorem framed_native_outside_Y (G : GateLibrary) (hm : ¬ SatisfiesMonomialCondition G)
    (V : UnaryFrame) :
    ∃ (g : Fin G.size) (i : Fin (G.arity g)),
      inFrame V (G.matrix g) * siteOperator i pauliY *
        (inFrame V (G.matrix g)).conjTranspose ∉ axisTensorAlgebra pauliY (G.arity g) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨W,hW⟩ := family_forward_axisTensorAlgebra_monomial
    (fun g => inFrame V (G.matrix g))
    (fun g => inFrame_isUnitary V (G.unitary g)) pauliY_isUnaryAxis h
  apply hm
  refine ⟨composeFrame V W,?_⟩
  intro g
  simpa only [inFrame_compose] using hW g

theorem conjugated_siteY_hermitian {n : ℕ} (U : QubitMatrix n) (i : Fin n) :
    (U * siteOperator i pauliY * U.conjTranspose).conjTranspose =
      U * siteOperator i pauliY * U.conjTranspose := by
  have hs : (siteOperator i pauliY).conjTranspose = siteOperator i pauliY := by
    simp only [siteOperator,PortTensorFactorization.tensorFactors_conjTranspose]
    congr 1
    funext j
    dsimp [siteFactors]
    split_ifs
    · exact pauliY_isUnaryAxis.1
    · simp
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hs,mul_assoc]

theorem unary_X_Y_noncommute : unaryQubitMatrix pauliX * unaryQubitMatrix pauliY ≠
    unaryQubitMatrix pauliY * unaryQubitMatrix pauliX := by
  intro h
  change NoncommutingUnaryNativeControl.unaryMatrixEquiv pauliX *
    NoncommutingUnaryNativeControl.unaryMatrixEquiv pauliY =
    NoncommutingUnaryNativeControl.unaryMatrixEquiv pauliY *
    NoncommutingUnaryNativeControl.unaryMatrixEquiv pauliX at h
  rw [←map_mul,←map_mul] at h
  have he := NoncommutingUnaryNativeControl.unaryMatrixEquiv.injective h
  have hh := congrArg (fun M : UnaryMatrix => (M 0 0).im) he
  norm_num [DualRailHopping.XY,DualRailHopping.YX,pauliZ] at hh

/-- The arbitrary equatorial unary-control branch, using only the original
library and its original initial seeded control. The closure assumptions
are all discharged by actual finite matrix recipes. -/
theorem from_equatorial_control_full_unary_or_hopping {G : GateLibrary} {s : ℕ}
    {S : QubitMatrix s} (hm : ¬ SatisfiesMonomialCondition G)
    (P : UnaryMatrix) (hP : IsEquatorialAxis P)
    (rP : SeededControlRecipe G S (unaryQubitMatrix P)) :
    (∀ C : QubitMatrix 1, C.conjTranspose = C → Nonempty (SeededControlRecipe G S C)) ∨
      Nonempty (SeededControlRecipe G S DualRailHopping.hopping) := by
  obtain ⟨V,hV,hVP⟩ := equatorial_diagonal_frame_Y hP
  let C := frameRecipe_controlClosure G S V hV
  have hnorm : inFrame V (unaryQubitMatrix P) = unaryQubitMatrix pauliY := by
    rw [inFrame_unaryQubitMatrix,hVP]
  have hY : FrameRecipe G S V (unaryQubitMatrix pauliY) := by
    refine ⟨rP.cast ?_⟩
    rw [←hnorm,inFrame_adjoint_inverse]
  obtain ⟨g,i,ho⟩ := framed_native_outside_Y G hm V
  let a : GateApplication G (G.arity g) := ⟨g,Function.Embedding.refl _⟩
  have ha : a.matrix = G.matrix g := by simp [a,GateApplication.matrix]
  have hsite : FrameRecipe G S V (siteOperator i pauliY) := by
    rw [siteOperator_eq_place]
    exact C.place _ hY
  have hA := frameRecipe_nativeConjugate V a hsite
  rw [ha] at hA
  rcases EquatorialUnaryControlClosure.outside_Y_unaryX_or_hopping C hY _
    (conjugated_siteY_hermitian _ i) ho hA with hX | hD
  · obtain ⟨rX⟩ := hX
    obtain ⟨rY⟩ := hY
    have hXH : (inFrame (adjointFrame V) (unaryQubitMatrix pauliX)).conjTranspose =
        inFrame (adjointFrame V) (unaryQubitMatrix pauliX) :=
      EquatorialYCoordinates.inFrame_hermitian _
        (congrArg unaryQubitMatrix HomogeneousPowerActivation.pauliX_isUnaryAxis.1)
    have hYH : (inFrame (adjointFrame V) (unaryQubitMatrix pauliY)).conjTranspose =
        inFrame (adjointFrame V) (unaryQubitMatrix pauliY) :=
      EquatorialYCoordinates.inFrame_hermitian _ (congrArg unaryQubitMatrix pauliY_isUnaryAxis.1)
    have hcomm : inFrame (adjointFrame V) (unaryQubitMatrix pauliX) *
        inFrame (adjointFrame V) (unaryQubitMatrix pauliY) ≠
        inFrame (adjointFrame V) (unaryQubitMatrix pauliY) *
        inFrame (adjointFrame V) (unaryQubitMatrix pauliX) := by
      intro he
      have hh := congrArg (inFrame V) he
      rw [GlobalCommonDiagonal.inFrame_mul,GlobalCommonDiagonal.inFrame_mul,
        inFrame_inverse_adjoint,inFrame_inverse_adjoint] at hh
      exact unary_X_Y_noncommute hh
    left
    intro M hM
    exact ⟨SeededControlRecipe.noncommuting_unary_generate hXH hYH hcomm rX rY M hM⟩
  · obtain ⟨rD⟩ := hD
    exact Or.inr ⟨rD.cast (inFrame_hopping (adjointFrame_diagonal hV))⟩

/-- The equatorial case reaches the actual structural-or-hopping endpoint;
the full-unary branch is discharged by the native nonlocal Pauli argument. -/
theorem from_equatorial_control_product_or_hopping {G : GateLibrary} {s : ℕ}
    {S : QubitMatrix s} (hm : ¬ SatisfiesMonomialCondition G)
    (P : UnaryMatrix) (hP : IsEquatorialAxis P)
    (rP : SeededControlRecipe G S (unaryQubitMatrix P)) :
    SatisfiesProductCondition G ∨ Nonempty (SeededControlRecipe G S DualRailHopping.hopping) := by
  rcases from_equatorial_control_full_unary_or_hopping hm P hP rP with hU | hD
  · exact FullUnaryHoppingAssembly.full_unary_product_or_hopping G hU
  · exact Or.inr hD

end
end AdditiveDichotomyRebuild.EquatorialUnaryClassification
