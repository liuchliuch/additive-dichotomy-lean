import AdditiveDichotomyRebuild.NativeParityNativeZConjugates
import AdditiveDichotomyRebuild.ProductProjectorTomography

/-! If one unary frame diagonalizes the native Z-conjugate family,
including the physical Z itself, the original gates are computationally monomial. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics TensorFrameReflection MonomialCircuitEstimator GlobalCommonDiagonal
open OneSiteOverlapRigidity UnaryAxisDiagonalNormalizer
open ProductProjectorTomography CommonUnaryFrame

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem place_diagonal {k n : ℕ} (p : Placement k n) {A : QubitMatrix k}
    (ha : IsDiagonal A) : IsDiagonal (place p A) := by
  classical
  intro y x h
  by_cases hp : AgreeOff p y x
  · have hr : restrict p y ≠ restrict p x := fun he => h (eq_of_restrict_eq_of_agreeOff he hp)
    simp only [place,ite_eq_left hp,ha _ _ hr]
  · simp only [place,ite_eq_right hp]

private theorem diagonal_commutation {n : ℕ} {A B : QubitMatrix n}
    (hA : IsDiagonal A) (hB : IsDiagonal B) : A * B = B * A := by
  classical
  have diag {T : QubitMatrix n} (hT : IsDiagonal T) : Matrix.diagonal (Matrix.diag T) = T := by
    ext y x
    by_cases he : y = x
    · subst x
      simp
    · simp [he,hT _ _ he]
  conv_lhs => rw [← diag hA,← diag hB,Matrix.diagonal_mul_diagonal]
  conv_rhs => rw [← diag hA,← diag hB,Matrix.diagonal_mul_diagonal]
  congr 1
  funext y
  exact mul_comm _ _

private theorem zPauli_eq_place_single {n : ℕ} (j : Fin n) :
    zPauli j = place (singlePort j) (zPauli (0 : Fin 1)) := by
  rw [← siteOperator_pauliZ j,← siteOperator_pauliZ (0 : Fin 1),
    siteOperator_eq_place,siteOperator_eq_place,← place_trans]
  rfl

/-- The diagonal alternative is computational monomiality of the literal
library. The frame used to detect diagonality can be eliminated. -/
theorem nativeZ_diagonal_implies_computational_monomial (G : GateLibrary)
    (h : HasCommonDiagonalFrame (nativeZWidth G) (nativeZMatrix G)) :
    ∀ a, IsMonomialUnitary (G.matrix a) := by
  obtain ⟨V,hV⟩ := h
  intro a
  apply monomial_of_forward_z_diagonal (G.unitary a)
  intro i
  apply diagonal_of_commutes_zPauli
  intro j
  have hZ : IsDiagonal (inFrame V (zPauli j)) := by
    rw [zPauli_eq_place_single j,inFrame_place]
    exact place_diagonal _ (hV none)
  have hT : IsDiagonal (inFrame V (G.matrix a * zPauli i * (G.matrix a).conjTranspose)) :=
    hV (some ⟨a,i⟩)
  apply inFrame_injective V (G.arity a)
  rw [GlobalCommonDiagonal.inFrame_mul V _ (zPauli j), GlobalCommonDiagonal.inFrame_mul V (zPauli j) _]
  exact diagonal_commutation hT hZ

/-- Outside the monomial class, the first native reconstruction
necessarily gives the common signed Pauli frame. -/
theorem nativeZ_pauli_frame_of_not_monomial (G : GateLibrary)
    (hm : ¬ SatisfiesMonomialCondition G)
    (h : HasCommonDiagonalFrame (nativeZWidth G) (nativeZMatrix G) ∨
      HasCommonSignedPauliTensorFrame (nativeZWidth G) (nativeZMatrix G)) :
    HasCommonSignedPauliTensorFrame (nativeZWidth G) (nativeZMatrix G) := by
  rcases h with hd | hp
  · exact (hm ⟨identityFrame,fun a => by
      simpa only [inFrame_identity] using nativeZ_diagonal_implies_computational_monomial G hd a⟩).elim
  · exact hp

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
