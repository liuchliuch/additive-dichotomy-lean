import AdditiveDichotomyRebuild.EquatorialYHopping
import AdditiveDichotomyRebuild.HomogeneousPowerActivationEquatorial

/-! The equatorial unary extraction depends only on actual finite matrix
operations. Its source matrix and every nonzero component are internal;
there is no native-library or target-oracle field in this closure argument. -/
namespace AdditiveDichotomyRebuild.EquatorialUnaryControlClosure
open GateSemantics CommonUnaryFrame GlobalCommonDiagonal
open OneSitePauliAlgebra hiding UnaryMatrix
open HomogeneousPowerActivation EquatorialYExtraction EquatorialYTerminal
open EquatorialYHopping EquatorialYCoordinates
open UnaryAxisTensorAlgebra
open TransverseControlReduction
open NativeTransversePlacementCoordinates NativeTransversePolynomialSoundness
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {R : {n : ℕ} → QubitMatrix n → Prop} (C : MatrixControlClosure R)

include C

theorem siteY (hY : R (unaryQubitMatrix pauliY)) {n : ℕ} (i : Fin n) :
    R (siteOperator i pauliY) := by
  rw [siteOperator_eq_place]
  exact C.place _ hY

theorem phaseProject (hY : R (unaryQubitMatrix pauliY)) {n : ℕ} {A : QubitMatrix n}
    (hA : R (inFrame phaseToY A)) (i : Fin n) (k : Fin 3) :
    R (inFrame phaseToY (wireProject i k A)) := by
  have hI : R (wireProjectI i (inFrame phaseToY A)) := by
    rw [wireProjectI_eq_pins]
    simpa using C.scale (1/2) (C.add (C.wirePin hA i 0) (C.wirePin hA i 1))
  have hAd := C.involutionConjugate hA (siteY C hY i) (EquatorialYRecipes.siteY_square i)
  fin_cases k
  · change R (inFrame phaseToY (wireProjectI i A))
    simpa only [EquatorialYCoordinates.inFrame_phase_wireProjectI] using hI
  · change R (inFrame phaseToY ((1/2 : ℂ) • (A + wireAdX i A) - wireProjectI i A))
    rw [EquatorialYCoordinates.inFrame_sub, inFrame_smul, EquatorialYCoordinates.inFrame_add,
      EquatorialYRecipes.phase_wireAdX, inFrame_phase_wireProjectI]
    simpa using C.sub (C.scale (1/2) (C.add hA hAd)) hI
  · change R (inFrame phaseToY ((1/2 : ℂ) • (A - wireAdX i A)))
    rw [inFrame_smul, EquatorialYCoordinates.inFrame_sub, EquatorialYRecipes.phase_wireAdX]
    simpa using C.scale (1/2) (C.sub hA hAd)

theorem phaseProjectWires (hY : R (unaryQubitMatrix pauliY)) {n : ℕ} {A : QubitMatrix n}
    (hA : R (inFrame phaseToY A)) (is : List (Fin n)) (k : Fin n → Fin 3) :
    R (inFrame phaseToY (projectWires is k A)) := by
  induction is with
  | nil => exact hA
  | cons i is ih => exact phaseProject C hY ih i (k i)

theorem phaseSliceChain (hY : R (unaryQubitMatrix pauliY)) {n : ℕ} {A B : QubitMatrix n}
    (chain : WireSliceChain A B) (hA : R (inFrame phaseToY A)) :
    R (inFrame phaseToY B) := by
  induction chain with
  | refl A => exact hA
  | y i A chain ih =>
    apply ih
    rw [inFrame_phase_wireSliceY]
    simpa using C.scale (1/2) (C.wirePin (C.bracket hA (siteY C hY i)) i 0)
  | z i A chain ih =>
    apply ih
    rw [inFrame_phase_wireSliceZ]
    simpa using C.scale (1/2) (C.sub (C.wirePin hA i 0) (C.wirePin hA i 1))

theorem pattern_extractX (hY : R (unaryQubitMatrix pauliY)) {n : ℕ}
    (q : Fin n → Fin 3) (j : Fin n) (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hA : R (yPatternTensor q j (xzAxis a b))) : R (yPatternTensor q j pauliX) := by
  have hs : a^2+b^2 ≠ 0 := by
    rcases hab with ha | hb
    · nlinarith [sq_nonneg b, sq_pos_of_ne_zero ha]
    · nlinarith [sq_nonneg a, sq_pos_of_ne_zero hb]
  have hsC : ((a^2+b^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  have h := C.scale (a^2+b^2)⁻¹
    (C.sub (C.scale a hA) (C.scale (b/2) (C.bracket (siteY C hY j) hA)))
  rw [pattern_xz_extraction, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hsC, one_smul] at h
  exact h

/-- Support selection and every intermediate nonzero slice are obtained
from the actual matrix outside the Y tensor algebra. -/
theorem outside_Y_extracts_X_Y_tensor (hY : R (unaryQubitMatrix pauliY))
    {n : ℕ} (A : QubitMatrix n) (hH : A.conjTranspose = A)
    (ho : A ∉ axisTensorAlgebra pauliY n) (hA : R A) : ∃ t, R (xYTensor t) := by
  have hout : inFrame phaseToX A ∉ axisTensorAlgebra pauliX n := by
    intro h
    have he := EquatorialYExtraction.inFrame_axisTensorAlgebra phaseToY phaseToY_X h
    rw [inFrame_phase_inverse] at he
    exact ho he
  obtain ⟨k,hk,j,hj⟩ := outside_X_algebra_has_nonzero_YZ_component _ hout
  have hHk := pauliComponent_hermitian (inFrame phaseToX A)
    (EquatorialYCoordinates.inFrame_hermitian phaseToX hH) k
  obtain ⟨B,q,a,b,chain,_hB,_hBH,_hqj,_hqr,hab,he⟩ :=
    finite_slicing_to_two_words _ k j (pauliComponent_hasWirePattern _ k) hj hHk hk
  have hstart : R (inFrame phaseToY (inFrame phaseToX A)) := by
    simpa only [inFrame_phase_inverse] using hA
  have hP := phaseProjectWires C hY hstart (List.ofFn (fun l : Fin n => l)) k
  change R (inFrame phaseToY (projectAllWires k (inFrame phaseToX A))) at hP
  rw [projectAllWires_eq_pauliComponent] at hP
  have hB := phaseSliceChain C hY chain.some hP
  rw [he,phase_two_words] at hB
  have hX := pattern_extractX C hY q j (-a) b (by simpa using hab) hB
  refine ⟨(axisXSet q j).card, ?_⟩
  rw [← compress_yPatternX q j]
  exact C.orderedCompress _ _ hX

/-- Every operation of the actual transverse recipe is already among the
five physical closure operations; no hopping endpoint is assumed. -/
theorem transverse {m k : ℕ} {A : QubitMatrix m} {B : QubitMatrix k}
    (hA : R A) (r : TransverseMatrixRecipe A B) : R B := by
  induction r with
  | initial => exact hA
  | scale c r ih => exact C.scale c ih
  | exchangeAdd i j r ih =>
    apply C.add ih
    rw [exchangePorts_eq_place]
    exact C.place _ ih
  | @commonTail k B i a r ih =>
    rw [pinTail_coordinates, reindex_hermitianBracket,
      firstOverlap_coordinates, secondOverlap_coordinates,
      SeededControlRecipe.blockCompression_eq_ordered]
    exact C.orderedCompress _ _ (C.bracket (C.place (firstPorts i) ih) (C.place (secondPorts i) ih))
  | @commonHead k B i r ih =>
    rw [pinHeadQubits_coordinates, reindex_hermitianBracket,
      firstTailOverlap_coordinates, secondTailOverlap_coordinates]
    exact C.orderedCompress _ _
      (C.bracket (C.place (firstTailPorts i) ih) (C.place (secondTailPorts i) ih))

/-- The pure finite matrix endpoint for a unary Y control and one actual
Hermitian matrix outside its diagonal tensor algebra. -/
theorem outside_Y_unaryX_or_hopping (hY : R (unaryQubitMatrix pauliY))
    {n : ℕ} (A : QubitMatrix n) (hH : A.conjTranspose = A)
    (ho : A ∉ axisTensorAlgebra pauliY n) (hA : R A) :
    R (unaryQubitMatrix pauliX) ∨ R DualRailHopping.hopping := by
  obtain ⟨t,ht⟩ := outside_Y_extracts_X_Y_tensor C hY A hH ho hA
  by_cases hzero : t = 0
  · subst t
    exact Or.inl (by simpa only [xYTensor_zero] using ht)
  · exact Or.inr (transverse C ht (xYTensor_transverse_hopping t (by omega)))

end
end AdditiveDichotomyRebuild.EquatorialUnaryControlClosure
