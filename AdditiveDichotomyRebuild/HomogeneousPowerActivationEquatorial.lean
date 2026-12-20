import AdditiveDichotomyRebuild.HomogeneousPowerActivationDiagonalFrame
import AdditiveDichotomyRebuild.GenericPlacementFrame

/-! Arbitrary unit equatorial homogeneous powers activate in the original
native library. Coordinate frames need not have algebraic entries: the
transformed matrices are used directly, never packaged as a GateLibrary. -/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics CommonUnaryFrame TensorFrameReflection ComputationalSlicing
open GlobalCommonDiagonal UnaryAxisTensorAlgebra UnaryAxisDiagonalNormalizer
open PauliNormalForm
open OneSitePauliAlgebra hiding UnaryMatrix
noncomputable section

/-- Availability in normalized coordinates means a real finite recipe for
the inverse-transformed matrix in the original native library. -/
def FrameRecipe (G : GateLibrary) {s : ℕ} (S : QubitMatrix s) (V : UnaryFrame)
    {n : ℕ} (A : QubitMatrix n) : Prop :=
  Nonempty (SeededControlRecipe G S (inFrame (adjointFrame V) A))

theorem frameRecipe_controlClosure (G : GateLibrary) {s : ℕ} (S : QubitMatrix s)
    (V : UnaryFrame) (hV : IsDiagonalFrame V) :
    MatrixControlClosure (FrameRecipe G S V) where
  add hA hB := by
    obtain ⟨rA⟩ := hA
    obtain ⟨rB⟩ := hB
    exact ⟨(rA.add rB).cast (inFrame_add _ _ _).symm⟩
  scale c hA := by
    obtain ⟨rA⟩ := hA
    exact ⟨(rA.scale c).cast (inFrame_smul _ _ _).symm⟩
  bracket hA hB := by
    obtain ⟨rA⟩ := hA
    obtain ⟨rB⟩ := hB
    exact ⟨(rA.bracket rB).cast (inFrame_bracket _ _ _).symm⟩
  place := by
    intro k n p A hA
    obtain ⟨rA⟩ := hA
    exact ⟨(rA.place p).cast (MonomialCircuitEstimator.inFrame_place _ _ _).symm⟩
  orderedCompress := by
    intro k n p z A hA
    obtain ⟨rA⟩ := hA
    exact ⟨(rA.orderedCompress p z).cast
      (inFrame_orderedCompression (adjointFrame_diagonal hV) p z _).symm⟩

/-- The only native action is the actual original gate application. -/
theorem frameRecipe_nativeConjugate {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s}
    (V : UnaryFrame) (a : GateApplication G n) {A : QubitMatrix n}
    (hA : FrameRecipe G S V A) :
    FrameRecipe G S V
      (inFrame V a.matrix * A * (inFrame V a.matrix).conjTranspose) := by
  obtain ⟨rA⟩ := hA
  refine ⟨(rA.nativeConjugate a).cast ?_⟩
  rw [GlobalCommonDiagonal.inFrame_mul, GlobalCommonDiagonal.inFrame_mul,
    ← OneAxisNormalizerMonomial.inFrame_conjTranspose,
    inFrame_adjoint_inverse, inFrame_adjoint_inverse]

theorem framed_native_outside_X (G : GateLibrary) (hnonmono : ¬ SatisfiesMonomialCondition G)
    (V : UnaryFrame) :
    ∃ (g : Fin G.size) (i : Fin (G.arity g)),
      inFrame V (G.matrix g) * siteOperator i pauliX *
        (inFrame V (G.matrix g)).conjTranspose ∉ axisTensorAlgebra pauliX (G.arity g) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨W,hW⟩ := family_forward_axisTensorAlgebra_monomial
    (fun g => inFrame V (G.matrix g))
    (fun g => inFrame_isUnitary V (G.unitary g)) pauliX_isUnaryAxis h
  apply hnonmono
  refine ⟨composeFrame V W, ?_⟩
  intro g
  simpa only [inFrame_compose] using hW g

theorem conjugated_siteX_hermitian {n : ℕ} (U : QubitMatrix n) (i : Fin n) :
    (U * siteOperator i pauliX * U.conjTranspose).conjTranspose =
      U * siteOperator i pauliX * U.conjTranspose := by
  have hs : (siteOperator i pauliX).conjTranspose = siteOperator i pauliX := by
    simp only [siteOperator, PortTensorFactorization.tensorFactors_conjTranspose]
    congr 1
    funext j
    dsimp [siteFactors]
    split_ifs
    · exact pauliX_isUnaryAxis.1
    · simp
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hs, mul_assoc]

theorem frameRecipe_native_X_padded {G : GateLibrary} {s m : ℕ} {S : QubitMatrix s}
    (V : UnaryFrame) (hV : IsDiagonalFrame V) (hm : 2 ≤ m)
    (hpow : FrameRecipe G S V (xPower m)) (g : Fin G.size) (i : Fin (G.arity g)) :
    FrameRecipe G S V (blockTensor
      (inFrame V (G.matrix g) * siteOperator i pauliX *
        (inFrame V (G.matrix g)).conjTranspose) (xPower (m-1))) := by
  let C := frameRecipe_controlClosure G S V hV
  obtain ⟨p,hp⟩ := freshPower_place_of_ge_two i hm
  have hQ : FrameRecipe G S V (blockTensor (siteOperator i pauliX) (xPower (m-1))) :=
    hp ▸ C.place p hpow
  let a : GateApplication G (G.arity g+(m-1)) :=
    ⟨g,originalBlockPlacement (G.arity g) (m-1)⟩
  have h := frameRecipe_nativeConjugate V a hQ
  have ha : inFrame V a.matrix =
      place (originalBlockPlacement (G.arity g) (m-1)) (inFrame V (G.matrix g)) :=
    MonomialCircuitEstimator.inFrame_place V _ _
  rw [ha, originalBlock_conjugation] at h
  exact h

/-- Every operation in the shared recipe syntax preserves actual Hermiticity. -/
theorem seeded_recipe_hermitian {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s}
    (hS : S.conjTranspose=S) {A : QubitMatrix n} (r : SeededControlRecipe G S A) :
    A.conjTranspose=A := by
  induction r with
  | seed => exact hS
  | identity n => simp
  | add r q hr hq => simp [Matrix.conjTranspose_add,hr,hq]
  | scale c r hr => simp [Matrix.conjTranspose_smul,hr]
  | bracket r q hr hq => exact TransverseControlReduction.hermitianBracket_hermitian hr hq
  | place p r hr => rw [place_conjTranspose,hr]
  | nativeConjugate a r hr =>
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hr,mul_assoc]
  | compress t z r hr => exact computationalSlice_hermitian hr t z
  | orderedCompress p z r hr => simp only [orderedCompression,Matrix.conjTranspose_submatrix,hr]

theorem frameRecipe_endpoint {G : GateLibrary} {s : ℕ} {S : QubitMatrix s}
    (hS : S.conjTranspose=S) (V : UnaryFrame) (hV : IsDiagonalFrame V)
    (h : MatrixActivationEndpoint (FrameRecipe G S V)) : SeededUnaryOrHopping G S := by
  rcases h with ⟨A,hA,⟨rA⟩⟩ | ⟨rD⟩
  · left
    refine ⟨inFrame (adjointFrame V) A,seeded_recipe_hermitian hS rA,?_,⟨rA⟩⟩
    rintro ⟨c,hc⟩
    apply hA
    have he := congrArg (inFrame V) hc
    rw [inFrame_inverse_adjoint,inFrame_smul,MonomialCircuitEstimator.inFrame_one] at he
    exact ⟨c,he⟩
  · right
    exact ⟨rD.some.cast (inFrame_hopping (adjointFrame_diagonal hV))⟩

/-- Full arbitrary-equatorial matrix activation in the original native
library. There is no algebraicity premise on P or on the coordinate frame. -/
theorem homogeneous_equatorial_power_activation (G : GateLibrary) {m : ℕ} (hm : 2 ≤ m)
    (P : UnaryMatrix) (hP : TransverseControlReduction.IsEquatorialAxis P)
    (hnonmono : ¬ SatisfiesMonomialCondition G) :
    SeededUnaryOrHopping G (tensorPower P m) := by
  obtain ⟨V,hV,hVP⟩ := equatorial_diagonal_frame hP
  let C := frameRecipe_controlClosure G (tensorPower P m) V hV
  have hnorm : inFrame V (tensorPower P m) = xPower m := by
    change inFrame V (PortTensorFactorization.tensorFactors (fun _ : Fin m => P)) = _
    rw [inFrame_tensorFactors]
    simp only [hVP]
    rfl
  have hpow : FrameRecipe G (tensorPower P m) V (xPower m) := by
    refine ⟨SeededControlRecipe.seed.cast ?_⟩
    rw [← hnorm,inFrame_adjoint_inverse]
  obtain ⟨g,i,hi⟩ := framed_native_outside_X G hnonmono V
  let A := inFrame V (G.matrix g) * siteOperator i pauliX * (inFrame V (G.matrix g)).conjTranspose
  have hA := frameRecipe_native_X_padded V hV hm hpow g i
  have hH : (blockTensor A (xPower (m-1))).conjTranspose = blockTensor A (xPower (m-1)) :=
    blockTensor_xPower_hermitian A (conjugated_siteX_hermitian _ i) (m-1)
  have ho := outside_X_algebra_blockTensor_xPower A hi (m-1)
  have he := C.activation_of_outside_X_algebra hm hpow (blockTensor A (xPower (m-1))) hH ho hA
  have hS : (tensorPower P m).conjTranspose=tensorPower P m := by
    rw [← tensorPower_conjTranspose,hP.1.1]
  exact frameRecipe_endpoint hS V hV he

theorem homogeneous_equatorial_power_alternatives (G : GateLibrary) {m : ℕ} (hm : 2 ≤ m)
    (P : UnaryMatrix) (hP : TransverseControlReduction.IsEquatorialAxis P) :
    SatisfiesMonomialCondition G ∨ SeededUnaryOrHopping G (tensorPower P m) := by
  classical
  by_cases h : SatisfiesMonomialCondition G
  · exact Or.inl h
  · exact Or.inr (homogeneous_equatorial_power_activation G hm P hP h)

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
