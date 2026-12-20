import AdditiveDichotomyRebuild.NativeTetrahedralBinaryGroup

/-! Both admissible unary factors are Clifford and normalize the actual
determinant-one tetrahedral lifts. The Hadamard swaps the Pauli lifts;
it sends the third-turn lift to the Y-conjugate of its inverse. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics UnarySymmetryGroups MainDichotomySpecification
open CommonUnaryFrame StandardUnaryFlow StandardQuantumGateInverse NativeLocalFrameDescent
open GlobalCommonDiagonal (unaryQubitMatrix)
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

def tetrahedralHadamard : U2 := ofFrame ⟨unaryH,unaryH_isUnitary⟩

private theorem hadamard_inv : tetrahedralHadamard⁻¹ = tetrahedralHadamard := by
  apply U2.ext
  rw [matrix_inv]
  exact unaryH_adjoint

private theorem conjugate_halfTurn_X :
    tetrahedralHadamard * tetrahedralHalfTurn 1 * tetrahedralHadamard⁻¹ = tetrahedralHalfTurn 3 := by
  apply U2.ext
  change unaryH * (Complex.I • pauliX) * unaryH.conjTranspose = Complex.I • pauliZ
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (fun M : UnaryMatrix => Complex.I • M) hadamard_pauliX

private theorem conjugate_halfTurn_Z :
    tetrahedralHadamard * tetrahedralHalfTurn 3 * tetrahedralHadamard⁻¹ = tetrahedralHalfTurn 1 := by
  apply U2.ext
  change unaryH * (Complex.I • pauliZ) * unaryH.conjTranspose = Complex.I • pauliX
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (fun M : UnaryMatrix => Complex.I • M) hadamard_pauliZ

private def YLift : U2 := tetrahedralHalfTurn 3 * tetrahedralHalfTurn 1

private theorem YLift_matrix : matrix YLift = (-Complex.I) • pauliY := by
  change (Complex.I • pauliZ) * (Complex.I • pauliX) = (-Complex.I) • pauliY
  have hz : pauliZ * pauliX = Complex.I • pauliY := OddYLieGeneration.unary_product 3 1
  rw [Matrix.smul_mul, Matrix.mul_smul, hz, smul_smul, smul_smul, Complex.I_mul_I]
  simp

private def reflectedRotation : UnaryMatrix :=
  (1 / 2 : ℂ) • (1 - Complex.I • (pauliZ + (-pauliY) + pauliX))

private theorem conjHadamard_rotation : unaryAd unaryH rotation = reflectedRotation := by
  let V : UnaryFrame := ⟨unaryH,unaryH_isUnitary⟩
  have he (A : UnaryMatrix) : unaryAd unaryH A = unaryConj V A := by
    change unaryH * A * unaryH.conjTranspose = unaryH.conjTranspose * A * unaryH
    rw [unaryH_adjoint]
  have hX : unaryConj V pauliX = pauliZ := (he pauliX).symm.trans hadamard_pauliX
  have hY : unaryConj V pauliY = -pauliY := (he pauliY).symm.trans hadamard_pauliY
  have hZ : unaryConj V pauliZ = pauliX := (he pauliZ).symm.trans hadamard_pauliZ
  have hsub (A B : UnaryMatrix) : unaryConj V (A-B) = unaryConj V A - unaryConj V B := by
    simp only [unaryConj, Matrix.mul_sub, Matrix.sub_mul]
  rw [he, rotation, reflectedRotation, unaryConj_smul, hsub, unaryConj_one, unaryConj_smul,
    unaryConj_add, unaryConj_add, hX, hY, hZ]

private theorem conjY_rotation_adjoint :
    matrix YLift * rotation.conjTranspose * (matrix YLift).conjTranspose = reflectedRotation := by
  rw [YLift_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [rotation, reflectedRotation, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_two,
      Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]

private theorem conjugate_thirdTurn :
    tetrahedralHadamard * tetrahedralThirdTurn * tetrahedralHadamard⁻¹ =
      YLift * tetrahedralThirdTurn⁻¹ * YLift⁻¹ := by
  apply U2.ext
  simp only [matrix_mul, matrix_inv]
  change unaryAd unaryH rotation = matrix YLift * rotation.conjTranspose * (matrix YLift).conjTranspose
  exact conjHadamard_rotation.trans conjY_rotation_adjoint.symm

theorem hadamard_mem_binaryTetrahedral_normalizer :
    tetrahedralHadamard ∈ Subgroup.normalizer (binaryTetrahedralGroup : Set U2) := by
  let T := binaryTetrahedralGroup
  let F := (MulAut.conj tetrahedralHadamard).toMonoidHom
  have hx : tetrahedralHalfTurn 1 ∈ T :=
    Subgroup.subset_closure (by simp [binaryTetrahedralGenerators])
  have hz : tetrahedralHalfTurn 3 ∈ T :=
    Subgroup.subset_closure (by simp [binaryTetrahedralGenerators])
  have hr : tetrahedralThirdTurn ∈ T :=
    Subgroup.subset_closure (by simp [binaryTetrahedralGenerators])
  have hy : YLift ∈ T := T.mul_mem hz hx
  have hMap : T ≤ T.comap F := by
    apply (Subgroup.closure_le _).mpr
    intro u hu
    simp only [binaryTetrahedralGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    change tetrahedralHadamard * u * tetrahedralHadamard⁻¹ ∈ T
    rcases hu with rfl | rfl | rfl
    · rwa [conjugate_halfTurn_X]
    · rwa [conjugate_halfTurn_Z]
    · rw [conjugate_thirdTurn]
      exact T.mul_mem (T.mul_mem hy (T.inv_mem hr)) (T.inv_mem hy)
  apply Subgroup.mem_normalizer_iff.mpr
  intro u
  change u ∈ T ↔ F u ∈ T
  refine ⟨fun h => hMap h, ?_⟩
  intro h
  have he : F (F u) = u := by
    change tetrahedralHadamard * (tetrahedralHadamard * u * tetrahedralHadamard⁻¹) *
      tetrahedralHadamard⁻¹ = u
    calc
      _ = tetrahedralHadamard * (tetrahedralHadamard⁻¹ * u * tetrahedralHadamard) *
          tetrahedralHadamard⁻¹ := by rw [hadamard_inv]
      _ = u := by group
  have h' := hMap h
  change F (F u) ∈ T at h'
  simpa only [he] using h'

theorem unaryHadamard_clifford : UnaryClifford unaryH := by
  have h : unaryQubitMatrix unaryH = hadamardTensor 1 := by
    ext y x
    simp [unaryQubitMatrix, hadamardTensor, tensorPower]
  unfold UnaryClifford
  rw [h]
  exact hadamardTensor_clifford 1

theorem allowed_unary_factor {V : UnaryMatrix} (hV : V = 1 ∨ V = unaryH) :
    UnaryClifford V ∧ ∃ u : U2, matrix u = V ∧
      u ∈ Subgroup.normalizer (binaryTetrahedralGroup : Set U2) := by
  rcases hV with rfl | rfl
  · exact ⟨unaryClifford_one, 1, matrix_one, Subgroup.one_mem _⟩
  · exact ⟨unaryHadamard_clifford, tetrahedralHadamard, rfl,
      hadamard_mem_binaryTetrahedral_normalizer⟩

/-- Exact normalizer of the tetrahedral local algebra net. Its unary
factor normalizes the actual binary lift and hence its projective image. -/
theorem tetrahedral_net_normalizer {n k : ℕ} (hk : k < n) (hthree : 3 ≤ k)
    (p : Placement 3 n) (C : (QubitMatrix n)ˣ) (hU : IsUnitary (C : QubitMatrix n))
    (hblocks : ∀ J : Finset (Fin n), J.card = k → Normalizes C (localFixed J)) :
    ∃ V : UnaryMatrix, (V = 1 ∨ V = unaryH) ∧ IsUnitary V ∧ UnaryClifford V ∧
      (∃ u : U2, matrix u = V ∧ u ∈ Subgroup.normalizer (binaryTetrahedralGroup : Set U2)) ∧
      ∃ D : QubitMatrix n, IsUnitary D ∧ (C : QubitMatrix n) = tensorPower V n * D ∧
        D ∈ Submodule.span ℂ (Set.range (collectiveTetrahedral n)) := by
  obtain ⟨V,hchoice,hV,D,hD,hC,hSpan⟩ := tetrahedral_net_normalizer_span hk hthree p C hU hblocks
  obtain ⟨hVCl,hVNorm⟩ := allowed_unary_factor hchoice
  exact ⟨V,hchoice,hV,hVCl,hVNorm,D,hD,hC,hSpan⟩

end
end AdditiveDichotomyRebuild.NativeTetrahedral
