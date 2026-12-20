import AdditiveDichotomyRebuild.HomogeneousPowerActivationComponentTerminal
import AdditiveDichotomyRebuild.HomogeneousPowerActivationPairs
import AdditiveDichotomyRebuild.PauliNormalForm

namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation

open GateSemantics OneSitePauliAlgebra GlobalCommonDiagonal UnaryAxisTensorAlgebra
open UnaryAxisDiagonalNormalizer PauliSamplingCoordinates PortTensorFactorization
open TensorMonomialReflection TensorFrameReflection PauliNormalForm
open scoped BigOperators
noncomputable section

/-- An actual matrix-entry functional used only to reflect algebra
membership through a homogeneous X factor. -/
def blockOffdiagonal (n r : ℕ) : QubitMatrix (n + r) →ₗ[ℂ] QubitMatrix n where
  toFun A y x := A (joinBits (y, fun _ => 1)) (joinBits (x, fun _ => 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem blockOffdiagonal_tensorFactors {n r : ℕ}
    (F : Fin (n + r) → GateSemantics.UnaryMatrix) :
    blockOffdiagonal n r (tensorFactors F) =
      (∏ i : Fin r, F (rightIndex i) 1 0) •
        tensorFactors (fun i : Fin n => F (leftIndex i)) := by
  ext y x
  change (∏ i : Fin (n+r), F i (joinBits (y, fun _ => 1) i)
    (joinBits (x, fun _ => 0) i)) = _
  rw [prod_fin_blocks]
  simp [Matrix.smul_apply, tensorFactors, mul_comm]

theorem blockOffdiagonal_X_algebra {n r : ℕ} {A : QubitMatrix (n+r)}
    (hA : A ∈ axisTensorAlgebra pauliX (n+r)) :
    blockOffdiagonal n r A ∈ axisTensorAlgebra pauliX n := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨F, hF, rfl⟩ := hA
    rw [blockOffdiagonal_tensorFactors]
    apply Submodule.smul_mem
    exact tensorFactors_mem_axisTensorAlgebra pauliX _ (fun i => hF (leftIndex i))
  | zero => simp
  | add A B _ _ hA hB =>
    rw [map_add]
    exact Submodule.add_mem _ hA hB
  | smul c A _ hA =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hA

theorem blockOffdiagonal_blockTensor_xPower {n : ℕ} (A : QubitMatrix n) (r : ℕ) :
    blockOffdiagonal n r (blockTensor A (xPower r)) = A := by
  ext y x
  change blockTensor A (xPower r) (joinBits (y, fun _ => 1)) (joinBits (x, fun _ => 0)) = _
  simp [xPower, tensor, pauliX]

theorem outside_X_algebra_blockTensor_xPower {n : ℕ} (A : QubitMatrix n)
    (hA : A ∉ axisTensorAlgebra pauliX n) (r : ℕ) :
    blockTensor A (xPower r) ∉ axisTensorAlgebra pauliX (n+r) := by
  intro h
  apply hA
  simpa only [blockOffdiagonal_blockTensor_xPower] using blockOffdiagonal_X_algebra h

theorem blockTensor_xPower_hermitian {n : ℕ} (A : QubitMatrix n)
    (hA : A.conjTranspose = A) (r : ℕ) :
    (blockTensor A (xPower r)).conjTranspose = blockTensor A (xPower r) := by
  have hx : (xPower r).conjTranspose = xPower r := by
    change (tensor (fun _ : Fin r => pauliX)).conjTranspose = _
    rw [tensor_conjTranspose]
    have hX : pauliX.conjTranspose = pauliX := pauliX_isUnaryAxis.1
    simp only [hX]
    rfl
  ext y x
  have ha := congrArg (fun M : QubitMatrix n => M (leftBlock y) (leftBlock x)) hA
  have hb := congrArg (fun M : QubitMatrix r => M (rightBlock y) (rightBlock x)) hx
  simpa only [Matrix.conjTranspose_apply, blockTensor, star_mul, mul_comm] using
    congrArg₂ (· * ·) ha hb

theorem native_padded_X_has_nonzero_actual_YZ_projection (G : GateLibrary)
    (hm : ¬ SatisfiesMonomialCondition G) (r : ℕ) :
    ∃ (g : Fin G.size) (i : Fin (G.arity g)) (k : Fin (G.arity g + r) → Fin 3),
      let B := projectAllWires k (blockTensor
        (G.matrix g * siteOperator i pauliX * (G.matrix g).conjTranspose) (xPower r))
      B ≠ 0 ∧ B.conjTranspose = B ∧ ∃ j, k j = 2 := by
  obtain ⟨g, i, hi⟩ := native_forward_axis_outside_algebra G hm pauliX_isUnaryAxis
  have ho := outside_X_algebra_blockTensor_xPower _ hi r
  obtain ⟨k, hk, hj⟩ := outside_X_algebra_has_nonzero_YZ_component _ ho
  refine ⟨g, i, k, ?_⟩
  simp only [projectAllWires_eq_pauliComponent]
  exact ⟨hk, pauliComponent_hermitian _
    (blockTensor_xPower_hermitian _ (native_X_hermitian G g i) r) k, hj⟩

theorem native_padded_X_finite_slicing_two_words (G : GateLibrary)
    (hm : ¬ SatisfiesMonomialCondition G) (r : ℕ) :
    ∃ (g : Fin G.size) (i : Fin (G.arity g)) (k : Fin (G.arity g + r) → Fin 3)
      (j : Fin (G.arity g + r)) (B : QubitMatrix (G.arity g + r))
      (q : Fin (G.arity g + r) → Fin 3) (α β : ℝ),
      Nonempty (WireSliceChain
        (projectAllWires k (blockTensor
          (G.matrix g * siteOperator i pauliX * (G.matrix g).conjTranspose) (xPower r))) B) ∧
      B ≠ 0 ∧ B.conjTranspose = B ∧ q j = 2 ∧
      (∀ l, l ≠ j → q l ≠ 2) ∧ (α ≠ 0 ∨ β ≠ 0) ∧
      B = (α : ℂ) • pauli (terminalWord q j 2) +
        (β : ℂ) • pauli (terminalWord q j 3) := by
  obtain ⟨g, i, k, hA, hH, j, hj⟩ := native_padded_X_has_nonzero_actual_YZ_projection G hm r
  have hk : HasWirePattern (projectAllWires k (blockTensor
      (G.matrix g * siteOperator i pauliX * (G.matrix g).conjTranspose) (xPower r))) k := by
    rw [projectAllWires_eq_pauliComponent]
    exact pauliComponent_hasWirePattern _ k
  obtain ⟨B, q, α, β, hc, hB, hBH, hqj, hqr, hab, he⟩ :=
    finite_slicing_to_two_words _ k j hk hj hH hA
  exact ⟨g, i, k, j, B, q, α, β, hc, hB, hBH, hqj, hqr, hab, he⟩

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
