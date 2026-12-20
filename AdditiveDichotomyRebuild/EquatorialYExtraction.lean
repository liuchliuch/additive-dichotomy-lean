import AdditiveDichotomyRebuild.EquatorialYCoordinates
import AdditiveDichotomyRebuild.HomogeneousPowerActivationFinalCoordinates
import AdditiveDichotomyRebuild.SeededControlRecipe

namespace AdditiveDichotomyRebuild.EquatorialYExtraction
open GateSemantics CommonUnaryFrame GlobalCommonDiagonal PortTensorFactorization
open OneSitePauliAlgebra hiding UnaryMatrix
open UnaryAxisTensorAlgebra UnaryAxisDiagonalNormalizer PauliSamplingCoordinates
open HomogeneousPowerActivation EquatorialYCoordinates
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem inFrame_axisTensorAlgebra {N M : UnaryMatrix} (V : UnaryFrame)
    (hV : unaryConj V N = M) {n : ℕ} {A : QubitMatrix n}
    (hA : A ∈ axisTensorAlgebra N n) : inFrame V A ∈ axisTensorAlgebra M n := by
  induction hA using Submodule.span_induction with
  | mem A h =>
    obtain ⟨F,hF,rfl⟩ := h
    rw [inFrame_tensorFactors]
    apply tensorFactors_mem_axisTensorAlgebra
    intro i
    obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp (hF i)
    rw [← hab, unaryConj_add, unaryConj_smul, unaryConj_smul, unaryConj_one, hV]
    exact (unaryAxisSpan M).add_mem ((unaryAxisSpan M).smul_mem a (one_mem_unaryAxisSpan M))
      ((unaryAxisSpan M).smul_mem b (axis_mem_unaryAxisSpan M))
  | zero => simpa using (axisTensorAlgebra M n).zero_mem
  | add A B _ _ ihA ihB =>
    rw [inFrame_add]
    exact (axisTensorAlgebra M n).add_mem ihA ihB
  | smul c A _ ih =>
    rw [inFrame_smul]
    exact (axisTensorAlgebra M n).smul_mem c ih

theorem pauliY_isUnaryAxis : IsUnaryAxis pauliY := by
  apply (isUnaryAxis_iff _).mpr
  refine ⟨⟨0,1,0⟩, ?_, ?_⟩
  · norm_num [normSq, dot]
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [axis, matrix, pauliY]

theorem native_Y_hermitian (G : GateLibrary) (g : Fin G.size) (i : Fin (G.arity g)) :
    (G.matrix g * siteOperator i pauliY * (G.matrix g).conjTranspose).conjTranspose =
      G.matrix g * siteOperator i pauliY * (G.matrix g).conjTranspose := by
  have hs : (siteOperator i pauliY).conjTranspose = siteOperator i pauliY := by
    simp only [siteOperator, tensorFactors_conjTranspose]
    congr 1
    funext j
    dsimp [siteFactors]
    split_ifs
    · exact pauliY_isUnaryAxis.1
    · simp
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hs, mul_assoc]

/-- The actual native obstruction selects its own nonzero support component
and every nonzero coefficient slice; none is supplied by the caller. -/
theorem native_Y_normalized_slicing_data (G : GateLibrary)
    (hm : ¬ SatisfiesMonomialCondition G) :
    ∃ (g : Fin G.size) (i : Fin (G.arity g)) (k : Fin (G.arity g) → Fin 3)
      (j : Fin (G.arity g)) (B : QubitMatrix (G.arity g))
      (q : Fin (G.arity g) → Fin 3) (α β : ℝ),
      Nonempty (WireSliceChain (projectAllWires k (inFrame phaseToX
        (G.matrix g * siteOperator i pauliY * (G.matrix g).conjTranspose))) B) ∧
      B ≠ 0 ∧ B.conjTranspose = B ∧ q j = 2 ∧
      (∀ l, l ≠ j → q l ≠ 2) ∧ (α ≠ 0 ∨ β ≠ 0) ∧
      B = (α : ℂ) • pauli (terminalWord q j 2) +
        (β : ℂ) • pauli (terminalWord q j 3) := by
  obtain ⟨g,i,hi⟩ := native_forward_axis_outside_algebra G hm pauliY_isUnaryAxis
  let A := G.matrix g * siteOperator i pauliY * (G.matrix g).conjTranspose
  have hout : inFrame phaseToX A ∉ axisTensorAlgebra pauliX (G.arity g) := by
    intro h
    have he := inFrame_axisTensorAlgebra phaseToY phaseToY_X h
    rw [inFrame_phase_inverse] at he
    exact hi he
  obtain ⟨k,hk,j,hj⟩ := outside_X_algebra_has_nonzero_YZ_component _ hout
  have hH := pauliComponent_hermitian (inFrame phaseToX A)
    (inFrame_hermitian phaseToX (native_Y_hermitian G g i)) k
  obtain ⟨B,q,α,β,r,hB,hBH,hqj,hqr,hab,he⟩ := finite_slicing_to_two_words
    _ k j (pauliComponent_hasWirePattern _ k) hj hH hk
  refine ⟨g,i,k,j,B,q,α,β,?_,hB,hBH,hqj,hqr,hab,he⟩
  simpa only [projectAllWires_eq_pauliComponent] using r

/-- Physical operators after undoing the analysis coordinates. -/
def yPatternTensor {n : ℕ} (q : Fin n → Fin 3) (j : Fin n) (V : UnaryMatrix) :
    QubitMatrix n := tensor (fun i => if i = j then V else if q i = 1 then pauliY else 1)

def xzAxis (a b : ℝ) : UnaryMatrix := (a : ℂ) • pauliX + (b : ℂ) • pauliZ

theorem phase_two_words {n : ℕ} (q : Fin n → Fin 3) (j : Fin n) (a b : ℝ) :
    inFrame phaseToY ((a : ℂ) • pauli (terminalWord q j 2) +
      (b : ℂ) • pauli (terminalWord q j 3)) = yPatternTensor q j (xzAxis (-a) b) := by
  rw [two_words_eq_axisPatternTensor]
  change inFrame phaseToY (tensorFactors _) = _
  rw [inFrame_tensorFactors]
  congr 1
  funext i
  by_cases hi : i = j
  · subst i
    simp only [ite_true]
    change unaryConj phaseToY (yzAxis a b) = xzAxis (-a) b
    simp only [yzAxis, xzAxis, unaryConj_add, unaryConj_smul, phaseToY_Y, phaseToY_Z,
      Complex.ofReal_neg, neg_smul, smul_neg]
  · by_cases hq : q i = 1
    · simp [yPatternTensor, axisPatternTensor, hi, hq, phaseToY_X]
    · simp [yPatternTensor, axisPatternTensor, hi, hq]

end
end AdditiveDichotomyRebuild.EquatorialYExtraction
