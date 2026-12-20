import AdditiveDichotomyRebuild.TwoReplicaStrictBranch

/-!
# The actual eigenvalue-one branch: one common frame or a genuine product

This continuation constructs the common unary frame from
an actual one-dimensional fixed traceless space. It proves that every
actual global Gram-fixed matrix is diagonal in that frame, by the
constructed tensor eigenbasis and the finite product-one criterion.
Native inverse conjugates of the local axis are among those fixed
matrices, which gives monomiality of every native gate in the same frame.
No diagonal-algebra normalization or monomial witness is a premise.
-/

namespace AdditiveDichotomyRebuild.TwoReplicaUnitEigenvalueBranch

open GateSemantics TwoReplicaUnitaryRigidity
open OneSitePauliAlgebra hiding UnaryMatrix
open TwoReplicaChannelCovariance TwoReplicaGramSpectrum TwoReplicaTensorEigenbasis
open TwoReplicaStrictBranch PauliSamplingCoordinates LocalAdjointProductRigidity
open AxisLineNormalization GlobalCommonDiagonal OneAxisNormalizerMonomial CommonUnaryFrame
open TensorFrameReflection
open scoped BigOperators Matrix

noncomputable section

theorem fullGramEigenvalues_bounds (T : PairMatrix) (hT : IsUnitary T) (a : Fin 4) :
    0 ≤ fullGramEigenvalues T hT a ∧ fullGramEigenvalues T hT a ≤ 1 := by
  refine Fin.cases ?_ (fun j => gramEigenvalues_bounds T hT j) a
  simp

theorem tensor_diagonal {n : ℕ} (A : Fin n → UnaryMatrix)
    (hA : ∀ i, IsDiagonal (A i)) : IsDiagonal (tensor A) := by
  intro y x hyx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hyx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hA i (y i) (x i) hi)

theorem inFrame_tensor {n : ℕ} (V : UnaryFrame) (A : Fin n → UnaryMatrix) :
    inFrame V (tensor A) = tensor (fun i => unaryConj V (A i)) :=
  inFrame_tensorFactors V A

theorem fixed_unary_basis_inFrame_diagonal (T : PairMatrix) (hT : IsUnitary T)
    {Q : UnaryMatrix} (V : UnaryFrame)
    (hspan : gramLocalEigenspace T 1 = Submodule.span ℝ ({Q} : Set UnaryMatrix))
    (hVQ : unaryConj V Q = pauliZ) (a : Fin 4)
    (he : fullGramEigenvalues T hT a = 1) :
    IsDiagonal (unaryConj V (fullGramBasis T hT a)) := by
  classical
  by_cases ha : a = 0
  · subst a
    simp only [fullGramBasis_apply, fullGramFamily_zero, unaryConj_one]
    intro i j hij
    simp [Matrix.one_apply, hij]
  · have hm := fullGramBasis_mem_local T hT a ha he
    rw [hspan] at hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    rw [← hc, real_smul_unary_eq, unaryConj_smul, hVQ]
    simpa only [zero_smul, zero_add] using scalar_plus_Z_diagonal 0 (c : ℂ)

/-- All actual fixed matrices, even non-Hermitian ones, are diagonal after
the same frame whenever the actual traceless fixed space is one axis.
Only the inclusion needed for monomiality is used; it is proved rather
than supplied as an assumed fixed-algebra classification. -/
theorem fixed_gram_tensor_inFrame_diagonal (T : PairMatrix) (hT : IsUnitary T)
    {Q : UnaryMatrix} (V : UnaryFrame)
    (hspan : gramLocalEigenspace T 1 = Submodule.span ℝ ({Q} : Set UnaryMatrix))
    (hVQ : unaryConj V Q = pauliZ) (n : ℕ) {X : QubitMatrix n}
    (hX : tensorPowerLinear (channelGram T) n X = X) :
    IsDiagonal (inFrame V X) := by
  classical
  let B := gramTensorBasis T hT n
  have he : inFrame V X = ∑ p : Label n, B.repr X p • inFrame V (B p) := by
    conv_lhs => rw [← B.sum_repr X]
    simp only [GateSemantics.inFrame, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
  intro y x hyx
  rw [he]
  simp only [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro p hp
  by_cases hprod : TensorSpectralSeparation.tensorEigenvalue
      (fullGramEigenvalues T hT) p = 1
  · have hall := (TensorSpectralSeparation.tensorEigenvalue_eq_one_iff
      (fullGramEigenvalues_bounds T hT) p).mp hprod
    have hd : IsDiagonal (inFrame V (B p)) := by
      rw [show B p = tensor (fun i => fullGramBasis T hT (p i))
        from gramTensorBasis_apply T hT n p, inFrame_tensor]
      exact tensor_diagonal _ (fun i =>
        fixed_unary_basis_inFrame_diagonal T hT V hspan hVQ (p i) (hall i))
    simp only [Matrix.smul_apply, smul_eq_mul, hd y x hyx, mul_zero]
  · have hz : B.repr X p = 0 := gram_tensor_eigenvector_support T hT n
      (by simpa only [Complex.ofReal_one, one_smul] using hX) p hprod
    simp only [hz, zero_smul, Matrix.zero_apply]

/-- Native covariance acts on the actual whole fixed algebra. Inverse
conjugation membership follows from equality of actual submodule images. -/
theorem inverse_conjugate_axis_gram_fixed {G : GateLibrary} {T : PairMatrix}
    (hT : IsUnitary T)
    (hN : ReplicaTensorEquations.NativeTensorEquations G 2 (encodePairMatrix T))
    {Q : UnaryMatrix} (hQ : Q ∈ gramLocalEigenspace T 1)
    (g : Fin G.size) (i : Fin (G.arity g)) :
    tensorPowerLinear (channelGram T) (G.arity g)
      ((G.matrix g).conjTranspose * siteOperator i Q * G.matrix g) =
        (G.matrix g).conjTranspose * siteOperator i Q * G.matrix g := by
  let S := wideHermitianEigenspace T (G.arity g) 1
  have hn : S.map (conjugationLinear (G.matrix g)) = S :=
    native_wideHermitianEigenspace_normalizes hN g 1
  have hi : siteOperator i Q ∈ S :=
    siteSpace_le_wideHermitianEigenspace hT (G.arity g) 1 (site_mem_siteSpace _ i hQ)
  have hinv := inverse_normalizes (G.unitary g) S hn
  have hm : conjugationLinear (G.matrix g).conjTranspose (siteOperator i Q) ∈ S := by
    rw [← hinv]
    exact ⟨siteOperator i Q, hi, rfl⟩
  simpa only [conjugationLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.conjTranspose_conjTranspose,
    Complex.ofReal_one, one_smul] using hm.2

/-- One actual fixed traceless dimension gives one actual unary frame for
every native gate. No gate-dependent frame or diagonal algebra assumption
is introduced. This closes the source's one-dimensional s=1 case. -/
theorem one_dimensional_fixed_space_monomial {G : GateLibrary} {T : PairMatrix}
    (hT : IsUnitary T)
    (hN : ReplicaTensorEquations.NativeTensorEquations G 2 (encodePairMatrix T))
    (hd : Module.finrank ℝ (gramLocalEigenspace T 1) = 1) :
    SatisfiesMonomialCondition G := by
  obtain ⟨Q, hQ, hspan⟩ := exists_axis_spanning_line (gramLocalEigenspace T 1) hd
    (fun _ hX => hX.1.1) (fun _ hX => hX.1.2)
  have hQmem : Q ∈ gramLocalEigenspace T 1 := by
    rw [hspan]
    exact Submodule.subset_span (by simp)
  obtain ⟨V, hVQ⟩ := exists_axis_frame hQ
  refine ⟨V, fun g => monomial_of_conjugated_z_diagonal
    (inFrame_isUnitary V (G.unitary g)) ?_⟩
  intro i
  have hdg := fixed_gram_tensor_inFrame_diagonal T hT V hspan hVQ (G.arity g)
    (inverse_conjugate_axis_gram_fixed hT hN hQmem g i)
  rw [GlobalCommonDiagonal.inFrame_mul, GlobalCommonDiagonal.inFrame_mul,
    inFrame_conjTranspose, inFrame_siteOperator, hVQ, siteOperator_pauliZ] at hdg
  exact hdg

/-- If one of the actual traceless Gram eigenvalues equals one, the unitary
is a genuine product unless the library has the original common-frame
monomial property. The actual fixed dimension is derived positive, then
split; no dimension surrogate or implementation witness is an input. -/
theorem unit_eigenvalue_product_or_monomial {G : GateLibrary} {T : PairMatrix}
    (hT : IsUnitary T)
    (hN : ReplicaTensorEquations.NativeTensorEquations G 2 (encodePairMatrix T))
    (j : Fin 3) (hj : gramEigenvalues T hT j = 1) :
    (∃ A B : UnaryMatrix, IsUnitary A ∧ IsUnitary B ∧ T = TwoReplicaUnitaryRigidity.pairTensor A B) ∨
      SatisfiesMonomialCondition G := by
  have hpos : 0 < Module.finrank ℝ (gramLocalEigenspace T 1) := by
    exact hj ▸ gramLocalEigenspace_finrank_pos T hT j
  by_cases hd : Module.finrank ℝ (gramLocalEigenspace T 1) = 1
  · exact Or.inr (one_dimensional_fixed_space_monomial hT hN hd)
  · left
    have hd2 : 2 ≤ Module.finrank ℝ (gramLocalEigenspace T 1) := by omega
    apply product_of_fixed_traceless_dimension_two hT (gramLocalEigenspace T 1)
      (gramLocalEigenspace_le T 1) hd2
    intro X hX
    simpa only [Complex.ofReal_one, one_smul] using hX.2

theorem product_of_unit_eigenvalue_not_monomial {G : GateLibrary} {T : PairMatrix}
    (hT : IsUnitary T)
    (hN : ReplicaTensorEquations.NativeTensorEquations G 2 (encodePairMatrix T))
    (hM : ¬ SatisfiesMonomialCondition G)
    (j : Fin 3) (hj : gramEigenvalues T hT j = 1) :
    ∃ A B : UnaryMatrix, IsUnitary A ∧ IsUnitary B ∧ T = TwoReplicaUnitaryRigidity.pairTensor A B :=
  (unit_eigenvalue_product_or_monomial hT hN j hj).resolve_right hM


/-- A genuinely fixed nonzero unary axis forces eigenvalue one in the
constructed spectrum; no spectral witness is requested from the caller. -/
theorem exists_unit_eigenvalue_of_fixed_axis (T : PairMatrix) (hT : IsUnitary T)
    {Q : UnaryMatrix} (hQ : IsUnaryAxis Q) (hfix : channelGram T Q = Q) :
    ∃ j : Fin 3, gramEigenvalues T hT j = 1 := by
  classical
  let X : tracelessHermitian := ⟨Q, hQ.1, hQ.2.1⟩
  have hX : X ≠ 0 := by
    intro hz
    have hzero : Q = 0 := congrArg Subtype.val hz
    have hsq := hQ.2.2
    rw [hzero, zero_mul] at hsq
    exact zero_ne_one hsq
  have he : tracelessGram T hT X = (1 : ℝ) • X := by
    apply Subtype.ext
    simp only [one_smul]
    change channelGram T Q = Q
    exact hfix
  by_contra hn
  push Not at hn
  have hcoords := (TensorSpectralSeparation.basis_eigenvector_iff_supported
    (gramEigenbasis T hT) (tracelessGram T hT) (gramEigenvalues T hT)
    (gramEigenbasis_eigen T hT) 1 X).mp he
  apply hX
  apply (gramEigenbasis T hT).repr.injective
  ext j
  simpa only [map_zero, Finsupp.zero_apply] using hcoords j (hn j)

theorem product_of_fixed_axis_not_monomial {G : GateLibrary} {T : PairMatrix}
    (hT : IsUnitary T)
    (hN : ReplicaTensorEquations.NativeTensorEquations G 2 (encodePairMatrix T))
    (hM : ¬ SatisfiesMonomialCondition G)
    {Q : UnaryMatrix} (hQ : IsUnaryAxis Q) (hfix : channelGram T Q = Q) :
    ∃ A B : UnaryMatrix, IsUnitary A ∧ IsUnitary B ∧ T = TwoReplicaUnitaryRigidity.pairTensor A B := by
  obtain ⟨j, hj⟩ := exists_unit_eigenvalue_of_fixed_axis T hT hQ hfix
  exact product_of_unit_eigenvalue_not_monomial hT hN hM j hj

end
end AdditiveDichotomyRebuild.TwoReplicaUnitEigenvalueBranch
