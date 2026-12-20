import AdditiveDichotomyRebuild.TwoReplicaCollectiveScalar
import AdditiveDichotomyRebuild.TwoReplicaUniversalUnitary

/-!
# Invertible solutions of the two-replica equations

Assume `NoUnaryConservation` and suppose the library lies outside the
product-preserving and common-frame monomial classes. For an invertible
native solution `T`, the logarithm of the positive Gram matrix `T† T`
defines a Hermitian collective conservation law. By
`TwoReplicaCollectiveScalar` this logarithm is scalar. Rescaling `T`
therefore gives a unitary solution, to which the product and swap
classification applies. No projective finiteness assumption is needed.
-/

namespace AdditiveDichotomyRebuild.TwoReplicaUniversalInvertible

open GateSemantics TensorMonomialReflection TensorFrameReflection
open ReplicaTensorEquations InvertibleTensorLinearization TensorSolutionFlows
open InvertibleUnarySolutions TwoReplicaCollectiveScalar
open TwoReplicaUnitaryRigidity TwoReplicaUniversalUnitary
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The actual positive Gram matrix of an invertible native two-replica
solution is scalar. This uses the genuine two-replica logarithm. -/
theorem two_replica_gram_eq_positive_scalar {G : GateLibrary}
    (hG : NoUnaryConservation G) (hP : ¬ SatisfiesProductCondition G)
    (hM : ¬ SatisfiesMonomialCondition G)
    {T : LocalMatrix 2} (hT : IsUnit T) (hN : NativeTensorEquations G 2 T) :
    ∃ ρ : ℝ, 0 < ρ ∧ T.conjTranspose * T = (ρ : ℂ) • (1 : LocalMatrix 2) := by
  obtain ⟨V, hV, eigenvalues, hpos, hspec⟩ := gram_positive_spectrum hT
  let L : LocalMatrix 2 := UnaryCharacterExactification.conjugate V
    (Matrix.diagonal (fun x => (Real.log (eigenvalues x) : ℂ)))
  have hdH : (Matrix.diagonal (fun x => (Real.log (eigenvalues x) : ℂ))).conjTranspose =
      Matrix.diagonal (fun x => (Real.log (eigenvalues x) : ℂ)) := by
    ext y x
    by_cases hyx : y = x
    · subst y
      simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hyx, Ne.symm hyx]
  have hLH : L.conjTranspose = L := by
    dsimp [L, UnaryCharacterExactification.conjugate]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hdH, mul_assoc]
  have hLC : CollectiveCommutes G 2 L := by
    intro g
    apply commutes_collective_spectral_log _ hV eigenvalues hpos
    rw [← hspec]
    exact native_gram hN g
  obtain ⟨c, hc⟩ := hermitian_two_replica_collective_scalar hG hP hM hLH hLC
  have hd : Matrix.diagonal (fun x => (Real.log (eigenvalues x) : ℂ)) =
      c • (1 : LocalMatrix 2) := by
    have he := congrArg (UnaryCharacterExactification.conjugate V.conjTranspose) hc
    rw [show L = UnaryCharacterExactification.conjugate V
        (Matrix.diagonal (fun x => (Real.log (eigenvalues x) : ℂ))) from rfl,
      conjugate_adjoint_cancel hV, UnaryCharacterExactification.conjugate_smul] at he
    simpa only [UnaryCharacterExactification.conjugate, mul_one, hV.1,
      Matrix.conjTranspose_conjTranspose] using he
  let x₀ : Bits 2 := fun _ => 0
  have hconstant (x : Bits 2) : eigenvalues x = eigenvalues x₀ := by
    have hx := congrArg (fun M : LocalMatrix 2 => M x x) hd
    have h0 := congrArg (fun M : LocalMatrix 2 => M x₀ x₀) hd
    have hx' : (Real.log (eigenvalues x) : ℂ) = c := by simpa using hx
    have h0' : (Real.log (eigenvalues x₀) : ℂ) = c := by simpa using h0
    have hlogs : Real.log (eigenvalues x) = Real.log (eigenvalues x₀) := by
      exact_mod_cast hx'.trans h0'.symm
    have he := congrArg Real.exp hlogs
    simpa only [Real.exp_log (hpos x), Real.exp_log (hpos x₀)] using he
  refine ⟨eigenvalues x₀, hpos x₀, ?_⟩
  have he : Matrix.diagonal (fun x => (eigenvalues x : ℂ)) =
      (eigenvalues x₀ : ℂ) • (1 : LocalMatrix 2) := by
    ext y x
    simp [Matrix.diagonal_apply, Matrix.one_apply, hconstant]
  rw [hspec, he, UnaryCharacterExactification.conjugate_smul]
  simp only [UnaryCharacterExactification.conjugate, mul_one, hV.2]

/-- Source tensor:universal, final invertible assertion, with no extra
all-width finiteness assumption. The unitary factor remains an actual
native solution, so the unitary classification applies to it. -/
theorem invertible_native_two_replica_scalar_unitary {G : GateLibrary}
    (hG : NoUnaryConservation G) (hP : ¬ SatisfiesProductCondition G)
    (hM : ¬ SatisfiesMonomialCondition G)
    {T : LocalMatrix 2} (hT : IsUnit T) (hN : NativeTensorEquations G 2 T) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ W : LocalMatrix 2,
      IsUnitary W ∧ NativeTensorEquations G 2 W ∧ T = c • W := by
  obtain ⟨ρ, hρ, hgram⟩ := two_replica_gram_eq_positive_scalar hG hP hM hT hN
  let c : ℂ := Real.sqrt ρ
  have hc : c ≠ 0 := by
    change (Real.sqrt ρ : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr hρ))
  have hcs : star c = c := by simp [c]
  have hsq : c * c = (ρ : ℂ) := by
    dsimp [c]
    exact_mod_cast (Real.mul_self_sqrt (le_of_lt hρ))
  let W : LocalMatrix 2 := c⁻¹ • T
  have hW : IsUnitary W := by
    apply unitary_of_isUnit_of_adjoint_mul (isUnit_smul hT (inv_ne_zero hc))
    change (c⁻¹ • T).conjTranspose * (c⁻¹ • T) = 1
    rw [Matrix.conjTranspose_smul, star_inv₀, hcs, smul_mul_assoc,
      mul_smul_comm, smul_smul, hgram, smul_smul, ← hsq]
    have he : c⁻¹ * c⁻¹ * (c * c) = 1 := by field_simp [hc]
    rw [he, one_smul]
  refine ⟨c, hc, W, hW, nativeTensorEquations_smul hN _, ?_⟩
  dsimp [W]
  rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Combined scalar-product / scalar-swapped-product normal form. Every
factor is an actual unary unitary and the swap is the literal permutation. -/
theorem invertible_native_two_replica_classification {G : GateLibrary}
    (hG : NoUnaryConservation G) (hP : ¬ SatisfiesProductCondition G)
    (hM : ¬ SatisfiesMonomialCondition G)
    {T : LocalMatrix 2} (hT : IsUnit T) (hN : NativeTensorEquations G 2 T) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ A B : OneSitePauliAlgebra.UnaryMatrix,
      IsUnitary A ∧ IsUnitary B ∧
      (T = c • encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor A B) ∨
       T = c • encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor A B * localSwap)) := by
  obtain ⟨c, hc, W, hW, hWN, hT⟩ :=
    invertible_native_two_replica_scalar_unitary hG hP hM hT hN
  rcases unitary_native_two_replica_classification hW hWN hP hM with
    ⟨A, B, hA, hB, he⟩ | ⟨A, B, hA, hB, he⟩
  · exact ⟨c, hc, A, B, hA, hB, Or.inl (hT.trans (congrArg (c • ·) he))⟩
  · exact ⟨c, hc, A, B, hA, hB, Or.inr (hT.trans (congrArg (c • ·) he))⟩

end
end AdditiveDichotomyRebuild.TwoReplicaUniversalInvertible
