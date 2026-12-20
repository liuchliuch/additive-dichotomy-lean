import AdditiveDichotomyRebuild.NativeProductCharacterBridge
import AdditiveDichotomyRebuild.TwoReplicaUniversalInvertible

/-!
# Unary symmetry factors of invertible two-replica solutions

Suppose the tower is projectively finite and the library satisfies
neither the product nor the monomial condition. Up to a nonzero scalar,
each invertible solution is a tensor product of two unary unitaries,
possibly multiplied on the right by a swap. The equations imply that both
projective factors lie in `H G` and that their characters are reciprocal
on every native gate. The swap can be removed because it satisfies the
native equations and squares to the identity. Projective finiteness and
failure of monomiality supply `NoUnaryConservation`.
-/
namespace AdditiveDichotomyRebuild.NativeTwoReplicaHFactors

open GateSemantics ReplicaTensorEquations UnarySymmetryGroups
open UnaryCharacterExactification NativeProductCharacterBridge
open TwoReplicaUnitaryRigidity TwoReplicaUniversalUnitary
open TwoReplicaUniversalInvertible InvertibleUnarySolutions
open scoped Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Removing literal SWAP preserves the exact native equations; there is
no character or phase assumption in this cancellation. -/
theorem native_product_of_native_swapped {G : GateLibrary} (A B : UnaryFrame)
    (hN : NativeTensorEquations G 2 (encodePairMatrix
      (TwoReplicaUnitaryRigidity.pairTensor A.matrix B.matrix * localSwap))) :
    NativeTensorEquations G 2 (encodePairMatrix
      (TwoReplicaUnitaryRigidity.pairTensor A.matrix B.matrix)) := by
  have h := nativeTensorEquations_mul_localSwap hN
  simpa only [Matrix.mul_assoc, localSwap_square, mul_one] using h

/-- Reciprocal native characters are also sufficient for the literal
product matrix to satisfy the native equations. This converse is valid at
arity zero and does not assume any tower finiteness. -/
theorem native_product_of_reciprocal_characters {G : GateLibrary} (A B : UnaryFrame)
    (hchars : ∀ g : Fin G.size, ∃ z : ℂ, z ≠ 0 ∧
      NativeCharacter A (G.matrix g) z ∧ NativeCharacter B (G.matrix g) z⁻¹) :
    NativeTensorEquations G 2 (encodePairMatrix
      (TwoReplicaUnitaryRigidity.pairTensor A.matrix B.matrix)) := by
  intro g
  obtain ⟨z, hz, ha, hb⟩ := hchars g
  apply (wholeReplicaMatrix (G.arity g)).injective
  simp only [wholeReplicaMatrix_mul, wholeReplicaMatrix_replicated,
    wholeReplicaMatrix_product, ← Matrix.mul_kronecker_mul]
  have hcomm (C : UnaryFrame) (c : ℂ)
      (h : NativeCharacter C (G.matrix g) c) :
      G.matrix g * tensorPower C.matrix (G.arity g) =
        c • (tensorPower C.matrix (G.arity g) * G.matrix g) := by
    have he := congrArg (fun X => X * G.matrix g) h
    simpa only [NativeCharacter, conjugate, Matrix.mul_assoc,
      (G.unitary g).1, Matrix.mul_one, smul_mul_assoc] using he
  rw [hcomm A z ha, hcomm B z⁻¹ hb]
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    mul_inv_cancel₀ hz, one_smul]

/-- The exact product equation is equivalent to reciprocal characters of
the same pair of unary frames on every native gate. -/
theorem native_product_iff_reciprocal_characters {G : GateLibrary} (A B : UnaryFrame) :
    NativeTensorEquations G 2 (encodePairMatrix
      (TwoReplicaUnitaryRigidity.pairTensor A.matrix B.matrix)) ↔
      ∀ g : Fin G.size, ∃ z : ℂ, z ≠ 0 ∧
        NativeCharacter A (G.matrix g) z ∧ NativeCharacter B (G.matrix g) z⁻¹ :=
  ⟨native_product_reciprocal_characters A B, native_product_of_reciprocal_characters A B⟩

/-- Literal replica SWAP does not change whether a product representative
is a native solution. -/
theorem native_swapped_product_iff {G : GateLibrary} (A B : UnaryFrame) :
    NativeTensorEquations G 2 (encodePairMatrix
      (TwoReplicaUnitaryRigidity.pairTensor A.matrix B.matrix * localSwap)) ↔
    NativeTensorEquations G 2 (encodePairMatrix
      (TwoReplicaUnitaryRigidity.pairTensor A.matrix B.matrix)) :=
  ⟨native_product_of_native_swapped A B, nativeTensorEquations_mul_localSwap⟩

/-- Actual unitary native solutions have unary H factors with reciprocal
characters. This unitary assertion needs no all-width finiteness premise. -/
theorem unitary_native_H_factors {G : GateLibrary} {T : LocalMatrix 2}
    (hT : IsUnitary T) (hN : NativeTensorEquations G 2 T)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G) :
    ∃ A B : UnaryFrame,
      projectivize (ofFrame A) ∈ H G ∧ projectivize (ofFrame B) ∈ H G ∧
      (∀ g : Fin G.size, ∃ z : ℂ, z ≠ 0 ∧
        NativeCharacter A (G.matrix g) z ∧ NativeCharacter B (G.matrix g) z⁻¹) ∧
      (T = encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor A.matrix B.matrix) ∨
       T = encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor A.matrix B.matrix * localSwap)) := by
  rcases unitary_native_two_replica_classification hT hN hp hm with
    ⟨A, B, hA, hB, he⟩ | ⟨A, B, hA, hB, he⟩
  · let a : UnaryFrame := ⟨A, hA⟩
    let b : UnaryFrame := ⟨B, hB⟩
    have hn : NativeTensorEquations G 2 (encodePairMatrix
        (TwoReplicaUnitaryRigidity.pairTensor a.matrix b.matrix)) := by
      rw [he] at hN
      exact hN
    obtain ⟨ha, hb⟩ := native_product_factors_in_H a b hn
    exact ⟨a, b, ha, hb, native_product_reciprocal_characters a b hn, Or.inl he⟩
  · let a : UnaryFrame := ⟨A, hA⟩
    let b : UnaryFrame := ⟨B, hB⟩
    have hswap : NativeTensorEquations G 2 (encodePairMatrix
        (TwoReplicaUnitaryRigidity.pairTensor a.matrix b.matrix * localSwap)) := by
      rw [he] at hN
      exact hN
    have hn := native_product_of_native_swapped a b hswap
    obtain ⟨ha, hb⟩ := native_product_factors_in_H a b hn
    exact ⟨a, b, ha, hb, native_product_reciprocal_characters a b hn, Or.inr he⟩

/-- Original residual hypotheses imply the genuine invertible H-factor
normal form, with one shared pair of factors for all native gates. -/
theorem residual_invertible_native_H_factors {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {T : LocalMatrix 2} (hT : IsUnit T) (hN : NativeTensorEquations G 2 T) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ A B : UnaryFrame,
      projectivize (ofFrame A) ∈ H G ∧ projectivize (ofFrame B) ∈ H G ∧
      (∀ g : Fin G.size, ∃ z : ℂ, z ≠ 0 ∧
        NativeCharacter A (G.matrix g) z ∧ NativeCharacter B (G.matrix g) z⁻¹) ∧
      (T = c • encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor A.matrix B.matrix) ∨
       T = c • encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor A.matrix B.matrix * localSwap)) := by
  obtain ⟨c, hc, W, hW, hn, he⟩ := invertible_native_two_replica_scalar_unitary
    (noUnaryConservation_of_not_monomial hf hm) hp hm hT hN
  obtain ⟨A, B, ha, hb, hchars, hform⟩ := unitary_native_H_factors hW hn hp hm
  refine ⟨c, hc, A, B, ha, hb, hchars, ?_⟩
  rcases hform with h | h
  · exact Or.inl (he.trans (congrArg (c • ·) h))
  · exact Or.inr (he.trans (congrArg (c • ·) h))

end
end AdditiveDichotomyRebuild.NativeTwoReplicaHFactors
