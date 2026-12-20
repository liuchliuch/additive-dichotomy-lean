import AdditiveDichotomyRebuild.NativeCyclicChargeCliffordDescent
import AdditiveDichotomyRebuild.OneAxisNormalizerMonomial

/-! The eigenbasis is used only to extract the product and charge factors.
The Clifford witnesses can remain in the original physical Pauli frame. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics ProjectiveTower NumberConservingTower
open PauliSamplingCoordinates CommonUnaryFrame TensorFrameReflection
open MonomialCircuitEstimator (inFrame_place inFrame_mul)
open OneAxisNormalizerMonomial (inFrame_conjTranspose)
open NativeFrameTowerTransport (inFrame_physicalPermutation)
open NativeFiniteTowerCliffordAssemblyLocalAlgebras (supportPlacement)
open NativeLocalFrameDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private def inverseFrame (V : UnaryFrame) : UnaryFrame :=
  ⟨V.matrix.conjTranspose, conjTranspose_isUnitary V.unitary⟩

@[simp] private theorem inverseFrame_invol (V : UnaryFrame) :
    inverseFrame (inverseFrame V) = V := by
  cases V
  simp [inverseFrame]

private theorem inverse_unaryConj (V : UnaryFrame) (U : UnaryMatrix) :
    unaryConj (inverseFrame V) (unaryConj V U) = U := by
  change V.matrix.conjTranspose.conjTranspose * (V.matrix.conjTranspose * U * V.matrix) *
    V.matrix.conjTranspose = U
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _ = (V.matrix * V.matrix.conjTranspose) * U * (V.matrix * V.matrix.conjTranspose) := by
      simp only [mul_assoc]
    _ = _ := by rw [V.unitary.2, one_mul, mul_one]

private theorem inverse_inFrame (V : UnaryFrame) {n : ℕ} (U : QubitMatrix n) :
    inFrame (inverseFrame V) (inFrame V U) = U := by
  let T := tensorPower V.matrix n
  have hT : tensorPower (inverseFrame V).matrix n = T.conjTranspose :=
    (tensor_conjTranspose (fun _ : Fin n => V.matrix)).symm
  have hU : IsUnitary T := tensorPower_isUnitary V.unitary n
  unfold inFrame
  rw [hT, Matrix.conjTranspose_conjTranspose]
  change T * (T.conjTranspose * U * T) * T.conjTranspose = U
  calc
    _ = (T * T.conjTranspose) * U * (T * T.conjTranspose) := by simp only [mul_assoc]
    _ = _ := by rw [hU.2, one_mul, mul_one]

private theorem unaryConj_unitary (V : UnaryFrame) {U : UnaryMatrix} (hU : IsUnitary U) :
    IsUnitary (unaryConj V U) := (conjTranspose_isUnitary V.unitary).mul hU |>.mul V.unitary

private theorem inFrame_tensor {n : ℕ} (V : UnaryFrame) (U : Fin n → UnaryMatrix) :
    inFrame V (tensor U) = tensor (fun i => unaryConj V (U i)) :=
  inFrame_tensorFactors V U

private theorem inFrame_collective {n : ℕ} (V : UnaryFrame) (D : UnaryMatrix) :
    inFrame V (tensorPower D n) = tensorPower (unaryConj V D) n :=
  inFrame_tensor V (fun _ => D)

theorem literalBlock_inFrame {n : ℕ} (V : UnaryFrame) (D : UnaryMatrix)
    (S : Finset (Fin n)) (A : QubitMatrix n) (hA : LiteralBlock D S A) :
    LiteralBlock (unaryConj V D) S (inFrame V A) := by
  obtain ⟨U,he,hU⟩ := hA
  refine ⟨inFrame V U, ?_, ?_⟩
  · rw [← inFrame_place, he]
  · rw [← inFrame_collective, ← inFrame_mul, ← inFrame_mul, hU]

/-- Full cyclic descent with the Clifford assumptions in the original
Pauli frame and only the exact unary symmetry diagonalized. -/
theorem cyclicClifford_of_blockNormalizer_inPhysicalFrame (G : GateLibrary) {n k : ℕ}
    (hk₃ : 3 ≤ k) (hk : k < n) (hwidth : ∀ g, G.arity g < n)
    (a ω : ℂ) (ha : a ≠ 0) (hω : IsPrimitiveRoot ω 3)
    (V : UnaryFrame) (D : UnaryMatrix) (hD : unaryConj V D = unaryCharge a ω)
    (C : QubitMatrix n) (hC : IsUnitary C)
    (alignment : ∀ J : Finset (Fin n), J.card = k → ∀ A, LiteralBlock D J A →
      LiteralBlock D J (C * A * C.conjTranspose))
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower D (G.arity g)))
    (hgate : ∀ q : GateApplication G n, PermInvariantCliffordTwist
      (C * place q.placement (G.matrix q.gate) * C.conjTranspose))
    (hswap : ∀ i j : Fin n, i ≠ j → PermInvariantCliffordTwist
      (C * physicalPermutation (Equiv.swap i j) * C.conjTranspose)) :
    SatisfiesCliffordCondition G := by
  classical
  let B := inverseFrame V
  let Ĉ := inFrame V C
  have halign (J : Finset (Fin n)) (hJ : J.card = k) (X : QubitMatrix n)
      (hX : LiteralBlock (unaryCharge a ω) J X) :
      LiteralBlock (unaryCharge a ω) J (Ĉ * X * Ĉ.conjTranspose) := by
    have hback : LiteralBlock D J (inFrame B X) := by
      have hx := literalBlock_inFrame B (unaryCharge a ω) J X hX
      rw [← hD, show unaryConj B (unaryConj V D) = D from inverse_unaryConj V D] at hx
      exact hx
    have hphys := alignment J hJ (inFrame B X) hback
    have hnew := literalBlock_inFrame V D J _ hphys
    rw [hD, inFrame_mul, inFrame_mul, inFrame_conjTranspose] at hnew
    have hrev : inFrame V (inFrame B X) = X := by
      have e := inverse_inFrame B X
      simpa only [B, inverseFrame_invol] using e
    rw [hrev] at hnew
    exact hnew
  obtain ⟨b,z,hz,t,ht,hfac,_⟩ := chargeNetNormalizer_collective a ω ha hω
    (inFrame_isUnitary V hC) hk₃ hk halign
  let v : Fin n → UnaryMatrix := fun i => unaryConj B (unaryPhase b (z i))
  let T : QubitMatrix n := inFrame B (chargePhases t)
  have hprod : C = tensor v * T := by
    have e := congrArg (inFrame B) hfac
    change inFrame B (inFrame V C) = inFrame B _ at e
    rw [inverse_inFrame V C, inFrame_mul, inFrame_tensor] at e
    exact e
  let anchor : Fin n := ⟨0, by omega⟩
  have connected (i : Fin n) : Relation.ReflTransGen (· ≠ ·) anchor i := by
    by_cases hi : i = anchor
    · subst i
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (fun h => hi h.symm)
  apply libraryClifford_of_localFrameDescent G (by omega) hwidth (· ≠ ·) anchor connected
    v (fun i => unaryConj_unitary B (unaryPhase_unitary b (z i) (hz i)))
    C T (inFrame_isUnitary B (chargePhases_unitary t ht)) hprod
  · intro q
    have hEq := congrArg (inFrame V) (symmetry q.gate).eq
    rw [inFrame_mul, inFrame_mul, inFrame_collective, hD] at hEq
    have hQ := (preservesCharge_iff_commutes_collective a ω ha hω _).mpr hEq
    have hP := (preservesCharge_place_iff q.placement _).mpr hQ
    have e := congrArg (inFrame B) (chargePhases_commutes t hP).symm
    rw [inFrame_mul, inFrame_mul, ← inFrame_place, inverse_inFrame V] at e
    exact e
  · intro i j _
    have e := congrArg (inFrame B) (chargePhases_commutes_permutation t (Equiv.swap i j)).eq
    rw [inFrame_mul, inFrame_mul, inFrame_physicalPermutation] at e
    exact e
  · exact hgate
  · exact hswap

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
