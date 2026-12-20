import AdditiveDichotomyRebuild.TwoReplicaUnitaryRigidity
import AdditiveDichotomyRebuild.UnarySymmetryGroups

/-!
# Native product factors have reciprocal unary characters

Mixed-factor cancellation uses nonzero matrix coordinates.
Faithfulness of tensor squares alone would not suffice. Regrouping
native two-replica product solutions by replica places both factors
in the unary projective symmetry group H, with reciprocal characters
for every gate.

The argument needs no finiteness, positive-arity or nonempty-library
assumption. Swapped products and explicit ray enumeration are separate.
-/
namespace AdditiveDichotomyRebuild.NativeProductCharacterBridge

open GateSemantics ReplicaTensorEquations TwoReplicaUnitaryRigidity
open UnaryCharacterExactification UnarySymmetryGroups
open scoped BigOperators Matrix Kronecker
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Mixed tensor factors are unique up to reciprocal nonzero scalars.
No finite or nonempty coordinate type is imposed beyond the nonzero matrices. -/
theorem mixed_kronecker_factors {ι κ μ ν : Type*}
    {A C : Matrix ι κ ℂ} {B D : Matrix μ ν ℂ}
    (hC : C ≠ 0) (hD : D ≠ 0) (h : A ⊗ₖ B = C ⊗ₖ D) :
    ∃ z : ℂ, z ≠ 0 ∧ A = z • C ∧ B = z⁻¹ • D := by
  have hpC : ∃ i j, C i j ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hC (funext fun i => funext fun j => hn i j)
  have hpD : ∃ k l, D k l ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hD (funext fun k => funext fun l => hn k l)
  obtain ⟨i₀, j₀, hc⟩ := hpC
  obtain ⟨k₀, l₀, hd⟩ := hpD
  have he (i : ι) (j : κ) (k : μ) (l : ν) : A i j * B k l = C i j * D k l :=
    congrFun (congrFun h (i, k)) (j, l)
  have hb : B k₀ l₀ ≠ 0 := by
    intro hz
    have hh := he i₀ j₀ k₀ l₀
    rw [hz, mul_zero] at hh
    exact mul_ne_zero hc hd hh.symm
  let z : ℂ := D k₀ l₀ / B k₀ l₀
  have hz : z ≠ 0 := div_ne_zero hd hb
  have hA : A = z • C := by
    ext i j
    change A i j = z * C i j
    apply mul_right_cancel₀ hb
    calc
      A i j * B k₀ l₀ = C i j * D k₀ l₀ := he i j k₀ l₀
      _ = (z * C i j) * B k₀ l₀ := by dsimp [z]; field_simp [hb]
  refine ⟨z, hz, hA, ?_⟩
  ext k l
  change B k l = z⁻¹ * D k l
  apply mul_left_cancel₀ hz
  calc
    z * B k l = D k l := by
      apply mul_left_cancel₀ hc
      calc
        C i₀ j₀ * (z * B k l) = (z * C i₀ j₀) * B k l := by ring
        _ = A i₀ j₀ * B k l := by rw [hA]; rfl
        _ = C i₀ j₀ * D k l := he i₀ j₀ k l
    _ = z * (z⁻¹ * D k l) := by rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]

/-- Site-major bit functions become the two actual whole replicas. -/
def wholeReplicaEquiv (n : ℕ) : SiteBits n 2 ≃ Bits n × Bits n where
  toFun w := (fun i => w i 0, fun i => w i 1)
  invFun w := fun i => ![w.1 i, w.2 i]
  left_inv w := by funext i a; fin_cases a <;> rfl
  right_inv _ := rfl

def wholeReplicaMatrix (n : ℕ) :
    SiteMatrix n 2 ≃ₗ[ℂ] Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ :=
  Matrix.reindexLinearEquiv ℂ ℂ (wholeReplicaEquiv n) (wholeReplicaEquiv n)

theorem wholeReplicaMatrix_mul (n : ℕ) (X Y : SiteMatrix n 2) :
    wholeReplicaMatrix n (X * Y) = wholeReplicaMatrix n X * wholeReplicaMatrix n Y :=
  TensorFrameReflection.reindex_mul _ _ _ _ _

theorem wholeReplicaMatrix_replicated (n : ℕ) (U : QubitMatrix n) :
    wholeReplicaMatrix n (replicated 2 U) = U ⊗ₖ U := by
  ext y x
  change (∏ a : Fin 2, U (fun i => ![y.1 i, y.2 i] a)
    (fun i => ![x.1 i, x.2 i] a)) = U y.1 x.1 * U y.2 x.2
  simp [Fin.prod_univ_two]

theorem wholeReplicaMatrix_product (n : ℕ) (A B : UnaryMatrix) :
    wholeReplicaMatrix n (homogeneous (encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor A B)) n) =
      tensorPower A n ⊗ₖ tensorPower B n := by
  ext y x
  change (∏ i, A (y.1 i) (x.1 i) * B (y.2 i) (x.2 i)) =
    (∏ i, A (y.1 i) (x.1 i)) * ∏ i, B (y.2 i) (x.2 i)
  exact Finset.prod_mul_distrib

/-- One native equation produces reciprocal characters of the SAME two
unary factors. The equality is literal even for a zero-arity native gate. -/
theorem native_product_reciprocal_characters {G : GateLibrary} (A B : UnaryFrame)
    (hN : NativeTensorEquations G 2 (encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor A.matrix B.matrix)))
    (g : Fin G.size) :
    ∃ z : ℂ, z ≠ 0 ∧ NativeCharacter A (G.matrix g) z ∧
      NativeCharacter B (G.matrix g) z⁻¹ := by
  let U := G.matrix g
  let X := tensorPower A.matrix (G.arity g)
  let Y := tensorPower B.matrix (G.arity g)
  have hcomm : (U ⊗ₖ U) * (X ⊗ₖ Y) = (X ⊗ₖ Y) * (U ⊗ₖ U) := by
    have he := congrArg (wholeReplicaMatrix (G.arity g)) (hN g)
    simpa only [wholeReplicaMatrix_mul, wholeReplicaMatrix_replicated,
      wholeReplicaMatrix_product] using he
  have he : conjugate U X ⊗ₖ conjugate U Y = X ⊗ₖ Y := by
    calc
      conjugate U X ⊗ₖ conjugate U Y =
          (U ⊗ₖ U) * (X ⊗ₖ Y) * (U.conjTranspose ⊗ₖ U.conjTranspose) := by
        simp only [conjugate, Matrix.mul_kronecker_mul]
      _ = (X ⊗ₖ Y) * ((U ⊗ₖ U) * (U.conjTranspose ⊗ₖ U.conjTranspose)) := by
        rw [hcomm, Matrix.mul_assoc]
      _ = X ⊗ₖ Y := by
        rw [← Matrix.mul_kronecker_mul, (G.unitary g).2,
          Matrix.one_kronecker_one, Matrix.mul_one]
  have hX : X ≠ 0 := unitary_ne_zero (TensorFrameReflection.tensorPower_isUnitary A.unitary _)
  have hY : Y ≠ 0 := unitary_ne_zero (TensorFrameReflection.tensorPower_isUnitary B.unitary _)
  exact mixed_kronecker_factors hX hY he

/-- Actual H-membership is derived from native equations, not supplied as
an extra hypothesis on the product normal form. -/
theorem native_product_factors_in_H {G : GateLibrary} (A B : UnaryFrame)
    (hN : NativeTensorEquations G 2 (encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor A.matrix B.matrix))) :
    projectivize (ofFrame A) ∈ H G ∧ projectivize (ofFrame B) ∈ H G := by
  constructor
  · apply (frame_mem_H_iff G A).mpr
    intro g
    obtain ⟨z, hz, hA, hB⟩ := native_product_reciprocal_characters A B hN g
    exact ⟨z, hz, hA⟩
  · apply (frame_mem_H_iff G B).mpr
    intro g
    obtain ⟨z, hz, hA, hB⟩ := native_product_reciprocal_characters A B hN g
    exact ⟨z⁻¹, inv_ne_zero hz, hB⟩

end
end AdditiveDichotomyRebuild.NativeProductCharacterBridge
