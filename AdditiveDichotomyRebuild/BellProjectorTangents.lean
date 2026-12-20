import AdditiveDichotomyRebuild.BellProjectorTangentCore
import AdditiveDichotomyRebuild.InvertibleTensorLinearization
import AdditiveDichotomyRebuild.InvertibleUnarySolutions
import AdditiveDichotomyRebuild.LocalAdjointRigidity

/-!
# Bell projector tangents in the native tensor equations

At an idempotent solution, the kernel of the native derivative is
closed under all four block projections. In particular, each replicated
gate preserves the image of the lower-right tensor derivative block.

Two further criteria concern traceless collective observables and real
spaces of traceless Hermitian one-site operators. They apply under the
respective finiteness and structural hypotheses stated below.
-/

namespace AdditiveDichotomyRebuild.BellProjectorTangents

open GateSemantics hiding UnaryMatrix
open ReplicaTensorEquations InvertibleTensorLinearization
open InvertibleUnarySolutions OneSitePauliAlgebra LocalAdjointRigidity
open AxisLineNormalization OneAxisNormalizerMonomial
open scoped BigOperators Matrix.Norms.Elementwise

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- Computational two-bit words and the literal ordered pair of qubits. -/
def bitsPair : Bits 2 ≃ BellProjectorTangentCore.TwoBits where
  toFun y := (y 0, y 1)
  invFun y := ![y.1, y.2]
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv y := by cases y; rfl

def bellState : Bits 2 → ℂ := BellProjectorTangentCore.bellVector ∘ bitsPair

def normalizedBell : LocalMatrix 2 := BellProjectorTangentCore.outer bellState bellState

theorem bellState_normalized : BellProjectorTangentCore.pair bellState bellState = 1 := by
  unfold BellProjectorTangentCore.pair bellState
  change (∑ y, star (BellProjectorTangentCore.bellVector (bitsPair y)) *
    BellProjectorTangentCore.bellVector (bitsPair y)) = 1
  rw [bitsPair.sum_comp (fun y => star (BellProjectorTangentCore.bellVector y) *
    BellProjectorTangentCore.bellVector y)]
  exact BellProjectorTangentCore.bellVector_normalized

theorem normalizedBell_idempotent : normalizedBell * normalizedBell = normalizedBell :=
  BellProjectorTangentCore.outer_idempotent bellState_normalized

theorem normalizedBell_hermitian : normalizedBell.conjTranspose = normalizedBell :=
  BellProjectorTangentCore.outer_hermitian bellState

/-- The independent core has exactly the established tensor-power entries. -/
theorem tensorPower_eq_homogeneous {t : ℕ} (A : LocalMatrix t) (n : ℕ) :
    BellProjectorTangentCore.tensorPower A n = homogeneous A n := rfl

/-- Equality of the actual derivatives, not a fresh derivative oracle. -/
theorem tangent_eq_tensorDerivative {t : ℕ} (A H : LocalMatrix t) (n : ℕ) :
    BellProjectorTangentCore.tangent A n H = tensorDerivative A n H := by
  ext y x
  rw [BellProjectorTangentCore.tangent_apply, tensorDerivative_apply]

theorem native_derivative_kernel_iff {G : GateLibrary} {t : ℕ}
    (P H : LocalMatrix t) : nativeDerivative G t P H = 0 ↔
      ∀ g, replicated t (G.matrix g) * BellProjectorTangentCore.tangent P (G.arity g) H =
        BellProjectorTangentCore.tangent P (G.arity g) H * replicated t (G.matrix g) := by
  rw [nativeDerivative_eq_zero_iff]
  simp only [residualDerivative_apply, sub_eq_zero, tangent_eq_tensorDerivative]

/-- All four local blocks belong to the original native Jacobian kernel.
No invertibility or Hermiticity of the tangent is used, and arity zero is kept. -/
theorem native_kernel_four_blocks {G : GateLibrary} {t : ℕ}
    {P H : LocalMatrix t} (hP : P * P = P) (hsol : NativeTensorEquations G t P)
    (hlin : nativeDerivative G t P H = 0) :
    nativeDerivative G t P (P * H * P) = 0 ∧
    nativeDerivative G t P ((1 - P) * H * P) = 0 ∧
    nativeDerivative G t P (P * H * (1 - P)) = 0 ∧
    nativeDerivative G t P ((1 - P) * H * (1 - P)) = 0 := by
  have hb (g : Fin G.size) := BellProjectorTangentCore.tangent_four_blocks_commute
    hP H (G.arity g) (replicated t (G.matrix g)) (hsol g)
    ((native_derivative_kernel_iff P H).mp hlin g)
  exact ⟨(native_derivative_kernel_iff _ _).mpr (fun g => (hb g).1),
    (native_derivative_kernel_iff _ _).mpr (fun g => (hb g).2.1),
    (native_derivative_kernel_iff _ _).mpr (fun g => (hb g).2.2.1),
    (native_derivative_kernel_iff _ _).mpr (fun g => (hb g).2.2.2)⟩

/-- In particular the displayed separation applies to the normalized Bell
projector itself, whenever it solves the actual native tensor equations. -/
theorem bell_kernel_four_blocks {G : GateLibrary}
    (hsol : NativeTensorEquations G 2 normalizedBell) {H : LocalMatrix 2}
    (hlin : nativeDerivative G 2 normalizedBell H = 0) :
    nativeDerivative G 2 normalizedBell (normalizedBell * H * normalizedBell) = 0 ∧
    nativeDerivative G 2 normalizedBell ((1 - normalizedBell) * H * normalizedBell) = 0 ∧
    nativeDerivative G 2 normalizedBell (normalizedBell * H * (1 - normalizedBell)) = 0 ∧
    nativeDerivative G 2 normalizedBell
      ((1 - normalizedBell) * H * (1 - normalizedBell)) = 0 :=
  native_kernel_four_blocks normalizedBell_idempotent hsol hlin

/-- At an idempotent solution, each replicated gate preserves the range
of the lower-right derivative block for a tangent in the native kernel. -/
theorem lower_block_image_invariant {G : GateLibrary} {t : ℕ}
    {P H : LocalMatrix t} (hP : P * P = P) (hsol : NativeTensorEquations G t P)
    (hlin : nativeDerivative G t P H = 0) (g : Fin G.size) :
    Set.image (replicated t (G.matrix g)).mulVec
        (Set.range (tensorDerivative P (G.arity g) ((1 - P) * H * (1 - P))).mulVec) =
      Set.range (tensorDerivative P (G.arity g) ((1 - P) * H * (1 - P))).mulVec := by
  have hb := (native_kernel_four_blocks hP hsol hlin).2.2.2
  have hc := (native_derivative_kernel_iff _ _).mp hb g
  rw [tangent_eq_tensorDerivative] at hc
  have hu := replicated_isUnitary t (G.unitary g)
  exact BellProjectorTangentCore.image_range_eq_of_commute _ _ _ hu.2 hu.1 hc

/-- If every width group is projectively finite and there is no common
monomial frame, a traceless unary operator whose collective sum commutes
with every native gate must vanish. -/
theorem traceless_collective_eq_zero_residual {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) {Z : LocalMatrix 1}
    (ht : Matrix.trace Z = 0) (hc : CollectiveCommutes G 1 Z) : Z = 0 := by
  obtain ⟨c, rfl⟩ := collective_scalar_of_no_conservation
    (noUnaryConservation_of_not_monomial hf hm) hc
  have hc0 : c = 0 := by
    simpa [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_fin, Bits] using ht
  simp [hc0]

/-- Outside the product and common monomial classes, a real subspace
of traceless Hermitian unary operators vanishes if every native conjugation
preserves its site span. -/
theorem residual_siteSpace_eq_bot {G : GateLibrary}
    (hm : ¬ SatisfiesMonomialCondition G) (hp : ¬ SatisfiesProductCondition G)
    (L : Submodule ℝ UnaryMatrix)
    (hH : ∀ P ∈ L, Hermitian P) (ht : ∀ P ∈ L, Matrix.trace P = 0)
    (hn : ∀ g, (siteSpace L (G.arity g)).map (conjugationLinear (G.matrix g)) =
      siteSpace L (G.arity g)) : L = ⊥ := by
  by_contra hL
  exact (library_one_site_adjoint_rigidity G L hL hH ht hn).elim hm hp

end

end AdditiveDichotomyRebuild.BellProjectorTangents
