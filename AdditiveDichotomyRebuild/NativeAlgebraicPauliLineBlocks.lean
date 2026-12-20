import AdditiveDichotomyRebuild.NativeAlgebraicPauliLineSlices

/-! Recovery of an original unary Pauli line from actual algebraic
operator blocks. The identity part is removed by the literal unary trace;
the resulting nonzero scalar multiple is an actual slice of the supplied
operator, not a caller-supplied algebraic basis for its coefficient line. -/
namespace AdditiveDichotomyRebuild.NativeAlgebraicPauliLine
open GateSemantics CollectiveConservation PortTensorFactorization
open OneSitePauliAlgebra hiding UnaryMatrix
open LocalPauliLineClassification
open PortLocalAxisGeometry
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def tracelessPart (M : UnaryMatrix) : UnaryMatrix :=
  M - (Matrix.trace M / 2) • (1 : UnaryMatrix)

theorem algebraic_trace (M : UnaryMatrix) (hM : AlgebraicMatrix M) :
    IsAlgebraic ℚ (Matrix.trace M) :=
  algebraic_finset_sum Finset.univ (fun i => M i i) (fun i _ => hM i i)

theorem tracelessPart_algebraic (M : UnaryMatrix) (hM : AlgebraicMatrix M) :
    AlgebraicMatrix (tracelessPart M) := by
  have htwo : IsAlgebraic ℚ (2 : ℂ) := by
    convert (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ)).add isAlgebraic_one using 1 <;> norm_num
  have ha : IsAlgebraic ℚ (Matrix.trace M / 2) :=
    by simpa only [div_eq_mul_inv] using
      (algebraic_trace M hM).mul htwo.inv
  intro i j
  apply (hM i j).sub
  change IsAlgebraic ℚ ((Matrix.trace M / 2) * (1 : UnaryMatrix) i j)
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.one_apply_eq,mul_one] using ha
  · simp only [Matrix.one_apply_ne hij,mul_zero]
    exact isAlgebraic_zero

theorem tracelessPart_scalar_axis (P : UnaryMatrix) (ht : Matrix.trace P = 0)
    (a b : ℂ) : tracelessPart (a • (1 : UnaryMatrix) + b • P) = b • P := by
  have htrace : Matrix.trace (a • (1 : UnaryMatrix) + b • P) = 2*a := by
    simp only [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,ht,
      smul_eq_mul,mul_zero,add_zero]
    ring
  unfold tracelessPart
  rw [htrace]
  norm_num

/-- A nonzero algebraic coefficient on a real Pauli line makes the
original normalized axis algebraic. No algebraicity of its unknown real
coefficient or of its original Bloch coordinates is an assumption. -/
theorem algebraic_axis_of_line {M P : UnaryMatrix} (hMa : AlgebraicMatrix M)
    (hM : M ≠ 0) (hP : IsUnaryAxis P) (hline : InRealLine M P) :
    AlgebraicMatrix P := by
  obtain ⟨a,ha⟩ := hline
  have hane : (a : ℂ) ≠ 0 := by
    intro he
    exact hM (by rw [ha,he,zero_smul])
  exact (algebraic_involution_of_slice P M hP.2.2 a hane ha hMa).2

/-- Removing the scalar part of an actual algebraic unary block recovers
its original Pauli axis whenever that block is not itself scalar. -/
theorem algebraic_axis_of_nonscalar_plane {M P : UnaryMatrix}
    (hMa : AlgebraicMatrix M) (hP : IsUnaryAxis P)
    (hplane : ∃ a b : ℂ, M = a • (1 : UnaryMatrix) + b • P)
    (hn : ¬ ∃ a : ℂ, M = a • (1 : UnaryMatrix)) : AlgebraicMatrix P := by
  obtain ⟨a,b,hM⟩ := hplane
  have hb : b ≠ 0 := by
    intro he
    exact hn ⟨a,by simpa [he] using hM⟩
  have hslice : tracelessPart M = b • P := by
    rw [hM]
    exact tracelessPart_scalar_axis P hP.2.1 a b
  exact (algebraic_involution_of_slice P (tracelessPart M) hP.2.2 b hb hslice
    (tracelessPart_algebraic M hMa)).2

/-- The actual unary block with the complementary input/output strings
fixed. No choice of a Schmidt basis enters this construction. -/
def unaryBlock {α : Type*} (T : Matrix (Bit × α) (Bit × α) ℂ) (x y : α) : UnaryMatrix :=
  fun b c => T (b,x) (c,y)

theorem unaryBlock_algebraic {α : Type*} (T : Matrix (Bit × α) (Bit × α) ℂ)
    (hT : AlgebraicMatrix T) (x y : α) : AlgebraicMatrix (unaryBlock T x y) :=
  fun b c => hT (b,x) (c,y)

/-- Source-facing one-port recovery from the original algebraic operator.
An actual nonscalar block supplies the original axis in an identity/axis
coefficient plane. The line basis itself need not be algebraic a priori. -/
theorem port_axis_algebraic {n : ℕ} (T : QubitMatrix n) (hTa : AlgebraicMatrix T)
    (i : Fin n) (P : UnaryMatrix) (hP : IsUnaryAxis P)
    (hplane : ∀ x y : PortBits i,
      ∃ a b : ℂ, unaryBlock (portMatrix i T) x y = a • (1 : UnaryMatrix) + b • P)
    (hn : ∃ x y : PortBits i,
      ¬ ∃ a : ℂ, unaryBlock (portMatrix i T) x y = a • (1 : UnaryMatrix)) :
    AlgebraicMatrix P := by
  obtain ⟨x,y,hn⟩ := hn
  apply algebraic_axis_of_nonscalar_plane
    (M := unaryBlock (portMatrix i T) x y) ?_ hP (hplane x y) hn
  intro b c
  exact hTa _ _

end
end AdditiveDichotomyRebuild.NativeAlgebraicPauliLine
