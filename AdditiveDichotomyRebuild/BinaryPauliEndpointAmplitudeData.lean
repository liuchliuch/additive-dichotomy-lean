import AdditiveDichotomyRebuild.PauliSamplingCoordinates
import AdditiveDichotomyRebuild.BinaryFramedEndpointAmplitudeData

/-! The actual eight fixed algebraic coefficients of a framed pure unary
density matrix in the normalized Hermitian Pauli basis. Their unit-disk
bound follows from the proved unary Parseval identity. -/
namespace AdditiveDichotomyRebuild.BinaryPauliEndpointAmplitude
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open CollectiveConservation PauliSamplingCoordinates MonomialCircuitEstimator
open BinaryComplexFixedPrecision (Numerator value pairCodec)
open BinaryAlgebraicComplexFixedPrecision (diskNumerator diskNumerator_safe)
open ProductSimulationError (roundedProduct)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def localFactor (V : UnaryFrame) (x : Bit) : UnaryState := fun b => star (V.matrix x b)

theorem localFactor_normalized (V : UnaryFrame) (x : Bit) : UnaryNormalized (localFactor V x) := by
  simpa only [UnaryNormalized,localFactor,Matrix.conjTranspose_apply] using
    (TensorFrameReflection.conjTranspose_isUnitary V.unitary).sum_norm_sq x

def entry (V : UnaryFrame) (x : Bit) (j : Fin 4) : ℂ := unaryCoordinates (localFactor V x) j

theorem unaryPauli_algebraic (j : Fin 4) : AlgebraicMatrix (unaryPauli j) := by
  fin_cases j
  · change AlgebraicMatrix (1 : Matrix Bit Bit ℂ)
    intro x y
    by_cases h : x = y
    · subst y; rw [Matrix.one_apply_eq]; exact isAlgebraic_one
    · rw [Matrix.one_apply_ne h]; exact isAlgebraic_zero
  · exact pauliBasis_algebraic 0
  · exact pauliBasis_algebraic 1
  · exact pauliBasis_algebraic 2

theorem rootTwo_algebraic : IsAlgebraic ℚ rootTwo := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [rootTwo_sq]
  exact isAlgebraic_natCast 2

theorem entry_algebraic (V : UnaryFrame) (hV : AlgebraicFrame V) (x : Bit) (j : Fin 4) :
    IsAlgebraic ℚ (entry V x j) := by
  have hb : AlgebraicMatrix (unaryBasis j) := by
    intro a b
    exact rootTwo_algebraic.inv.mul (unaryPauli_algebraic j a b)
  have hd : AlgebraicMatrix (density (localFactor V x)) := by
    intro a b
    exact (CollectiveConservation.algebraic_star (hV x a)).mul
      (CollectiveConservation.algebraic_star (CollectiveConservation.algebraic_star (hV x b)))
  change IsAlgebraic ℚ (∑ a : Bit, (unaryBasis j * density (localFactor V x)) a a)
  exact algebraic_finset_sum Finset.univ _ (fun a _ => (hb.mul hd) a a)

theorem entry_norm_le_one (V : UnaryFrame) (x : Bit) (j : Fin 4) : ‖entry V x j‖ ≤ 1 := by
  have h := unaryCoordinates_unit (localFactor V x) (localFactor_normalized V x)
  have hs := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) =>
    sq_nonneg ‖unaryCoordinates (localFactor V x) k‖) (Finset.mem_univ j)
  rw [h] at hs
  change ‖entry V x j‖ ^ 2 ≤ 1 at hs
  nlinarith [norm_nonneg (entry V x j)]

theorem endpointCoordinates_product (V : UnaryFrame) {n : ℕ} (x : Bits n) (p : Label n) :
    endpointCoordinates V x p = ∏ i, entry V (x i) (p i) := by
  unfold endpointCoordinates
  rw [framedEndpoint_eq_tensorState,coordinates_product]
  rfl

def entryNumerator (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    (x : Bit) (j : Fin 4) : Numerator :=
  diskNumerator (entry V x j) (entry_algebraic V hV x j) clock.length

theorem entryNumerator_safe (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    (x : Bit) (j : Fin 4) :
    ‖value (entryNumerator V hV clock x j) (clock.length+4)‖ ≤ 1 ∧
      ‖value (entryNumerator V hV clock x j) (clock.length+4) - entry V x j‖ ≤
        (2 : ℝ)^(-(clock.length : ℤ)) :=
  diskNumerator_safe _ _ (entry_norm_le_one V x j) clock

def endpointNumerator (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    {n : ℕ} (x : Bits n) (p : Label n) : Numerator :=
  roundedProduct (fun i => entryNumerator V hV clock (x i) (p i)) (clock.length+4)

theorem endpointNumerator_safe (V : UnaryFrame) (hV : AlgebraicFrame V) (clock : Binary)
    {n : ℕ} (x : Bits n) (p : Label n) :
    ‖value (endpointNumerator V hV clock x p) (clock.length+4)‖ ≤ 1 ∧
      ‖value (endpointNumerator V hV clock x p) (clock.length+4) - endpointCoordinates V x p‖ ≤
        2*(n:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  have h := ProductSimulationError.roundedProduct_error
    (fun i => entryNumerator V hV clock (x i) (p i)) (fun i => entry V (x i) (p i))
    (clock.length+4) ((2:ℝ)^(-(clock.length:ℤ)))
    (fun i => (entryNumerator_safe V hV clock (x i) (p i)).1)
    (fun i => entry_norm_le_one V (x i) (p i))
    (fun i => (entryNumerator_safe V hV clock (x i) (p i)).2)
  rw [← endpointCoordinates_product] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hb : 2/(2:ℝ)^(clock.length+4) ≤ (2:ℝ)^(-(clock.length:ℤ)) := by
    simp only [zpow_neg,zpow_natCast,pow_add]
    norm_num
    have ht : (0:ℝ)<2^clock.length := by positivity
    field_simp
    norm_num
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

end
end AdditiveDichotomyRebuild.BinaryPauliEndpointAmplitude
