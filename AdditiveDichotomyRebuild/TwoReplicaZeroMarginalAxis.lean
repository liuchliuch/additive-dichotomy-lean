import AdditiveDichotomyRebuild.TwoReplicaUnitaryRigidity

/-!
# An actual zero Gram channel transfers a normalized second-replica axis

The actual Pauli cofactor/common-factor result is
assembled here, including zero common factors, normalization, the
common-right commutator reduction, and the actual first-factor commutant.
No common axis or conjugated-commutant witness is an input.
-/

namespace AdditiveDichotomyRebuild.TwoReplicaZeroMarginalAxis

open GateSemantics TwoReplicaUnitaryRigidity
open OneSitePauliAlgebra hiding UnaryMatrix
open CommonUnaryFrame TensorFrameReflection
open scoped BigOperators Matrix

noncomputable section

def vector (v : Fin 3 → ℝ) : Coordinates := ⟨v 0, v 1, v 2⟩
def values (v : Coordinates) : Fin 3 → ℝ := ![v.x, v.y, v.z]

@[simp] theorem vector_values (v : Coordinates) : vector (values v) = v := by
  cases v
  rfl

@[simp] theorem values_vector (v : Fin 3 → ℝ) : values (vector v) = v := by
  funext i
  fin_cases i <;> rfl

def outerCoefficients (u v : Fin 3 → ℝ) : CorrelationMatrix := fun i j => u i * v j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zeroMarginalForm_outer (b u v : Fin 3 → ℝ) :
    zeroMarginalForm b (outerCoefficients u v) =
      rightFactorForm (vector b) (vector u) (vector v) := by
  ext i j
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, c⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases c <;>
    apply Complex.ext <;>
    simp [zeroMarginalForm, outerCoefficients, rightFactorForm, secondLift,
      TwoReplicaUnitaryRigidity.pairTensor, sigma, PauliSamplingCoordinates.unaryPauli,
      vector, axis, matrix, pauliX, pauliY, pauliZ, Fin.sum_univ_succ,
      Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.mul_re, Complex.mul_im] <;> ring

theorem conjugated_axis_outer_decomposition {T : PairMatrix} (hT : IsUnitary T)
    (hzero : ∀ v : Fin 3 → ℝ, channelGram T (coordinatesAxis v) = 0)
    (v a q : Fin 3 → ℝ)
    (hfactor : ∀ i j, correlation (conjugatedAxisLinear T v) i j = a i * q j) :
    ∃ b : Coordinates,
      conjugatedAxisLinear T v = rightFactorForm b (vector a) (vector q) := by
  have hm : marginal (conjugatedAxisLinear T v) = 0 :=
    (channelGram_zero_iff T (coordinatesAxis v)).mp (hzero v)
  have he := zero_marginal_hermitian_expansion (conjugatedAxis_hermitian T v) hm
  have hc : correlation (conjugatedAxisLinear T v) = outerCoefficients a q := by
    ext i j
    exact hfactor i j
  rw [hc, zeroMarginalForm_outer] at he
  exact ⟨_, he⟩

theorem marginal_conjugated_commutator {T : PairMatrix} (hT : IsUnitary T)
    (X Y : UnaryMatrix) :
    marginal ((T * firstLift X * T.conjTranspose) * (T * firstLift Y * T.conjTranspose) -
      (T * firstLift Y * T.conjTranspose) * (T * firstLift X * T.conjTranspose)) =
      channel T (X * Y - Y * X) := by
  rw [conjugate_product hT, conjugate_product hT, ← sub_mul, ← mul_sub,
    ← firstLift_mul, ← firstLift_mul, ← firstLift_sub]
  rfl

theorem zero_gram_conjugated_commutator_marginal {T : PairMatrix} (hT : IsUnitary T)
    (hzero : ∀ v : Fin 3 → ℝ, channelGram T (coordinatesAxis v) = 0)
    (v w : Fin 3 → ℝ) :
    marginal (conjugatedAxisLinear T v * conjugatedAxisLinear T w -
      conjugatedAxisLinear T w * conjugatedAxisLinear T v) = 0 := by
  change marginal ((T * firstLift (coordinatesAxis v) * T.conjTranspose) *
    (T * firstLift (coordinatesAxis w) * T.conjTranspose) -
    (T * firstLift (coordinatesAxis w) * T.conjTranspose) *
    (T * firstLift (coordinatesAxis v) * T.conjTranspose)) = 0
  rw [marginal_conjugated_commutator hT]
  change channel T (commutator (matrix 0 (vector v)) (matrix 0 (vector w))) = 0
  rw [matrix_commutator]
  change channelLinear T ((2 * Complex.I) • axis (cross (vector v) (vector w))) = 0
  rw [map_smul]
  have hz := (channelGram_zero_iff T (coordinatesAxis (values (cross (vector v) (vector w))))).mp
    (hzero (values (cross (vector v) (vector w))))
  change channel T (axis (vector (values (cross (vector v) (vector w))))) = 0 at hz
  rw [vector_values] at hz
  change (2 * Complex.I) • channel T (axis (cross (vector v) (vector w))) = 0
  rw [hz, smul_zero]

def chosenUnitVector (u : Coordinates) : Coordinates := by
  classical
  exact if u = zeroCoordinates then north else normalizedCoordinates u

theorem chosenUnitVector_norm (u : Coordinates) : normSq (chosenUnitVector u) = 1 := by
  classical
  by_cases h : u = zeroCoordinates
  · simp [chosenUnitVector, h]
  · simp only [chosenUnitVector, if_neg h]
    exact normSq_normalized h

theorem chosenUnitVector_cross (u : Coordinates) :
    cross (chosenUnitVector u) u = zeroCoordinates := by
  classical
  by_cases h : u = zeroCoordinates
  · simp [chosenUnitVector, h]
  · simp [chosenUnitVector, h, cross_normalized_left]

theorem first_axis_commutes_rightFactor {p a : Coordinates}
    (hpa : cross p a = zeroCoordinates) (b q : Coordinates) :
    firstLift (axis p) * rightFactorForm b a q =
      rightFactorForm b a q * firstLift (axis p) := by
  have ha := (axis_commute_iff_cross_zero p a).mpr hpa
  simp only [rightFactorForm, firstLift, secondLift, mul_add, add_mul,
    TwoReplicaUnitaryRigidity.pairTensor_mul, one_mul, mul_one, ha]

theorem common_left_normalized_axis {T : PairMatrix} (hT : IsUnitary T)
    (hzero : ∀ v : Fin 3 → ℝ, channelGram T (coordinatesAxis v) = 0)
    (u : Fin 3 → ℝ)
    (hleft : ∀ v : Fin 3 → ℝ, ∃ w : Fin 3 → ℝ, ∀ i j,
      correlation (conjugatedAxisLinear T v) i j = u i * w j) :
    ∃ P : UnaryMatrix, IsUnaryAxis P ∧ ∀ v : Fin 3 → ℝ,
      firstLift P * conjugatedAxisLinear T v = conjugatedAxisLinear T v * firstLift P := by
  let p := chosenUnitVector (vector u)
  refine ⟨axis p, (isUnaryAxis_iff _).mpr ⟨p, chosenUnitVector_norm _, rfl⟩, ?_⟩
  intro v
  obtain ⟨w, hw⟩ := hleft v
  obtain ⟨b, hb⟩ := conjugated_axis_outer_decomposition hT hzero v u w hw
  rw [hb]
  exact first_axis_commutes_rightFactor (chosenUnitVector_cross _) b (vector w)

/-- The common-right alternative also supplies a uniform left axis.
The zero right factor and the all-zero left family are handled explicitly. -/
theorem common_right_normalized_axis {T : PairMatrix} (hT : IsUnitary T)
    (hzero : ∀ v : Fin 3 → ℝ, channelGram T (coordinatesAxis v) = 0)
    (q : Fin 3 → ℝ)
    (hright : ∀ v : Fin 3 → ℝ, ∃ a : Fin 3 → ℝ, ∀ i j,
      correlation (conjugatedAxisLinear T v) i j = a i * q j) :
    ∃ P : UnaryMatrix, IsUnaryAxis P ∧ ∀ v : Fin 3 → ℝ,
      firstLift P * conjugatedAxisLinear T v = conjugatedAxisLinear T v * firstLift P := by
  classical
  by_cases hq : vector q = zeroCoordinates
  · apply common_left_normalized_axis hT hzero (fun _ => 0)
    intro v
    obtain ⟨a, ha⟩ := hright v
    refine ⟨fun _ => 0, ?_⟩
    intro i j
    have hqj : q j = 0 := by
      fin_cases j
      · exact congrArg Coordinates.x hq
      · exact congrArg Coordinates.y hq
      · exact congrArg Coordinates.z hq
    simp [ha i j, hqj]
  · choose a ha using hright
    have hdecomp : ∀ v : Fin 3 → ℝ, ∃ b : Coordinates,
        conjugatedAxisLinear T v = rightFactorForm b (vector (a v)) (vector q) := by
      intro v
      exact conjugated_axis_outer_decomposition hT hzero v (a v) q (ha v)
    choose b hb using hdecomp
    have hcross (v w : Fin 3 → ℝ) :
        cross (vector (a v)) (vector (a w)) = zeroCoordinates := by
      apply common_right_cross_zero hq
      rw [← hb v, ← hb w]
      exact zero_gram_conjugated_commutator_marginal hT hzero v w
    by_cases hn : ∃ v : Fin 3 → ℝ, vector (a v) ≠ zeroCoordinates
    · obtain ⟨v0, hv0⟩ := hn
      let p := normalizedCoordinates (vector (a v0))
      refine ⟨axis p, (isUnaryAxis_iff _).mpr
        ⟨p, normSq_normalized hv0, rfl⟩, ?_⟩
      intro v
      rw [hb v]
      apply first_axis_commutes_rightFactor
      simp only [p, cross_normalized_left, hcross, scale_zeroCoordinates]
    · push Not at hn
      refine ⟨pauliZ, (isUnaryAxis_iff _).mpr ⟨north, north_normSq, axis_north.symm⟩, ?_⟩
      intro v
      rw [hb v, hn v, ← axis_north]
      exact first_axis_commutes_rightFactor (cross_zero_right north) (b v) (vector q)

/-- A normalized commuting first axis is derived from the actual zero Gram
channel, including every degenerate coefficient-space possibility. -/
theorem zero_gram_has_commuting_first_axis {T : PairMatrix} (hT : IsUnitary T)
    (hzero : ∀ v : Fin 3 → ℝ, channelGram T (coordinatesAxis v) = 0) :
    ∃ P : UnaryMatrix, IsUnaryAxis P ∧ ∀ v : Fin 3 → ℝ,
      firstLift P * conjugatedAxisLinear T v = conjugatedAxisLinear T v * firstLift P := by
  rcases zero_gram_correlation_common_factor hT hzero with ⟨u, hu⟩ | ⟨q, hq⟩
  · exact common_left_normalized_axis hT hzero u hu
  · exact common_right_normalized_axis hT hzero q hq

/-! ## Pulling back the commutant produces an actual second-replica axis -/

theorem pair_conjugation_inverse {T : PairMatrix} (hT : IsUnitary T) (X : PairMatrix) :
    T.conjTranspose * (T * X * T.conjTranspose) * T = X := by
  calc
    T.conjTranspose * (T * X * T.conjTranspose) * T =
        (T.conjTranspose * T) * X * (T.conjTranspose * T) := by noncomm_ring
    _ = X := by rw [hT.1]; simp

theorem pulled_axis_commutes_first {T : PairMatrix} (hT : IsUnitary T)
    (P X : UnaryMatrix)
    (h : firstLift P * (T * firstLift X * T.conjTranspose) =
      (T * firstLift X * T.conjTranspose) * firstLift P) :
    (T.conjTranspose * firstLift P * T) * firstLift X =
      firstLift X * (T.conjTranspose * firstLift P * T) := by
  have hc := congrArg (fun Y : PairMatrix => T.conjTranspose * Y * T) h
  have hmul (A B : PairMatrix) :
      T.conjTranspose * (A * B) * T =
        (T.conjTranspose * A * T) * (T.conjTranspose * B * T) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      (conjugate_product (conjTranspose_isUnitary hT) A B).symm
  rw [hmul (firstLift P) (T * firstLift X * T.conjTranspose),
    hmul (T * firstLift X * T.conjTranspose) (firstLift P),
    pair_conjugation_inverse hT] at hc
  exact hc

theorem secondLift_adjoint (Q : UnaryMatrix) :
    secondLift Q.conjTranspose = (secondLift Q).conjTranspose := by
  simp [secondLift, TwoReplicaUnitaryRigidity.pairTensor_adjoint]

theorem trace_secondLift (Q : UnaryMatrix) :
    Matrix.trace (secondLift Q) = 2 * Matrix.trace Q := by
  rw [secondLift, trace_pairTensor]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- This is the source's normalized equation
T (I tensor Q) T† = P tensor I, with both actual unary Pauli axes derived. -/
theorem zero_gram_transfers_second_axis {T : PairMatrix} (hT : IsUnitary T)
    (hzero : ∀ v : Fin 3 → ℝ, channelGram T (coordinatesAxis v) = 0) :
    ∃ P Q : UnaryMatrix, IsUnaryAxis P ∧ IsUnaryAxis Q ∧
      T * secondLift Q * T.conjTranspose = firstLift P := by
  obtain ⟨P, hP, hcomm⟩ := zero_gram_has_commuting_first_axis hT hzero
  have hPH : P.conjTranspose = P := hP.1
  have hx : coordinatesAxis ![1, 0, 0] = pauliX := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [coordinatesAxis, axis, matrix, pauliX]
  have hz : coordinatesAxis ![0, 0, 1] = pauliZ := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [coordinatesAxis, axis, matrix, pauliZ]
  let W := T.conjTranspose * firstLift P * T
  have hWX : W * firstLift pauliX = firstLift pauliX * W := by
    apply pulled_axis_commutes_first hT P pauliX
    simpa only [conjugatedAxisLinear, LinearMap.coe_mk, AddHom.coe_mk, hx] using
      hcomm ![1, 0, 0]
  have hWZ : W * firstLift pauliZ = firstLift pauliZ * W := by
    apply pulled_axis_commutes_first hT P pauliZ
    simpa only [conjugatedAxisLinear, LinearMap.coe_mk, AddHom.coe_mk, hz] using
      hcomm ![0, 0, 1]
  let Q : UnaryMatrix := fun i j => W (0, i) (0, j)
  have hWQ : W = secondLift Q := firstFactor_commutant W hWX hWZ
  have hWH : W.conjTranspose = W := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← firstLift_adjoint, hPH, Matrix.mul_assoc]
  have hQH : Q.conjTranspose = Q := by
    apply secondLift_injective
    rw [secondLift_adjoint, ← hWQ, hWH]
  have htraceW : Matrix.trace W = 0 := by
    have h := trace_unitary_conjugation (conjTranspose_isUnitary hT) (firstLift P)
    simpa only [Matrix.conjTranspose_conjTranspose, trace_firstLift, hP.2.1, mul_zero]
      using h
  have htraceQ : Matrix.trace Q = 0 := by
    have h := congrArg Matrix.trace hWQ
    rw [htraceW, trace_secondLift] at h
    linear_combination -(1 / 2 : ℂ) * h
  have hPu : IsUnitary P := by
    constructor <;> simpa only [hPH] using hP.2.2
  have hWu : IsUnitary W :=
    ((conjTranspose_isUnitary hT).mul (pairTensor_unitary hPu isUnitary_one)).mul hT
  have hQu : IsUnitary Q := (secondLift_unitary_iff Q).mp (hWQ ▸ hWu)
  refine ⟨P, Q, hP, ⟨hQH, htraceQ, ?_⟩, ?_⟩
  · simpa only [hQH] using hQu.1
  · rw [← hWQ]
    have h := pair_conjugation_inverse (conjTranspose_isUnitary hT) (firstLift P)
    simpa only [Matrix.conjTranspose_conjTranspose] using h

end
end AdditiveDichotomyRebuild.TwoReplicaZeroMarginalAxis
