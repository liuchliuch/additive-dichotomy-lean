import AdditiveDichotomyRebuild.TensorFrameReflection

/-!
# Preservation of pure product states under tensor squaring

A matrix preserves pure product states if and only if its tensor square
does. In the reverse direction, normalization and a nonzero slice recover
a product state from its tensor square. `IsPureProductState` allows an
arbitrary global phase of unit modulus.

The matrix equivalence requires no unitarity assumption and includes arity
zero. The corresponding statement for `tensorSquareLibrary` also covers
the empty library.
-/

namespace AdditiveDichotomyRebuild.TensorProductReflection

open GateSemantics TensorMonomialReflection TensorFrameReflection
open scoped BigOperators

noncomputable section

/-! ## Literal consecutive-block tensor states -/

/-- A tensor of two possibly different states, in the same ordered blocks
used by `tensorSquareQubits`. The state factors need not be normalized. -/
def blockTensor {n m : ℕ} (ψ : State n) (φ : State m) : State (n + m) :=
  fun x => ψ (splitBits x).1 * φ (splitBits x).2

@[simp] theorem blockTensor_joinBits {n m : ℕ} (ψ : State n) (φ : State m)
    (x : Bits n) (y : Bits m) :
    blockTensor ψ φ (joinBits (x, y)) = ψ x * φ y := by
  simp only [blockTensor, splitBits_joinBits]

/-- Splitting the local factors does not change the product or its phase. -/
theorem tensorState_split {n m : ℕ} (v : Fin (n + m) → UnaryState) :
    tensorState v = blockTensor
      (tensorState (fun i : Fin n => v (leftIndex i)))
      (tensorState (fun j : Fin m => v (rightIndex j))) := by
  funext x
  exact prod_fin_blocks (fun i => v i (x i))

theorem tensorState_joinBits {n m : ℕ} (v : Fin (n + m) → UnaryState)
    (x : Bits n) (y : Bits m) :
    tensorState v (joinBits (x, y)) =
      tensorState (fun i : Fin n => v (leftIndex i)) x *
      tensorState (fun j : Fin m => v (rightIndex j)) y := by
  rw [tensorState_split, blockTensor_joinBits]

/-- Concatenation uses the already constructed physical-wire split, rather
than an arbitrary equivalence between sets of equal cardinality. -/
def joinUnaryStates {n m : ℕ} (v : Fin n → UnaryState)
    (w : Fin m → UnaryState) : Fin (n + m) → UnaryState :=
  fun i => Sum.elim v w (splitIndex i)

@[simp] theorem joinUnaryStates_leftIndex {n m : ℕ}
    (v : Fin n → UnaryState) (w : Fin m → UnaryState) (i : Fin n) :
    joinUnaryStates v w (leftIndex i) = v i := by
  simp only [joinUnaryStates, splitIndex_leftIndex, Sum.elim_inl]

@[simp] theorem joinUnaryStates_rightIndex {n m : ℕ}
    (v : Fin n → UnaryState) (w : Fin m → UnaryState) (j : Fin m) :
    joinUnaryStates v w (rightIndex j) = w j := by
  simp only [joinUnaryStates, splitIndex_rightIndex, Sum.elim_inr]

theorem tensorState_joinUnaryStates {n m : ℕ}
    (v : Fin n → UnaryState) (w : Fin m → UnaryState) :
    tensorState (joinUnaryStates v w) = blockTensor (tensorState v) (tensorState w) := by
  rw [tensorState_split]
  simp only [joinUnaryStates_leftIndex, joinUnaryStates_rightIndex]

theorem joinUnaryStates_normalized {n m : ℕ}
    {v : Fin n → UnaryState} {w : Fin m → UnaryState}
    (hv : ∀ i, UnaryNormalized (v i)) (hw : ∀ j, UnaryNormalized (w j)) :
    ∀ i, UnaryNormalized (joinUnaryStates v w i) := by
  intro i
  rcases hs : splitIndex i with j | j
  · simpa only [joinUnaryStates, hs, Sum.elim_inl] using hv j
  · simpa only [joinUnaryStates, hs, Sum.elim_inr] using hw j

/-! ## Finite squared-norm identities, including empty wire sets -/

/-- This is the Euclidean squared norm, not the supremum norm of a Pi type. -/
def stateNormSq {n : ℕ} (ψ : State n) : ℝ :=
  ∑ x : Bits n, ‖ψ x‖ ^ 2

theorem stateNormSq_nonneg {n : ℕ} (ψ : State n) : 0 ≤ stateNormSq ψ := by
  exact Finset.sum_nonneg (fun x _ => sq_nonneg (‖ψ x‖))

/-- Proved by finite-product induction to keep the norm/product interchange
explicit. The empty product has squared norm one. -/
theorem norm_sq_prod {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ‖∏ i : ι, f i‖ ^ 2 = ∏ i : ι, ‖f i‖ ^ 2 := by
  classical
  have h : ∀ s : Finset ι, ‖∏ i ∈ s, f i‖ ^ 2 = ∏ i ∈ s, ‖f i‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        simp only [Finset.prod_insert hi, norm_mul, mul_pow, ih]
  exact h Finset.univ

/-- Finite distributivity sums over every complete computational string.
At zero wires that sum has one term, not zero terms. -/
theorem stateNormSq_tensorState {n : ℕ} (v : Fin n → UnaryState) :
    stateNormSq (tensorState v) = ∏ i : Fin n, ∑ b : Bit, ‖v i b‖ ^ 2 := by
  classical
  simp only [stateNormSq, tensorState, norm_sq_prod]
  rw [Fintype.prod_sum]

theorem stateNormSq_tensorState_of_normalized {n : ℕ}
    {v : Fin n → UnaryState} (hv : ∀ i, UnaryNormalized (v i)) :
    stateNormSq (tensorState v) = 1 := by
  rw [stateNormSq_tensorState]
  calc
    (∏ i : Fin n, ∑ b : Bit, ‖v i b‖ ^ 2) = ∏ _i : Fin n, (1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hv i
    _ = 1 := by simp

theorem stateNormSq_scale {n : ℕ} (c : ℂ) (ψ : State n) :
    stateNormSq (fun x => c * ψ x) = ‖c‖ ^ 2 * stateNormSq ψ := by
  simp only [stateNormSq, norm_mul, mul_pow, Finset.mul_sum]

theorem stateNormSq_blockTensor {n m : ℕ} (ψ : State n) (φ : State m) :
    stateNormSq (blockTensor ψ φ) = stateNormSq ψ * stateNormSq φ := by
  classical
  calc
    stateNormSq (blockTensor ψ φ) =
        ∑ p : Bits n × Bits m, ‖ψ p.1 * φ p.2‖ ^ 2 :=
      sum_equiv (bitsBlockEquiv n m) (fun p => ‖ψ p.1 * φ p.2‖ ^ 2)
    _ = stateNormSq ψ * stateNormSq φ := by
      rw [Fintype.sum_prod_type]
      simp only [stateNormSq, norm_mul, mul_pow]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]

theorem stateNormSq_eq_one_of_isPureProductState {n : ℕ} {ψ : State n}
    (hψ : IsPureProductState ψ) : stateNormSq ψ = 1 := by
  rcases hψ with ⟨v, phase, hv, hphase, rfl⟩
  rw [stateNormSq_scale, stateNormSq_tensorState_of_normalized hv, hphase]
  norm_num

theorem real_eq_one_of_nonneg_sq_eq_one {a : ℝ} (ha : 0 ≤ a)
    (h : a ^ 2 = 1) : a = 1 := by
  have hfactor : (a - 1) * (a + 1) = 0 := by nlinarith [h]
  rcases mul_eq_zero.mp hfactor with hm | hp
  · linarith
  · linarith

/-- The square's normalization forces the factor's normalization, without
any assumption that the state was produced by a unitary. -/
theorem stateNormSq_eq_one_of_blockTensor_self {n : ℕ} {ψ : State n}
    (h : stateNormSq (blockTensor ψ ψ) = 1) : stateNormSq ψ = 1 := by
  rw [stateNormSq_blockTensor] at h
  apply real_eq_one_of_nonneg_sq_eq_one (stateNormSq_nonneg ψ)
  simpa only [pow_two] using h

/-- A normalized finite state supplies an actual nonzero coordinate for
the contraction argument. This also covers the sole coordinate at n = 0. -/
theorem exists_nonzero_of_stateNormSq_eq_one {n : ℕ} {ψ : State n}
    (hψ : stateNormSq ψ = 1) : ∃ x, ψ x ≠ 0 := by
  classical
  by_contra h
  have hz : ∀ x, ψ x = 0 := by simpa only [not_exists, not_not] using h
  have hzero : stateNormSq ψ = 0 := by simp [stateNormSq, hz]
  linarith

/-- Normalization upgrades a scalar multiple of normalized local factors
to a pure product with an explicit unit phase. It never sets that phase to 1. -/
theorem isPureProductState_of_normalized_scale {n : ℕ} {ψ : State n}
    (hψ : stateNormSq ψ = 1) (v : Fin n → UnaryState) (phase : ℂ)
    (hv : ∀ i, UnaryNormalized (v i))
    (heq : ψ = fun x => phase * tensorState v x) : IsPureProductState ψ := by
  have hphase : ‖phase‖ ^ 2 = 1 := by
    rw [heq, stateNormSq_scale, stateNormSq_tensorState_of_normalized hv, mul_one] at hψ
    exact hψ
  exact ⟨v, phase, hv,
    real_eq_one_of_nonneg_sq_eq_one (norm_nonneg phase) hphase, heq⟩

/-! ## Preservation and reflection for actual product states -/

theorem isPureProductState_tensorState {n : ℕ} {v : Fin n → UnaryState}
    (hv : ∀ i, UnaryNormalized (v i)) : IsPureProductState (tensorState v) := by
  refine ⟨v, 1, hv, by simp, ?_⟩
  funext x
  simp

theorem isPureProductState_blockTensor {n m : ℕ} {ψ : State n} {φ : State m}
    (hψ : IsPureProductState ψ) (hφ : IsPureProductState φ) :
    IsPureProductState (blockTensor ψ φ) := by
  rcases hψ with ⟨v, phase, hv, hphase, rfl⟩
  rcases hφ with ⟨w, phase', hw, hphase', rfl⟩
  refine ⟨joinUnaryStates v w, phase * phase', joinUnaryStates_normalized hv hw,
    by simp only [norm_mul, hphase, hphase', one_mul], ?_⟩
  rw [tensorState_joinUnaryStates]
  funext x
  dsimp only [blockTensor]
  ring

/-- A nonzero right coordinate is sliced off. The quotient phase may be
different from the square's phase; its unit norm is derived from normalization. -/
theorem isPureProductState_of_blockTensor_self {n : ℕ} {ψ : State n}
    (h : IsPureProductState (blockTensor ψ ψ)) : IsPureProductState ψ := by
  have hnorm : stateNormSq ψ = 1 :=
    stateNormSq_eq_one_of_blockTensor_self (stateNormSq_eq_one_of_isPureProductState h)
  obtain ⟨y, hy⟩ := exists_nonzero_of_stateNormSq_eq_one hnorm
  rcases h with ⟨v, phase, hv, hphase, heq⟩
  let vL : Fin n → UnaryState := fun i => v (leftIndex i)
  let vR : Fin n → UnaryState := fun i => v (rightIndex i)
  let c : ℂ := phase * tensorState vR y / ψ y
  have hscale : ψ = fun x => c * tensorState vL x := by
    funext x
    have hs : ψ x * ψ y = phase * (tensorState vL x * tensorState vR y) := by
      have hs' := congrFun heq (joinBits (x, y))
      simpa only [blockTensor_joinBits, tensorState_joinBits, vL, vR] using hs'
    calc
      ψ x = (phase * (tensorState vL x * tensorState vR y)) / ψ y :=
        (eq_div_iff hy).mpr hs
      _ = c * tensorState vL x := by
        dsimp only [c]
        ring
  exact isPureProductState_of_normalized_scale hnorm vL c
    (fun i => hv (leftIndex i)) hscale

/-- No nonzero-state or normalized-state hypothesis is silently supplied:
the left side itself forces both, even at zero arity. -/
theorem isPureProductState_blockTensor_self_iff {n : ℕ} (ψ : State n) :
    IsPureProductState (blockTensor ψ ψ) ↔ IsPureProductState ψ :=
  ⟨isPureProductState_of_blockTensor_self, fun h => isPureProductState_blockTensor h h⟩

/-- Every product state on the two blocks splits into product states on
the individual blocks. Its global phase is assigned to the left block,
which remains meaningful when that block has no wires. -/
theorem isPureProductState_block_decomposition {n m : ℕ} {ξ : State (n + m)}
    (hξ : IsPureProductState ξ) :
    ∃ (ψ : State n) (φ : State m),
      IsPureProductState ψ ∧ IsPureProductState φ ∧ ξ = blockTensor ψ φ := by
  rcases hξ with ⟨v, phase, hv, hphase, heq⟩
  let vL : Fin n → UnaryState := fun i => v (leftIndex i)
  let vR : Fin m → UnaryState := fun i => v (rightIndex i)
  refine ⟨(fun x => phase * tensorState vL x), tensorState vR, ?_, ?_, ?_⟩
  · exact ⟨vL, phase, (fun i => hv (leftIndex i)), hphase, rfl⟩
  · exact isPureProductState_tensorState (fun j => hv (rightIndex j))
  · rw [heq, tensorState_split]
    funext x
    dsimp only [blockTensor, vL, vR]
    ring

/-! ## Exact action of U tensor U, and the genuine library P condition -/

/-- The two independent input strings are summed once each. There is no
normalization factor, projective equality, or implicit use of unitarity. -/
theorem applyMatrix_tensorSquareQubits_blockTensor {n : ℕ}
    (U : QubitMatrix n) (ψ φ : State n) :
    applyMatrix (tensorSquareQubits U) (blockTensor ψ φ) =
      blockTensor (applyMatrix U ψ) (applyMatrix U φ) := by
  classical
  funext y
  change
    (∑ x : Bits (n + n),
      (U (splitBits y).1 (splitBits x).1 * U (splitBits y).2 (splitBits x).2) *
        (ψ (splitBits x).1 * φ (splitBits x).2)) =
      (∑ a : Bits n, U (splitBits y).1 a * ψ a) *
        (∑ b : Bits n, U (splitBits y).2 b * φ b)
  calc
    (∑ x : Bits (n + n),
      (U (splitBits y).1 (splitBits x).1 * U (splitBits y).2 (splitBits x).2) *
        (ψ (splitBits x).1 * φ (splitBits x).2)) =
        ∑ p : Bits n × Bits n,
          (U (splitBits y).1 p.1 * U (splitBits y).2 p.2) * (ψ p.1 * φ p.2) :=
      sum_equiv (bitsBlockEquiv n n)
        (fun p => (U (splitBits y).1 p.1 * U (splitBits y).2 p.2) * (ψ p.1 * φ p.2))
    _ = (∑ a : Bits n, U (splitBits y).1 a * ψ a) *
          (∑ b : Bits n, U (splitBits y).2 b * φ b) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      ring

/-- Reflection only tests a doubled input, but preservation is proved on
ALL product inputs on the doubled register, not only repeated inputs. -/
theorem preservesPureProducts_tensorSquareQubits_iff {n : ℕ} (U : QubitMatrix n) :
    PreservesPureProducts (tensorSquareQubits U) ↔ PreservesPureProducts U := by
  constructor
  · intro hU ψ hψ
    have hout := hU (blockTensor ψ ψ) (isPureProductState_blockTensor hψ hψ)
    rw [applyMatrix_tensorSquareQubits_blockTensor] at hout
    exact isPureProductState_of_blockTensor_self hout
  · intro hU ξ hξ
    obtain ⟨ψ, φ, hψ, hφ, rfl⟩ := isPureProductState_block_decomposition hξ
    rw [applyMatrix_tensorSquareQubits_blockTensor]
    exact isPureProductState_blockTensor (hU ψ hψ) (hU φ hφ)

/-- The P-condition portion of the source lemma, using the already
constructed finite, algebraic, unitary library with doubled native arities. -/
theorem satisfiesProductCondition_tensorSquareLibrary_iff (G : GateLibrary) :
    SatisfiesProductCondition (tensorSquareLibrary G) ↔ SatisfiesProductCondition G := by
  constructor
  · intro h g
    exact (preservesPureProducts_tensorSquareQubits_iff (G.matrix g)).mp (h g)
  · intro h g
    exact (preservesPureProducts_tensorSquareQubits_iff (G.matrix g)).mpr (h g)

/-! ## Explicit zero-arity and empty-library statements -/

/-- There is one empty computational string. A zero-wire pure product is
ANY unit phase at that coordinate, not just the scalar 1. -/
theorem isPureProductState_zero_iff (ψ : State 0) :
    IsPureProductState ψ ↔ ‖ψ (fun i => Fin.elim0 i)‖ = 1 := by
  constructor
  · rintro ⟨v, phase, hv, hphase, heq⟩
    rw [heq]
    simpa [tensorState] using hphase
  · intro hψ
    refine ⟨(fun i => Fin.elim0 i), ψ (fun i => Fin.elim0 i),
      (fun i => Fin.elim0 i), hψ, ?_⟩
    funext x
    have hx : x = (fun i : Fin 0 => (Fin.elim0 i : Bit)) := Subsingleton.elim _ _
    simp [tensorState, hx]

theorem isPureProductState_zero_constant_iff (phase : ℂ) :
    IsPureProductState (fun _ : Bits 0 => phase) ↔ ‖phase‖ = 1 :=
  isPureProductState_zero_iff (fun _ => phase)

theorem satisfiesProductCondition_of_size_eq_zero {G : GateLibrary}
    (hG : G.size = 0) : SatisfiesProductCondition G := by
  intro g
  have hg : g.val < 0 := by simpa only [hG] using g.isLt
  omega

/-- Both conditions hold vacuously when there are no native gates. The
tensor-square construction does not introduce a gate or a phase constraint. -/
theorem satisfiesProductCondition_tensorSquareLibrary_of_empty {G : GateLibrary}
    (hG : G.size = 0) :
    SatisfiesProductCondition (tensorSquareLibrary G) ∧ SatisfiesProductCondition G := by
  exact ⟨satisfiesProductCondition_of_size_eq_zero (G := tensorSquareLibrary G) hG,
    satisfiesProductCondition_of_size_eq_zero (G := G) hG⟩

end

end AdditiveDichotomyRebuild.TensorProductReflection
