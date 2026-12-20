import AdditiveDichotomyRebuild.TensorProjectiveReflection

/-!
# Unary character signs and tensor squares

Trace identities and the scalar square of a traceless 2 × 2 matrix
show that every native character of a projective unary symmetry is
a sign. Tensor squaring preserves the projective unary symmetries
and makes each of them exact.

Each equivalence uses the same representative `A : UnaryFrame` on
both sides. Zero-arity gates are allowed, and no finiteness assumption
on the symmetry groups is needed.
-/

namespace AdditiveDichotomyRebuild.UnaryCharacterExactification

open GateSemantics TensorMonomialReflection TensorFrameReflection
open TensorProjectiveReflection
open scoped BigOperators

noncomputable section

/-! ## Actual conjugation and trace algebra -/

def conjugate {ι : Type*} [Fintype ι] (U X : Matrix ι ι ℂ) :
    Matrix ι ι ℂ := U * X * U.conjTranspose

/-- The nonzero conclusion needs a nonempty matrix basis. In particular,
`Bits 0` is nonempty: its only element is the empty bitstring. -/
theorem unitary_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {U : Matrix ι ι ℂ} (hU : IsUnitary U) : U ≠ 0 := by
  classical
  intro hzero
  let i : ι := Classical.choice inferInstance
  have hentry := congrArg (fun M : Matrix ι ι ℂ => M i i) hU.2
  simp [hzero] at hentry

theorem scalarIdentity_injective {ι : Type*} [DecidableEq ι] [Nonempty ι]
    {c d : ℂ} (h : c • (1 : Matrix ι ι ℂ) = d • 1) : c = d := by
  classical
  let i : ι := Classical.choice inferInstance
  have hentry := congrArg (fun M : Matrix ι ι ℂ => M i i) h
  simpa using hentry

@[simp] theorem conjugate_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) : conjugate U 1 = 1 := by
  simpa only [conjugate, mul_one] using hU.2

theorem conjugate_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) (X Y : Matrix ι ι ℂ) :
    conjugate U (X * Y) = conjugate U X * conjugate U Y := by
  unfold conjugate
  calc
    U * (X * Y) * U.conjTranspose =
        U * X * (U.conjTranspose * U) * Y * U.conjTranspose := by
          rw [hU.1]
          simp only [mul_one, mul_assoc]
    _ = (U * X * U.conjTranspose) * (U * Y * U.conjTranspose) := by
      simp only [mul_assoc]

theorem conjugate_smul {ι : Type*} [Fintype ι]
    (U X : Matrix ι ι ℂ) (c : ℂ) :
    conjugate U (c • X) = c • conjugate U X := by
  simp only [conjugate, mul_smul_comm, smul_mul_assoc]

/-- Cyclicity is checked by interchanging the actual finite entry sums. -/
theorem trace_mul_swap {ι : Type*} [Fintype ι]
    (X Y : Matrix ι ι ℂ) : Matrix.trace (X * Y) = Matrix.trace (Y * X) := by
  classical
  change (∑ i : ι, ∑ j : ι, X i j * Y j i) =
    ∑ i : ι, ∑ j : ι, Y i j * X j i
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _

@[simp] theorem trace_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) (X : Matrix ι ι ℂ) :
    Matrix.trace (conjugate U X) = Matrix.trace X := by
  unfold conjugate
  calc
    Matrix.trace (U * X * U.conjTranspose) =
        Matrix.trace (U.conjTranspose * (U * X)) :=
      trace_mul_swap (U * X) U.conjTranspose
    _ = Matrix.trace X := by rw [← mul_assoc, hU.1, one_mul]

theorem trace_smul {ι : Type*} [Fintype ι]
    (c : ℂ) (X : Matrix ι ι ℂ) :
    Matrix.trace (c • X) = c * Matrix.trace X := by
  change (∑ i : ι, c * X i i) = c * ∑ i : ι, X i i
  rw [Finset.mul_sum]

/-- No positive-arity premise: the trace of the zero-fold power is one. -/
theorem trace_tensorPower (A : UnaryMatrix) (r : ℕ) :
    Matrix.trace (tensorPower A r) = Matrix.trace A ^ r := by
  classical
  change (∑ x : Bits r, ∏ i : Fin r, A (x i) (x i)) =
    (∑ b : Bit, A b b) ^ r
  calc
    (∑ x : Bits r, ∏ i : Fin r, A (x i) (x i)) =
        ∏ i : Fin r, ∑ b : Bit, A b b := by
      rw [Fintype.prod_sum]
    _ = (∑ b : Bit, A b b) ^ r := by simp

theorem tensorPower_smul (c : ℂ) (A : UnaryMatrix) (r : ℕ) :
    tensorPower (c • A) r = (c ^ r) • tensorPower A r := by
  classical
  ext y x
  simp [tensorPower, smul_eq_mul, Finset.prod_mul_distrib]

/-! ## The trace-zero unary identity and its nonzero scalar -/

/-- The scalar in the trace-zero 2-by-2 square identity, written without
requiring a determinant or a chosen square root. -/
def unarySquareScalar (A : UnaryMatrix) : ℂ :=
  A 0 0 * A 0 0 + A 0 1 * A 1 0

/-- The trace-zero specialization of Cayley-Hamilton, proved on all four
entries. It does not assume that the unary matrix is Hermitian. -/
theorem unary_square_of_trace_zero {A : UnaryMatrix}
    (htrace : Matrix.trace A = 0) :
    A * A = unarySquareScalar A • (1 : UnaryMatrix) := by
  have hsum : A 0 0 + A 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htrace
  have hdiag : A 1 1 = -A 0 0 := by linear_combination hsum
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, unarySquareScalar,
      Matrix.one_apply, smul_eq_mul, hdiag] <;> ring

theorem unarySquareScalar_ne_zero {A : UnaryMatrix} (hA : IsUnitary A)
    (htrace : Matrix.trace A = 0) : unarySquareScalar A ≠ 0 := by
  intro hc
  have hnonzero : A * A ≠ 0 := unitary_ne_zero (hA.mul hA)
  apply hnonzero
  rw [unary_square_of_trace_zero htrace, hc, zero_smul]

theorem tensorPower_square_of_trace_zero {A : UnaryMatrix}
    (htrace : Matrix.trace A = 0) (r : ℕ) :
    tensorPower A r * tensorPower A r =
      (unarySquareScalar A ^ r) • (1 : QubitMatrix r) := by
  rw [← tensorPower_mul, unary_square_of_trace_zero htrace,
    tensorPower_smul, tensorPower_one]

/-! ## Conjugation characters of homogeneous unary powers are signs -/

theorem character_eq_one_of_trace_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {U X : Matrix ι ι ℂ} (hU : IsUnitary U)
    (htrace : Matrix.trace X ≠ 0) {χ : ℂ}
    (hχ : conjugate U X = χ • X) : χ = 1 := by
  have he := congrArg Matrix.trace hχ
  rw [trace_conjugate hU, trace_smul] at he
  apply mul_right_cancel₀ htrace
  simpa only [one_mul] using he.symm

/-- Conjugating and squaring the character equation forces a square-one
character whenever the operator square is a nonzero scalar identity. -/
theorem character_mul_self_of_scalar_square {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {U X : Matrix ι ι ℂ}
    (hU : IsUnitary U) {c : ℂ} (hc : c ≠ 0)
    (hX : X * X = c • (1 : Matrix ι ι ℂ)) {χ : ℂ}
    (hχ : conjugate U X = χ • X) : χ * χ = 1 := by
  have hmatrix : c • (1 : Matrix ι ι ℂ) = (χ * χ * c) • 1 := by
    calc
      c • (1 : Matrix ι ι ℂ) = conjugate U (X * X) := by
        rw [hX, conjugate_smul, conjugate_one hU]
      _ = conjugate U X * conjugate U X := conjugate_mul hU X X
      _ = (χ * χ) • (X * X) := by
        rw [hχ]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (χ * χ * c) • 1 := by rw [hX, smul_smul]
  have hscalar : c = χ * χ * c := scalarIdentity_injective hmatrix
  apply mul_right_cancel₀ hc
  simpa only [one_mul] using hscalar.symm

/-- The unary input and native gate are actual unitary matrices. The only
case split is whether the unary trace vanishes. No finite-group hypothesis,
Hermitian-normalization witness, or assumed character bound is present. -/
theorem unary_character_eq_one_or_neg_one {r : ℕ}
    {A : UnaryMatrix} (hA : IsUnitary A) {U : QubitMatrix r}
    (hU : IsUnitary U) {χ : ℂ}
    (hχ : conjugate U (tensorPower A r) = χ • tensorPower A r) :
    χ = 1 ∨ χ = -1 := by
  classical
  by_cases htrace : Matrix.trace A = 0
  · have hc : unarySquareScalar A ^ r ≠ 0 :=
      pow_ne_zero r (unarySquareScalar_ne_zero hA htrace)
    have hsq : χ * χ = 1 := character_mul_self_of_scalar_square hU hc
      (tensorPower_square_of_trace_zero htrace r) hχ
    have hfactor : (χ - 1) * (χ + 1) = 0 := by
      calc
        (χ - 1) * (χ + 1) = χ * χ - 1 := by ring
        _ = 0 := by rw [hsq]; ring
    rcases mul_eq_zero.mp hfactor with hpos | hneg
    · exact Or.inl (sub_eq_zero.mp hpos)
    · right
      linear_combination hneg
  · left
    apply character_eq_one_of_trace_ne_zero hU _ hχ
    rw [trace_tensorPower]
    exact pow_ne_zero r htrace

theorem unary_character_mul_self {r : ℕ}
    {A : UnaryMatrix} (hA : IsUnitary A) {U : QubitMatrix r}
    (hU : IsUnitary U) {χ : ℂ}
    (hχ : conjugate U (tensorPower A r) = χ • tensorPower A r) :
    χ * χ = 1 := by
  rcases unary_character_eq_one_or_neg_one hA hU hχ with h | h <;>
    simp [h]

/-- At zero arity even the negative sign is impossible. This also covers a
trace-zero unary matrix, since its zero-fold tensor power is the identity. -/
theorem unary_character_zero_arity {A : UnaryMatrix} {U : QubitMatrix 0}
    (hU : IsUnitary U) {χ : ℂ}
    (hχ : conjugate U (tensorPower A 0) = χ • tensorPower A 0) : χ = 1 := by
  apply character_eq_one_of_trace_ne_zero hU _ hχ
  rw [trace_tensorPower, pow_zero]
  exact one_ne_zero

/-! ## Honest predicates on unitary unary representatives -/

/-- A raw matrix equality, with the native gate acting by conjugation.
The structure `A` supplies a unary unitary representative, not a quotient. -/
def NativeCharacter {r : ℕ} (A : UnaryFrame) (U : QubitMatrix r)
    (χ : ℂ) : Prop :=
  conjugate U (tensorPower A.matrix r) = χ • tensorPower A.matrix r

def ProjectiveUnarySymmetry (G : GateLibrary) (A : UnaryFrame) : Prop :=
  ∀ g, ∃ χ : ℂ, χ ≠ 0 ∧ NativeCharacter A (G.matrix g) χ

def ExactUnarySymmetry (G : GateLibrary) (A : UnaryFrame) : Prop :=
  ∀ g, NativeCharacter A (G.matrix g) 1

theorem exactUnarySymmetry_projective {G : GateLibrary} {A : UnaryFrame}
    (h : ExactUnarySymmetry G A) : ProjectiveUnarySymmetry G A := by
  intro g
  exact ⟨1, one_ne_zero, h g⟩

theorem nativeCharacter_sign {r : ℕ} (A : UnaryFrame)
    {U : QubitMatrix r} (hU : IsUnitary U) {χ : ℂ}
    (hχ : NativeCharacter A U χ) : χ = 1 ∨ χ = -1 :=
  unary_character_eq_one_or_neg_one A.unitary hU hχ

/-- Character uniqueness follows from a nonzero entry of the actual
homogeneous tensor power, whose unitarity is already proved. -/
theorem nativeCharacter_unique {r : ℕ} (A : UnaryFrame)
    (U : QubitMatrix r) {χ ψ : ℂ}
    (hχ : NativeCharacter A U χ) (hψ : NativeCharacter A U ψ) : χ = ψ := by
  classical
  have hnonzero : tensorPower A.matrix r ≠ 0 :=
    unitary_ne_zero (tensorPower_isUnitary A.unitary r)
  have hsmul : χ • tensorPower A.matrix r = ψ • tensorPower A.matrix r :=
    hχ.symm.trans hψ
  by_contra hne
  have hzero : (χ - ψ) • tensorPower A.matrix r = 0 := by
    rw [sub_smul, hsmul, sub_self]
  have hfactor := smul_eq_zero.mp hzero
  exact hfactor.elim (fun h => hne (sub_eq_zero.mp h)) hnonzero

/-! ## Tensor squares square, and therefore remove, every native character -/

theorem conjugate_tensorSquareQubits {r : ℕ} (U X : QubitMatrix r) :
    conjugate (tensorSquareQubits U) (tensorSquareQubits X) =
      tensorSquareQubits (conjugate U X) := by
  unfold conjugate
  rw [← tensorSquareQubits_conjTranspose, ← tensorSquareQubits_mul,
    ← tensorSquareQubits_mul]

/-- This is an exact scalar-raising identity, before using the sign theorem. -/
theorem nativeCharacter_tensorSquare {r : ℕ} (A : UnaryFrame)
    (U : QubitMatrix r) {χ : ℂ} (hχ : NativeCharacter A U χ) :
    NativeCharacter A (tensorSquareQubits U) (χ * χ) := by
  unfold NativeCharacter at hχ ⊢
  rw [tensorPower_double, conjugate_tensorSquareQubits, hχ]
  exact tensorSquareQubits_smul χ (tensorPower A.matrix r)

theorem nativeCharacter_tensorSquare_exact {r : ℕ} (A : UnaryFrame)
    {U : QubitMatrix r} (hU : IsUnitary U) {χ : ℂ}
    (hχ : NativeCharacter A U χ) :
    NativeCharacter A (tensorSquareQubits U) 1 := by
  have hsquare := nativeCharacter_tensorSquare A U hχ
  have hsign : χ * χ = 1 := unary_character_mul_self A.unitary hU hχ
  simpa only [hsign] using hsquare

theorem projectiveUnarySymmetry_tensorSquare_exact {G : GateLibrary}
    {A : UnaryFrame} (h : ProjectiveUnarySymmetry G A) :
    ExactUnarySymmetry (tensorSquareLibrary G) A := by
  intro g
  obtain ⟨χ, hχne, hχ⟩ := h g
  exact nativeCharacter_tensorSquare_exact A (G.unitary g) hχ

/-- Converse reflection uses the proved contraction theorem for actual
nonzero tensor squares, not a projective-faithfulness assumption. -/
theorem nativeCharacter_of_tensorSquare {r : ℕ} (A : UnaryFrame)
    {U : QubitMatrix r} (hU : IsUnitary U) {χ : ℂ}
    (hχ : NativeCharacter A (tensorSquareQubits U) χ) :
    ∃ ψ : ℂ, ψ ≠ 0 ∧ NativeCharacter A U ψ ∧ ψ * ψ = χ := by
  have heq : tensorSquareQubits (conjugate U (tensorPower A.matrix r)) =
      χ • tensorSquareQubits (tensorPower A.matrix r) := by
    simpa only [NativeCharacter, tensorPower_double,
      conjugate_tensorSquareQubits] using hχ
  have hconj : IsUnitary (conjugate U (tensorPower A.matrix r)) :=
    (hU.mul (tensorPower_isUnitary A.unitary r)).mul
      (conjTranspose_isUnitary hU)
  exact exists_nonzero_smul_eq_of_tensorSquareQubits_eq_smul
    (unitary_ne_zero hconj) heq

/-- Representative-level version of `H(G^[2]) = H(G)`. No quotient or
subgroup structure is asserted, and exactly the same `A` is retained. -/
theorem projectiveUnarySymmetry_tensorSquareLibrary_iff (G : GateLibrary)
    (A : UnaryFrame) :
    ProjectiveUnarySymmetry (tensorSquareLibrary G) A ↔
      ProjectiveUnarySymmetry G A := by
  constructor
  · intro h g
    obtain ⟨χ, hχne, hχ⟩ := h g
    obtain ⟨ψ, hψne, hψ, hψsquare⟩ :=
      nativeCharacter_of_tensorSquare A (G.unitary g) hχ
    exact ⟨ψ, hψne, hψ⟩
  · intro h
    exact exactUnarySymmetry_projective
      (projectiveUnarySymmetry_tensorSquare_exact h)

/-- Representative-level exactification: `K(G^[2]) = H(G)` pointwise.
It applies to every finite library, with no group-finiteness assumption. -/
theorem exactUnarySymmetry_tensorSquareLibrary_iff (G : GateLibrary)
    (A : UnaryFrame) :
    ExactUnarySymmetry (tensorSquareLibrary G) A ↔
      ProjectiveUnarySymmetry G A := by
  constructor
  · intro h
    exact (projectiveUnarySymmetry_tensorSquareLibrary_iff G A).mp
      (exactUnarySymmetry_projective h)
  · exact projectiveUnarySymmetry_tensorSquare_exact

/-- The two predicates agree on the squared library itself. -/
theorem exact_iff_projective_tensorSquareLibrary (G : GateLibrary)
    (A : UnaryFrame) :
    ExactUnarySymmetry (tensorSquareLibrary G) A ↔
      ProjectiveUnarySymmetry (tensorSquareLibrary G) A := by
  rw [exactUnarySymmetry_tensorSquareLibrary_iff,
    projectiveUnarySymmetry_tensorSquareLibrary_iff]

end

end AdditiveDichotomyRebuild.UnaryCharacterExactification
