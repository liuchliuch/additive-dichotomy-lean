import AdditiveDichotomyRebuild.TensorMonomialReflection

/-!
# Monomial tensor squares in a common unary frame

Explicit reindexing of finite sums and products shows that changing the
frame of a tensor square gives the tensor square of the transformed gate.
Thus a `UnaryFrame` makes every gate of a `GateLibrary` monomial exactly
when it does so for `tensorSquareLibrary`. The same frame works in both
directions.
-/

namespace AdditiveDichotomyRebuild.TensorFrameReflection

open GateSemantics TensorMonomialReflection
open scoped BigOperators

noncomputable section

/-! ## Explicit finite reindexing -/

/-! ## Matrix tensor squares preserve the algebraic operations -/

/-- The middle product index is summed once. Distributivity gives precisely
the two independent intermediate basis indices, with no dimension factor. -/
theorem tensorSquare_mul {ι κ μ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    tensorSquare (A * B) = tensorSquare A * tensorSquare B := by
  classical
  ext p q
  calc
    tensorSquare (A * B) p q =
        (∑ k : κ, A p.1 k * B k q.1) *
          (∑ l : κ, A p.2 l * B l q.2) := rfl
    _ = ∑ k : κ, ∑ l : κ,
        (A p.1 k * A p.2 l) * (B k q.1 * B l q.2) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = ∑ r : κ × κ,
        (A p.1 r.1 * A p.2 r.2) * (B r.1 q.1 * B r.2 q.2) := by
      rw [Fintype.sum_prod_type]
    _ = (tensorSquare A * tensorSquare B) p q := rfl

@[simp] theorem tensorSquare_one {ι : Type*} [DecidableEq ι] :
    tensorSquare (1 : Matrix ι ι ℂ) = 1 := by
  classical
  ext p q
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [tensorSquare, Matrix.one_apply, hik, hjl]

@[simp] theorem tensorSquare_conjTranspose {ι κ : Type*}
    (A : Matrix ι κ ℂ) :
    tensorSquare A.conjTranspose = (tensorSquare A).conjTranspose := by
  ext p q
  simp [tensorSquare, Matrix.conjTranspose_apply, star_mul, mul_comm]

theorem tensorSquare_isUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) : IsUnitary (tensorSquare U) := by
  rcases hU with ⟨hl, hr⟩
  constructor
  · rw [← tensorSquare_conjTranspose, ← tensorSquare_mul, hl, tensorSquare_one]
  · rw [← tensorSquare_conjTranspose, ← tensorSquare_mul, hr, tensorSquare_one]

/-! ## Pullback along basis equivalences -/

/-! ## The actual matrix on the consecutive qubit blocks -/

theorem tensorSquareQubits_mul {n : ℕ} (U W : QubitMatrix n) :
    tensorSquareQubits (U * W) = tensorSquareQubits U * tensorSquareQubits W := by
  unfold tensorSquareQubits
  rw [tensorSquare_mul]
  exact reindex_mul (bitsBlockEquiv n n) (bitsBlockEquiv n n)
    (bitsBlockEquiv n n) (tensorSquare U) (tensorSquare W)

@[simp] theorem tensorSquareQubits_one (n : ℕ) :
    tensorSquareQubits (1 : QubitMatrix n) = 1 := by
  simp only [tensorSquareQubits, tensorSquare_one, reindex_one]

@[simp] theorem tensorSquareQubits_conjTranspose {n : ℕ} (U : QubitMatrix n) :
    tensorSquareQubits U.conjTranspose = (tensorSquareQubits U).conjTranspose := by
  simp only [tensorSquareQubits, tensorSquare_conjTranspose, reindex_conjTranspose]

theorem tensorSquareQubits_isUnitary {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) : IsUnitary (tensorSquareQubits U) :=
  reindex_isUnitary (bitsBlockEquiv n n) (tensorSquare_isUnitary hU)

/-! ## The ordered product over the two wire blocks -/

def splitIndex {n m : ℕ} (i : Fin (n + m)) : Fin n ⊕ Fin m :=
  if h : i.val < n then Sum.inl ⟨i.val, h⟩
  else Sum.inr ⟨i.val - n, by have hi := i.isLt; omega⟩

def joinIndex {n m : ℕ} : Fin n ⊕ Fin m → Fin (n + m) :=
  Sum.elim leftIndex rightIndex

@[simp] theorem splitIndex_leftIndex {n m : ℕ} (i : Fin n) :
    splitIndex (leftIndex (m := m) i) = Sum.inl i := by
  have hi : (leftIndex (m := m) i).val < n := i.isLt
  simp only [splitIndex, dif_pos hi]
  rfl

@[simp] theorem splitIndex_rightIndex {n m : ℕ} (j : Fin m) :
    splitIndex (rightIndex (n := n) j) = Sum.inr j := by
  have hj : ¬ (rightIndex (n := n) j).val < n := by
    change ¬ n + j.val < n
    omega
  simp only [splitIndex, dif_neg hj]
  apply congrArg (Sum.inr : Fin m → Fin n ⊕ Fin m)
  apply Fin.ext
  change n + j.val - n = j.val
  omega

@[simp] theorem joinIndex_splitIndex {n m : ℕ} (i : Fin (n + m)) :
    joinIndex (splitIndex i) = i := by
  by_cases hi : i.val < n
  · simp only [splitIndex, dif_pos hi, joinIndex, Sum.elim_inl]
    apply Fin.ext
    rfl
  · simp only [splitIndex, dif_neg hi, joinIndex, Sum.elim_inr]
    apply Fin.ext
    change n + (i.val - n) = i.val
    omega

@[simp] theorem splitIndex_joinIndex {n m : ℕ} (i : Fin n ⊕ Fin m) :
    splitIndex (joinIndex i) = i := by
  rcases i with i | j
  · exact splitIndex_leftIndex i
  · exact splitIndex_rightIndex j

/-- This equivalence retains the literal positions used by `bitsBlockEquiv`.
It also exists when either block, or both blocks, have no wires. -/
def blockIndexEquiv (n m : ℕ) : Fin n ⊕ Fin m ≃ Fin (n + m) where
  toFun := joinIndex
  invFun := splitIndex
  left_inv := splitIndex_joinIndex
  right_inv := joinIndex_splitIndex

theorem prod_fin_blocks {R : Type*} [CommMonoid R] {n m : ℕ}
    (f : Fin (n + m) → R) :
    (∏ i : Fin (n + m), f i) =
      (∏ i : Fin n, f (leftIndex i)) * (∏ j : Fin m, f (rightIndex j)) := by
  classical
  calc
    (∏ i : Fin (n + m), f i) =
        ∏ s : Fin n ⊕ Fin m, f (blockIndexEquiv n m s) :=
      (prod_equiv (blockIndexEquiv n m) f).symm
    _ = (∏ i : Fin n, f (leftIndex i)) *
        (∏ j : Fin m, f (rightIndex j)) := by
      rw [Fintype.prod_sum_type]
      rfl

/-! ## Homogeneous unary tensor powers -/

/-- Finite distributivity over complete bitstrings, including the single
empty bitstring at `n = 0`. This is not an assumed tensor homomorphism law. -/
theorem tensorPower_mul (V W : UnaryMatrix) (n : ℕ) :
    tensorPower (V * W) n = tensorPower V n * tensorPower W n := by
  classical
  ext y x
  calc
    tensorPower (V * W) n y x =
        ∏ i : Fin n, ∑ b : Bit, V (y i) b * W b (x i) := rfl
    _ = ∑ z : Bits n, ∏ i : Fin n, V (y i) (z i) * W (z i) (x i) := by
      rw [Fintype.prod_sum]
    _ = (tensorPower V n * tensorPower W n) y x := by
      simp only [tensorPower, Matrix.mul_apply, Finset.prod_mul_distrib]

@[simp] theorem tensorPower_conjTranspose (V : UnaryMatrix) (n : ℕ) :
    tensorPower V.conjTranspose n = (tensorPower V n).conjTranspose := by
  ext y x
  simp [tensorPower, Matrix.conjTranspose_apply]

theorem tensorPower_isUnitary {V : UnaryMatrix} (hV : IsUnitary V) (n : ℕ) :
    IsUnitary (tensorPower V n) := by
  rcases hV with ⟨hl, hr⟩
  constructor
  · rw [← tensorPower_conjTranspose, ← tensorPower_mul, hl, tensorPower_one]
  · rw [← tensorPower_conjTranspose, ← tensorPower_mul, hr, tensorPower_one]

theorem tensorPower_add_apply (V : UnaryMatrix) (n m : ℕ)
    (y x : Bits (n + m)) :
    tensorPower V (n + m) y x =
      tensorPower V n (fun i => y (leftIndex i)) (fun i => x (leftIndex i)) *
      tensorPower V m (fun i => y (rightIndex i)) (fun i => x (rightIndex i)) :=
  prod_fin_blocks (fun i => V (y i) (x i))

/-- The SAME unary matrix is used on all `n+n` wires and in both copies. -/
theorem tensorPower_double (V : UnaryMatrix) (n : ℕ) :
    tensorPower V (n + n) = tensorSquareQubits (tensorPower V n) := by
  ext y x
  exact tensorPower_add_apply V n n y x

/-- At arity zero the homogeneous tensor power is the 1-by-1 identity,
independently of the entries of the unary matrix. -/
@[simp] theorem tensorPower_zero (V : UnaryMatrix) : tensorPower V 0 = 1 := by
  classical
  ext y x
  have hyx : y = x := Subsingleton.elim _ _
  simp [tensorPower, Matrix.one_apply, hyx]

/-! ## Conjugation and monomiality in exactly the same frame -/

theorem conjTranspose_isUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) : IsUnitary U.conjTranspose := by
  constructor
  · simpa only [Matrix.conjTranspose_conjTranspose] using hU.2
  · simpa only [Matrix.conjTranspose_conjTranspose] using hU.1

theorem inFrame_isUnitary {n : ℕ} (V : UnaryFrame) {U : QubitMatrix n}
    (hU : IsUnitary U) : IsUnitary (inFrame V U) := by
  have hV : IsUnitary (tensorPower V.matrix n) := tensorPower_isUnitary V.unitary n
  exact ((conjTranspose_isUnitary hV).mul hU).mul hV

/-- Exact equality, not equality up to phase or after choosing a new frame.
No unitarity hypothesis on `U` is needed for this algebraic identity. -/
theorem inFrame_tensorSquareQubits {n : ℕ} (V : UnaryFrame)
    (U : QubitMatrix n) :
    inFrame V (tensorSquareQubits U) = tensorSquareQubits (inFrame V U) := by
  unfold inFrame
  rw [tensorPower_double V.matrix n]
  rw [← tensorSquareQubits_conjTranspose]
  rw [← tensorSquareQubits_mul, ← tensorSquareQubits_mul]

theorem hasMonomialSupport_inFrame_tensorSquareQubits_iff {n : ℕ}
    (V : UnaryFrame) (U : QubitMatrix n) :
    HasMonomialSupport (inFrame V (tensorSquareQubits U)) ↔
      HasMonomialSupport (inFrame V U) := by
  rw [inFrame_tensorSquareQubits]
  exact hasMonomialSupport_tensorSquareQubits_iff (inFrame V U)

/-- The input is an actual unitary native gate. Its framed unitarity and its
tensor square's framed unitarity are DERIVED, leaving exact support as the
property to preserve/reflect. The frame `V` is identical on both sides. -/
theorem isMonomialUnitary_inFrame_tensorSquareQubits_iff {n : ℕ}
    (V : UnaryFrame) {U : QubitMatrix n} (hU : IsUnitary U) :
    IsMonomialUnitary (inFrame V (tensorSquareQubits U)) ↔
      IsMonomialUnitary (inFrame V U) := by
  constructor
  · intro h
    exact ⟨inFrame_isUnitary V hU,
      (hasMonomialSupport_inFrame_tensorSquareQubits_iff V U).mp h.2⟩
  · intro h
    exact ⟨inFrame_isUnitary V (tensorSquareQubits_isUnitary hU),
      (hasMonomialSupport_inFrame_tensorSquareQubits_iff V U).mpr h.2⟩

/-! ## A genuine finite, algebraic, unitary tensor-square library -/

theorem tensorSquareQubits_algebraic {n : ℕ} (U : QubitMatrix n)
    (hU : ∀ y x, IsAlgebraic ℚ (U y x)) :
    ∀ y x, IsAlgebraic ℚ (tensorSquareQubits U y x) := by
  intro y x
  exact (hU (fun i => y (leftIndex i)) (fun i => x (leftIndex i))).mul
    (hU (fun i => y (rightIndex i)) (fun i => x (rightIndex i)))

/-- Gate labels are retained, arities are doubled, entries are the concrete
ordered-block tensor squares, and both library obligations are proved.
This definition alone makes no circuit-realization or width-group claim. -/
def tensorSquareLibrary (G : GateLibrary) : GateLibrary where
  size := G.size
  arity g := G.arity g + G.arity g
  matrix g := tensorSquareQubits (G.matrix g)
  unitary g := tensorSquareQubits_isUnitary (G.unitary g)
  algebraic g := tensorSquareQubits_algebraic (G.matrix g) (G.algebraic g)

/-- Stronger than merely transferring an existential witness: every given
frame works for the squared library if and only if that very frame works
for the original library. -/
theorem commonMonomialFrame_tensorSquareLibrary_iff (G : GateLibrary)
    (V : UnaryFrame) :
    (∀ g, IsMonomialUnitary (inFrame V ((tensorSquareLibrary G).matrix g))) ↔
      (∀ g, IsMonomialUnitary (inFrame V (G.matrix g))) := by
  constructor
  · intro h g
    exact (isMonomialUnitary_inFrame_tensorSquareQubits_iff V (G.unitary g)).mp (h g)
  · intro h g
    exact (isMonomialUnitary_inFrame_tensorSquareQubits_iff V (G.unitary g)).mpr (h g)

/-- The monomial-condition portion of the source lemma, for the tensor
square of the concrete native library. The witness is reused unchanged. -/
theorem satisfiesMonomialCondition_tensorSquareLibrary_iff (G : GateLibrary) :
    SatisfiesMonomialCondition (tensorSquareLibrary G) ↔
      SatisfiesMonomialCondition G := by
  constructor
  · rintro ⟨V, hV⟩
    exact ⟨V, (commonMonomialFrame_tensorSquareLibrary_iff G V).mp hV⟩
  · rintro ⟨V, hV⟩
    exact ⟨V, (commonMonomialFrame_tensorSquareLibrary_iff G V).mpr hV⟩

end

end AdditiveDichotomyRebuild.TensorFrameReflection
