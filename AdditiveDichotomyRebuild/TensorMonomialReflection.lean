import AdditiveDichotomyRebuild.LiteralTensorCoordinates

/-!
# Exact monomial support and tensor squares

A complex matrix has exactly one nonzero entry in every row and column
if and only if its tensor square does. The equivalence holds for the row and column
conditions separately, even for empty index types.

The bit-string equivalence `bitsBlockEquiv` identifies the two blocks of
qubits and transfers the result to `GateSemantics.HasMonomialSupport`.
-/

namespace AdditiveDichotomyRebuild.TensorMonomialReflection

open GateSemantics

noncomputable section

/-! ## Actual matrix entries and exact support -/

/-- The two copies keep their order: output `(i,j)`, input `(k,l)`.
This definition uses ordinary multiplication in `ℂ`, not matrix multiplication.
-/
def tensorSquare {ι κ : Type*} (A : Matrix ι κ ℂ) :
    Matrix (ι × ι) (κ × κ) ℂ :=
  fun p q => A p.1 q.1 * A p.2 q.2

@[simp] theorem tensorSquare_apply {ι κ : Type*} (A : Matrix ι κ ℂ)
    (i j : ι) (k l : κ) :
    tensorSquare A (i, j) (k, l) = A i k * A j l := rfl

theorem tensorSquare_ne_zero_iff {ι κ : Type*} (A : Matrix ι κ ℂ)
    (p : ι × ι) (q : κ × κ) :
    tensorSquare A p q ≠ 0 ↔ A p.1 q.1 ≠ 0 ∧ A p.2 q.2 ≠ 0 := by
  simp only [tensorSquare, mul_ne_zero_iff]

/-- Existence is part of the property; this does not mean "at most one". -/
def RowUniqueNonzeroSupport {ι κ : Type*} (A : Matrix ι κ ℂ) : Prop :=
  ∀ i, ∃! k, A i k ≠ 0

def ColumnUniqueNonzeroSupport {ι κ : Type*} (A : Matrix ι κ ℂ) : Prop :=
  ∀ k, ∃! i, A i k ≠ 0

/-- Both exact support conditions, without silently assuming unitarity. -/
def HasExactMonomialSupport {ι κ : Type*} (A : Matrix ι κ ℂ) : Prop :=
  RowUniqueNonzeroSupport A ∧ ColumnUniqueNonzeroSupport A

theorem RowUniqueNonzeroSupport.tensorSquare {ι κ : Type*}
    {A : Matrix ι κ ℂ} (h : RowUniqueNonzeroSupport A) :
    RowUniqueNonzeroSupport (tensorSquare A) := by
  intro p
  obtain ⟨k, hk, hk_unique⟩ := h p.1
  obtain ⟨l, hl, hl_unique⟩ := h p.2
  refine ⟨(k, l), mul_ne_zero hk hl, ?_⟩
  intro q hq
  have hparts := (tensorSquare_ne_zero_iff A p q).mp hq
  exact Prod.ext (hk_unique q.1 hparts.1) (hl_unique q.2 hparts.2)

/-- A diagonal row `(i,i)` supplies the nonzero factors needed to reflect
uniqueness. No previously chosen nonzero entry or inhabited type is needed. -/
theorem rowUniqueNonzeroSupport_of_tensorSquare {ι κ : Type*}
    {A : Matrix ι κ ℂ} (h : RowUniqueNonzeroSupport (tensorSquare A)) :
    RowUniqueNonzeroSupport A := by
  intro i
  obtain ⟨q, hq, hq_unique⟩ := h (i, i)
  have hparts := (tensorSquare_ne_zero_iff A (i, i) q).mp hq
  refine ⟨q.1, hparts.1, ?_⟩
  intro k hk
  have hpair : (k, q.2) = q := hq_unique (k, q.2) (mul_ne_zero hk hparts.2)
  exact congrArg Prod.fst hpair

theorem rowUniqueNonzeroSupport_tensorSquare_iff {ι κ : Type*}
    (A : Matrix ι κ ℂ) :
    RowUniqueNonzeroSupport (tensorSquare A) ↔ RowUniqueNonzeroSupport A :=
  ⟨rowUniqueNonzeroSupport_of_tensorSquare, RowUniqueNonzeroSupport.tensorSquare⟩

theorem ColumnUniqueNonzeroSupport.tensorSquare {ι κ : Type*}
    {A : Matrix ι κ ℂ} (h : ColumnUniqueNonzeroSupport A) :
    ColumnUniqueNonzeroSupport (tensorSquare A) := by
  intro q
  obtain ⟨i, hi, hi_unique⟩ := h q.1
  obtain ⟨j, hj, hj_unique⟩ := h q.2
  refine ⟨(i, j), mul_ne_zero hi hj, ?_⟩
  intro p hp
  have hparts := (tensorSquare_ne_zero_iff A p q).mp hp
  exact Prod.ext (hi_unique p.1 hparts.1) (hj_unique p.2 hparts.2)

theorem columnUniqueNonzeroSupport_of_tensorSquare {ι κ : Type*}
    {A : Matrix ι κ ℂ} (h : ColumnUniqueNonzeroSupport (tensorSquare A)) :
    ColumnUniqueNonzeroSupport A := by
  intro k
  obtain ⟨p, hp, hp_unique⟩ := h (k, k)
  have hparts := (tensorSquare_ne_zero_iff A p (k, k)).mp hp
  refine ⟨p.1, hparts.1, ?_⟩
  intro i hi
  have hpair : (i, p.2) = p := hp_unique (i, p.2) (mul_ne_zero hi hparts.2)
  exact congrArg Prod.fst hpair

theorem columnUniqueNonzeroSupport_tensorSquare_iff {ι κ : Type*}
    (A : Matrix ι κ ℂ) :
    ColumnUniqueNonzeroSupport (tensorSquare A) ↔ ColumnUniqueNonzeroSupport A :=
  ⟨columnUniqueNonzeroSupport_of_tensorSquare, ColumnUniqueNonzeroSupport.tensorSquare⟩

/-- Exact row AND column support reflects and is preserved. The theorem also
holds for rectangular matrices and empty index types. -/
theorem hasExactMonomialSupport_tensorSquare_iff {ι κ : Type*}
    (A : Matrix ι κ ℂ) :
    HasExactMonomialSupport (tensorSquare A) ↔ HasExactMonomialSupport A := by
  constructor
  · intro h
    exact ⟨rowUniqueNonzeroSupport_of_tensorSquare h.1,
      columnUniqueNonzeroSupport_of_tensorSquare h.2⟩
  · intro h
    exact ⟨h.1.tensorSquare, h.2.tensorSquare⟩

/-- A specialization to literal finite square complex matrices. -/
theorem fin_matrix_tensorSquare_monomial_iff {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) :
    HasExactMonomialSupport (tensorSquare A) ↔ HasExactMonomialSupport A :=
  hasExactMonomialSupport_tensorSquare_iff A

/-! ## Empty indices are not silently excluded -/

theorem hasExactMonomialSupport_of_isEmpty {ι κ : Type*}
    [IsEmpty ι] [IsEmpty κ] (A : Matrix ι κ ℂ) :
    HasExactMonomialSupport A :=
  ⟨fun i => isEmptyElim i, fun k => isEmptyElim k⟩

/-- The zero matrix satisfies both exact support conditions precisely when
both index types are empty. In particular a nonempty-by-empty rectangle fails.
-/
theorem hasExactMonomialSupport_zero_iff {ι κ : Type*} :
    HasExactMonomialSupport (0 : Matrix ι κ ℂ) ↔ IsEmpty ι ∧ IsEmpty κ := by
  constructor
  · intro h
    constructor
    · refine ⟨?_⟩
      intro i
      obtain ⟨k, hk, _⟩ := h.1 i
      exact hk rfl
    · refine ⟨?_⟩
      intro k
      obtain ⟨i, hi, _⟩ := h.2 k
      exact hi rfl
  · rintro ⟨hi, hk⟩
    letI : IsEmpty ι := hi
    letI : IsEmpty κ := hk
    exact hasExactMonomialSupport_of_isEmpty _

theorem exists_nonzero_of_rowUniqueNonzeroSupport {ι κ : Type*}
    [Nonempty ι] {A : Matrix ι κ ℂ} (h : RowUniqueNonzeroSupport A) :
    ∃ i k, A i k ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨k, hk, _⟩ := h i
  exact ⟨i, k, hk⟩

theorem ne_zero_of_rowUniqueNonzeroSupport {ι κ : Type*}
    [Nonempty ι] {A : Matrix ι κ ℂ} (h : RowUniqueNonzeroSupport A) : A ≠ 0 := by
  obtain ⟨i, k, hik⟩ := exists_nonzero_of_rowUniqueNonzeroSupport h
  intro hzero
  exact hik (congrFun (congrFun hzero i) k)

/-! ## Reindexing cannot change exact row or column support -/

/-- Pull back row and column labels by genuine equivalences. -/
theorem rowUniqueNonzeroSupport_reindex_iff {ι κ α β : Type*}
    (e : α ≃ ι) (f : β ≃ κ) (A : Matrix ι κ ℂ) :
    RowUniqueNonzeroSupport (reindex e f A) ↔ RowUniqueNonzeroSupport A := by
  constructor
  · intro h i
    obtain ⟨k, hk, hk_unique⟩ := h (e.symm i)
    refine ⟨f k, ?_, ?_⟩
    · simpa only [reindex, e.apply_symm_apply] using hk
    · intro l hl
      have hl' : reindex e f A (e.symm i) (f.symm l) ≠ 0 := by
        simpa only [reindex, e.apply_symm_apply, f.apply_symm_apply] using hl
      have heq : f.symm l = k := hk_unique (f.symm l) hl'
      simpa only [f.apply_symm_apply] using congrArg f heq
  · intro h i
    obtain ⟨k, hk, hk_unique⟩ := h (e i)
    refine ⟨f.symm k, ?_, ?_⟩
    · simpa only [reindex, f.apply_symm_apply] using hk
    · intro l hl
      apply f.injective
      calc
        f l = k := hk_unique (f l) hl
        _ = f (f.symm k) := (f.apply_symm_apply k).symm

theorem columnUniqueNonzeroSupport_reindex_iff {ι κ α β : Type*}
    (e : α ≃ ι) (f : β ≃ κ) (A : Matrix ι κ ℂ) :
    ColumnUniqueNonzeroSupport (reindex e f A) ↔ ColumnUniqueNonzeroSupport A := by
  constructor
  · intro h k
    obtain ⟨i, hi, hi_unique⟩ := h (f.symm k)
    refine ⟨e i, ?_, ?_⟩
    · simpa only [reindex, e.apply_symm_apply, f.apply_symm_apply] using hi
    · intro j hj
      have hj' : reindex e f A (e.symm j) (f.symm k) ≠ 0 := by
        simpa only [reindex, e.apply_symm_apply, f.apply_symm_apply] using hj
      have heq : e.symm j = i := hi_unique (e.symm j) hj'
      simpa only [e.apply_symm_apply] using congrArg e heq
  · intro h k
    obtain ⟨i, hi, hi_unique⟩ := h (f k)
    refine ⟨e.symm i, ?_, ?_⟩
    · simpa only [reindex, e.apply_symm_apply] using hi
    · intro j hj
      apply e.injective
      calc
        e j = i := hi_unique (e j) hj
        _ = e (e.symm i) := (e.apply_symm_apply i).symm

theorem hasExactMonomialSupport_reindex_iff {ι κ α β : Type*}
    (e : α ≃ ι) (f : β ≃ κ) (A : Matrix ι κ ℂ) :
    HasExactMonomialSupport (reindex e f A) ↔ HasExactMonomialSupport A := by
  constructor
  · intro h
    exact ⟨(rowUniqueNonzeroSupport_reindex_iff e f A).mp h.1,
      (columnUniqueNonzeroSupport_reindex_iff e f A).mp h.2⟩
  · intro h
    exact ⟨(rowUniqueNonzeroSupport_reindex_iff e f A).mpr h.1,
      (columnUniqueNonzeroSupport_reindex_iff e f A).mpr h.2⟩

/-! ## Explicit `Fin 2` bit-string concatenation -/

/-- The first block occupies positions `0,...,n-1`. -/
def leftIndex {n m : ℕ} (i : Fin n) : Fin (n + m) :=
  ⟨i.val, by have hi := i.isLt; omega⟩

/-- The second block occupies positions `n,...,n+m-1`. -/
def rightIndex {n m : ℕ} (j : Fin m) : Fin (n + m) :=
  ⟨n + j.val, by have hj := j.isLt; omega⟩

def splitBits {n m : ℕ} (x : Bits (n + m)) : Bits n × Bits m :=
  (fun i => x (leftIndex i), fun j => x (rightIndex j))

def joinBits {n m : ℕ} (x : Bits n × Bits m) : Bits (n + m) :=
  fun i => if h : i.val < n then x.1 ⟨i.val, h⟩
    else x.2 ⟨i.val - n, by have hi := i.isLt; omega⟩

@[simp] theorem joinBits_leftIndex {n m : ℕ} (x : Bits n × Bits m) (i : Fin n) :
    joinBits x (leftIndex i) = x.1 i := by
  have hi : (leftIndex (m := m) i).val < n := i.isLt
  simp only [joinBits, dif_pos hi]
  rfl

@[simp] theorem joinBits_rightIndex {n m : ℕ} (x : Bits n × Bits m) (j : Fin m) :
    joinBits x (rightIndex j) = x.2 j := by
  have hj : ¬ (rightIndex (n := n) j).val < n := by
    change ¬ n + j.val < n
    omega
  simp only [joinBits, dif_neg hj]
  apply congrArg x.2
  apply Fin.ext
  change n + j.val - n = j.val
  omega

@[simp] theorem joinBits_splitBits {n m : ℕ} (x : Bits (n + m)) :
    joinBits (splitBits x) = x := by
  funext i
  by_cases hi : i.val < n
  · simp only [joinBits, splitBits, dif_pos hi]
    rfl
  · simp only [joinBits, splitBits, dif_neg hi]
    apply congrArg x
    apply Fin.ext
    change n + (i.val - n) = i.val
    omega

@[simp] theorem splitBits_joinBits {n m : ℕ} (x : Bits n × Bits m) :
    splitBits (joinBits x) = x := by
  apply Prod.ext
  · funext i
    exact joinBits_leftIndex x i
  · funext j
    exact joinBits_rightIndex x j

/-- The inverse laws are established, rather than an arbitrary identification
of finite sets or a change from `Fin 2` to booleans. -/
def bitsBlockEquiv (n m : ℕ) : Bits (n + m) ≃ Bits n × Bits m where
  toFun := splitBits
  invFun := joinBits
  left_inv := joinBits_splitBits
  right_inv := splitBits_joinBits

/-- The genuine matrix on `2n` ordered qubits obtained by placing the two
copies on the consecutive blocks. This is a matrix definition, not a claim
that it has already been realized by the circuit-placement semantics. -/
def tensorSquareQubits {n : ℕ} (U : QubitMatrix n) : QubitMatrix (n + n) :=
  reindex (bitsBlockEquiv n n) (bitsBlockEquiv n n) (tensorSquare U)

@[simp] theorem tensorSquareQubits_apply {n : ℕ} (U : QubitMatrix n)
    (y x : Bits (n + n)) :
    tensorSquareQubits U y x =
      U (fun i => y (leftIndex i)) (fun i => x (leftIndex i)) *
      U (fun i => y (rightIndex i)) (fun i => x (rightIndex i)) := rfl

theorem hasExactMonomialSupport_iff_gate {n : ℕ} (U : QubitMatrix n) :
    HasExactMonomialSupport U ↔ GateSemantics.HasMonomialSupport U := Iff.rfl

/-- The tensor-square support result, now on the same actual computational
string index types used by the project's gate semantics. -/
theorem hasMonomialSupport_tensorSquareQubits_iff {n : ℕ} (U : QubitMatrix n) :
    GateSemantics.HasMonomialSupport (tensorSquareQubits U) ↔
      GateSemantics.HasMonomialSupport U := by
  change HasExactMonomialSupport
    (reindex (bitsBlockEquiv n n) (bitsBlockEquiv n n) (tensorSquare U)) ↔
      HasExactMonomialSupport U
  exact (hasExactMonomialSupport_reindex_iff
    (bitsBlockEquiv n n) (bitsBlockEquiv n n) (tensorSquare U)).trans
      (hasExactMonomialSupport_tensorSquare_iff U)

/-- Zero qubits still have one computational string, not an empty matrix
index. Thus the zero-qubit support condition is also nonvacuous. -/
theorem qubit_ne_zero_of_hasMonomialSupport {n : ℕ} {U : QubitMatrix n}
    (h : GateSemantics.HasMonomialSupport U) : U ≠ 0 := by
  obtain ⟨x, hx, _⟩ := h.1 (fun _ => 0)
  intro hzero
  exact hx (congrFun (congrFun hzero (fun _ => 0)) x)

end

end AdditiveDichotomyRebuild.TensorMonomialReflection
