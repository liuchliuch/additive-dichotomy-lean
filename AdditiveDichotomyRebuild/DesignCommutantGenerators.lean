import AdditiveDichotomyRebuild.FiniteMomentCommutant
import AdditiveDichotomyRebuild.FormConventionBridge

/-!
# Generators of the tensor-square commutant

In the ordered pair basis, the flip exchanges the two coordinates.
The contraction is `b b†`, where `b (i,j) = B i j`. Its invariance
follows from the tensor convention `U * B * U.transpose = B`.
For a nondegenerate covariant form, `FormConventionBridge` supplies
the inverse matrix in this convention.

The proof of linear independence uses the vanishing of the 2 × 2
minors of an outer product. The resulting spans exhaust the commutant
when its dimension equals the corresponding lower bound.
-/

open scoped BigOperators Matrix TensorProduct

namespace AdditiveDichotomyRebuild.DesignCommutantGenerators

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev PairVector (ι : Type*) := (ι × ι) → ℂ
abbrev PairMatrix (ι : Type*) := Matrix (ι × ι) (ι × ι) ℂ

/-- Matrix of the actual action on ordered pairs of basis vectors. -/
def tensorSquareMatrix (U : Matrix ι ι ℂ) : PairMatrix ι :=
  fun p q => U p.1 q.1 * U p.2 q.2

/-- Vectorization uses the tensor, rather than covariant, form matrix. -/
def vec (B : Matrix ι ι ℂ) : PairVector ι := fun p => B p.1 p.2

/-- The physical flip sends the coefficient at `(i,j)` to that at `(j,i)`. -/
def flipMatrix : PairMatrix ι := fun p q => if p.swap = q then 1 else 0

/-- The literal outer product `b b†`, with no normalization assumption. -/
def contraction (b : PairVector ι) : PairMatrix ι :=
  fun p q => b p * star (b q)

private theorem swap_eq_iff (p q : ι × ι) : p.swap = q ↔ p = q.swap := by
  constructor <;> intro h <;> simpa using congrArg Prod.swap h

@[simp] theorem flip_mul_apply (A : PairMatrix ι) (p q : ι × ι) :
    ((flipMatrix : PairMatrix ι) * A) p q = A p.swap q := by
  simp [Matrix.mul_apply, flipMatrix, ite_mul]

@[simp] theorem mul_flip_apply (A : PairMatrix ι) (p q : ι × ι) :
    (A * (flipMatrix : PairMatrix ι)) p q = A p q.swap := by
  simp [Matrix.mul_apply, flipMatrix, swap_eq_iff, mul_ite]

@[simp] theorem flip_mulVec (b : PairVector ι) (p : ι × ι) :
    (flipMatrix.mulVec b) p = b p.swap := by
  simp [Matrix.mulVec, dotProduct, flipMatrix, ite_mul]

/-- Identity and physical flip commute with every tensor square, even without
unitarity or invertibility of `U`. -/
theorem identity_commutes (U : Matrix ι ι ℂ) :
    (1 : PairMatrix ι) * tensorSquareMatrix U = tensorSquareMatrix U * 1 := by
  simp

theorem flip_commutes (U : Matrix ι ι ℂ) :
    flipMatrix * tensorSquareMatrix U = tensorSquareMatrix U * flipMatrix := by
  ext p q
  simp [tensorSquareMatrix, mul_comm]

@[simp] theorem flip_square : (flipMatrix : PairMatrix ι) * flipMatrix = 1 := by
  ext p q
  simp [flipMatrix, Matrix.one_apply]

@[simp] theorem tensorSquareMatrix_one :
    tensorSquareMatrix (1 : Matrix ι ι ℂ) = 1 := by
  ext p q
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [tensorSquareMatrix, Matrix.one_apply, Prod.ext_iff, hik, hjl]

/-- The representation law follows by summing over both intermediate indices. -/
theorem tensorSquareMatrix_mul (U V : Matrix ι ι ℂ) :
    tensorSquareMatrix (U * V) = tensorSquareMatrix U * tensorSquareMatrix V := by
  ext p q
  simp only [tensorSquareMatrix, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

@[simp] theorem tensorSquareMatrix_conjTranspose (U : Matrix ι ι ℂ) :
    tensorSquareMatrix U.conjTranspose = (tensorSquareMatrix U).conjTranspose := by
  ext p q
  simp [tensorSquareMatrix, Matrix.conjTranspose_apply]

/-- Only the left-unitary identity is needed for the exact invariant vector. -/
theorem tensorSquareMatrix_left_unitary (U : Matrix ι ι ℂ)
    (hU : U.conjTranspose * U = 1) :
    (tensorSquareMatrix U).conjTranspose * tensorSquareMatrix U = 1 := by
  rw [← tensorSquareMatrix_conjTranspose, ← tensorSquareMatrix_mul, hU,
    tensorSquareMatrix_one]

/-- Coordinate verification of the precise tensor-form convention. -/
theorem tensorSquareMatrix_mulVec_vec (U B : Matrix ι ι ℂ) :
    (tensorSquareMatrix U).mulVec (vec B) = vec (U * B * U.transpose) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, tensorSquareMatrix, vec,
    Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact tensor-form preservation produces an actual fixed vector. -/
theorem vec_fixed (U B : Matrix ι ι ℂ)
    (hB : U * B * U.transpose = B) :
    (tensorSquareMatrix U).mulVec (vec B) = vec B := by
  rw [tensorSquareMatrix_mulVec_vec, hB]

private def column {n : Type*} (b : n → ℂ) : Matrix n Unit ℂ := fun p _ => b p

private theorem column_mul_conjTranspose (b : PairVector ι) :
    column b * (column b).conjTranspose = contraction b := by
  ext p q
  simp [Matrix.mul_apply, column, contraction, Matrix.conjTranspose_apply]

private theorem mul_column {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (b : n → ℂ) :
    A * column b = column (A.mulVec b) := by
  ext p q
  rfl

/-- A fixed vector of a left-unitary matrix is also fixed by its adjoint. -/
private theorem adjoint_fixes_column {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℂ)
    (hA : A.conjTranspose * A = 1) (hb : A.mulVec b = b) :
    A.conjTranspose * column b = column b := by
  have hcol : A * column b = column b := by rw [mul_column, hb]
  calc
    A.conjTranspose * column b = A.conjTranspose * (A * column b) := by rw [hcol]
    _ = (A.conjTranspose * A) * column b := (Matrix.mul_assoc _ _ _).symm
    _ = column b := by rw [hA, Matrix.one_mul]

/-- The actual rank-one operator commutes with a unitary fixing its vector. -/
theorem contraction_commutes_of_fixed (A : PairMatrix ι) (b : PairVector ι)
    (hA : A.conjTranspose * A = 1) (hb : A.mulVec b = b) :
    contraction b * A = A * contraction b := by
  have hcol : A * column b = column b := by rw [mul_column, hb]
  have hadj := adjoint_fixes_column A b hA hb
  have hrow : (column b).conjTranspose * A = (column b).conjTranspose := by
    have h := congrArg Matrix.conjTranspose hadj
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  rw [← column_mul_conjTranspose]
  calc
    (column b * (column b).conjTranspose) * A =
        column b * ((column b).conjTranspose * A) := Matrix.mul_assoc _ _ _
    _ = column b * (column b).conjTranspose := by rw [hrow]
    _ = (A * column b) * (column b).conjTranspose := by rw [hcol]
    _ = A * (column b * (column b).conjTranspose) := Matrix.mul_assoc _ _ _

/-- Invariance of `vec(B) vec(B)†` is a consequence of the actual tensor-form
identity and unitarity. Neither invariance nor membership is an assumption. -/
theorem form_contraction_commutes (U B : Matrix ι ι ℂ)
    (hU : U.conjTranspose * U = 1) (hB : U * B * U.transpose = B) :
    contraction (vec B) * tensorSquareMatrix U =
      tensorSquareMatrix U * contraction (vec B) :=
  contraction_commutes_of_fixed _ _ (tensorSquareMatrix_left_unitary U hU)
    (vec_fixed U B hB)


/-- The covariant equation uses the inverse form matrix when passed to the
tensor contraction. This is an actual application of the convention bridge. -/
theorem covariant_inverse_contraction_commutes
    (U C : (Matrix ι ι ℂ)ˣ)
    (hU : (U : Matrix ι ι ℂ).conjTranspose * (U : Matrix ι ι ℂ) = 1)
    (hC : (U : Matrix ι ι ℂ).transpose * (C : Matrix ι ι ℂ) *
      (U : Matrix ι ι ℂ) = (C : Matrix ι ι ℂ)) :
    contraction (vec ((C⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)) *
        tensorSquareMatrix (U : Matrix ι ι ℂ) =
      tensorSquareMatrix (U : Matrix ι ι ℂ) *
        contraction (vec ((C⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)) := by
  apply form_contraction_commutes _ _ hU
  have h := (FormConventionBridge.covariant_iff_tensor_inverse U C 1).mp
    (by simpa using hC)
  simpa using h

@[simp] theorem vec_eq_zero_iff (B : Matrix ι ι ℂ) : vec B = 0 ↔ B = 0 := by
  constructor
  · intro h
    ext i j
    exact congrFun h (i, j)
  · intro h
    subst B
    rfl


/-- The range lies in the line of `b`, directly from the actual entries. -/
theorem contraction_mulVec (b x : PairVector ι) :
    (contraction b).mulVec x = (∑ q, star (b q) * x q) • b := by
  funext p
  simp only [Matrix.mulVec, dotProduct, contraction, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- For nonzero `b` the image is exactly its one-dimensional span, rather
than merely being given a name suggesting a rank-one matrix. -/
theorem contraction_range (b : PairVector ι) (hb : b ≠ 0) :
    (Matrix.toLin' (contraction b)).range = Submodule.span ℂ {b} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change (contraction b).mulVec x ∈ Submodule.span ℂ {b}
    rw [contraction_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton b))
  · apply Submodule.span_le.mpr
    intro y hy
    have hyb : y = b := Set.mem_singleton_iff.mp hy
    subst y
    obtain ⟨p, hp⟩ : ∃ p, b p ≠ 0 := by
      by_contra hn
      apply hb
      funext p
      by_contra hp
      exact hn ⟨p, hp⟩
    have hstar : star (b p) ≠ 0 := by simpa using hp
    refine ⟨(fun q => if q = p then (star (b p))⁻¹ else 0), ?_⟩
    change (contraction b).mulVec _ = b
    rw [contraction_mulVec]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [mul_inv_cancel₀ hstar, one_smul]

/-! ## Actual coefficient independence, proved by two-by-two minors -/

/-- Every minor of the scaled outer product vanishes. This is the only
rank-one fact used in the independence proof. -/
theorem scaled_contraction_minor (z : ℂ) (b : PairVector ι)
    (p q r s : ι × ι) :
    (z * contraction b p r) * (z * contraction b q s) =
      (z * contraction b p s) * (z * contraction b q r) := by
  simp only [contraction]
  ring

/-- No relation between identity and physical flip exists if two basis
indices are distinct. The coefficients are read at two actual entries. -/
theorem identity_flip_coefficients (a b : ι) (hab : a ≠ b) (x y : ℂ)
    (h : x • (1 : PairMatrix ι) + y • flipMatrix = 0) : x = 0 ∧ y = 0 := by
  have hx := congrArg (fun M : PairMatrix ι => M (a, b) (a, b)) h
  have hy := congrArg (fun M : PairMatrix ι => M (a, b) (b, a)) h
  constructor
  · simpa [Matrix.one_apply, flipMatrix, Prod.ext_iff, hab, hab.symm] using hx
  · simpa [Matrix.one_apply, flipMatrix, Prod.ext_iff, hab, hab.symm] using hy

/-- If there are three distinct underlying indices, no nonzero outer product
lies in the span of identity and flip. No symmetry assumption on `v` is used. -/
theorem identity_flip_contraction_coefficients
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (v : PairVector ι) (hv : v ≠ 0) (x y z : ℂ)
    (h : x • (1 : PairMatrix ι) + y • flipMatrix + z • contraction v = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have he (p q : ι × ι) :
      x * (if p = q then 1 else 0) +
        y * (if p.swap = q then 1 else 0) + z * contraction v p q = 0 := by
    have hh := congrArg (fun M : PairMatrix ι => M p q) h
    simpa [Matrix.one_apply, flipMatrix, smul_eq_mul] using hh
  have hpp : z * contraction v (a, b) (a, b) = -x := by
    have hh := he (a, b) (a, b)
    simp [Prod.ext_iff, hab, hab.symm] at hh
    linear_combination hh
  have hqq : z * contraction v (a, c) (a, c) = -x := by
    have hh := he (a, c) (a, c)
    simp [Prod.ext_iff, hac, hac.symm] at hh
    linear_combination hh
  have hpq : z * contraction v (a, b) (a, c) = 0 := by
    simpa [Prod.ext_iff, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
      using he (a, b) (a, c)
  have hqp : z * contraction v (a, c) (a, b) = 0 := by
    simpa [Prod.ext_iff, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
      using he (a, c) (a, b)
  have hminor := scaled_contraction_minor z v (a, b) (a, c) (a, b) (a, c)
  rw [hpp, hqq, hpq, hqp] at hminor
  have hxx : x * x = 0 := by simpa using hminor
  have hx : x = 0 := (mul_eq_zero.mp hxx).elim id id
  have hrr : z * contraction v (a, a) (a, a) = -y := by
    have hh := he (a, a) (a, a)
    simp [hx] at hh
    linear_combination hh
  have hss : z * contraction v (b, b) (b, b) = -y := by
    have hh := he (b, b) (b, b)
    simp [hx] at hh
    linear_combination hh
  have hrs : z * contraction v (a, a) (b, b) = 0 := by
    simpa [hx, Prod.ext_iff, hab] using he (a, a) (b, b)
  have hsr : z * contraction v (b, b) (a, a) = 0 := by
    simpa [hx, Prod.ext_iff, hab.symm] using he (b, b) (a, a)
  have hminor' := scaled_contraction_minor z v (a, a) (b, b) (a, a) (b, b)
  rw [hrr, hss, hrs, hsr] at hminor'
  have hyy : y * y = 0 := by simpa using hminor'
  have hy : y = 0 := (mul_eq_zero.mp hyy).elim id id
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra hn
    apply hv
    funext p
    by_contra hp
    exact hn ⟨p, hp⟩
  have hz : z * (v p * star (v p)) = 0 := by
    simpa [hx, hy, contraction] using he p p
  refine ⟨hx, hy, (mul_eq_zero.mp hz).resolve_right ?_⟩
  exact mul_ne_zero hp (by simpa using hp)

/-- Choose actual distinct coordinates from a cardinal lower bound. -/
def indexEmbedding (n : ℕ) (h : n ≤ Fintype.card ι) : Fin n ↪ ι where
  toFun i := (Fintype.equivFin ι).symm ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  inj' := by
    intro i j hij
    have hh := (Fintype.equivFin ι).symm.injective hij
    exact Fin.ext (congrArg (fun k : Fin (Fintype.card ι) => k.val) hh)

/-- The two concrete matrices as a finite family. -/
def unitaryGenerators : Fin 2 → PairMatrix ι := ![1, flipMatrix]

/-- The three concrete matrices, with the unnormalized outer product. -/
def formGenerators (b : PairVector ι) : Fin 3 → PairMatrix ι :=
  ![1, flipMatrix, contraction b]

/-- The coefficient theorem is the usual Mathlib linear independence. -/
theorem unitaryGenerators_linearIndependent (hd : 2 ≤ Fintype.card ι) :
    LinearIndependent ℂ (unitaryGenerators (ι := ι)) := by
  classical
  let e := indexEmbedding (ι := ι) 2 hd
  have h01 : e 0 ≠ e 1 := by
    intro h
    have hh := e.injective h
    exact (by decide : (0 : Fin 2) ≠ 1) hh
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hh : w 0 • (1 : PairMatrix ι) + w 1 • flipMatrix = 0 := by
    simpa [unitaryGenerators, Fin.sum_univ_two] using hw
  obtain ⟨h0, h1⟩ := identity_flip_coefficients (e 0) (e 1) h01 (w 0) (w 1) hh
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-- Three actual independent commutant candidates whenever `d ≥ 3` and
`b ≠ 0`. In dimension two an antisymmetric rank-one contraction can instead
lie in the identity/flip span, so the dimension restriction is substantive. -/
theorem formGenerators_linearIndependent (hd : 3 ≤ Fintype.card ι)
    (b : PairVector ι) (hb : b ≠ 0) :
    LinearIndependent ℂ (formGenerators b) := by
  classical
  let e := indexEmbedding (ι := ι) 3 hd
  have h01 : e 0 ≠ e 1 := by
    intro h
    exact (by decide : (0 : Fin 3) ≠ 1) (e.injective h)
  have h02 : e 0 ≠ e 2 := by
    intro h
    exact (by decide : (0 : Fin 3) ≠ 2) (e.injective h)
  have h12 : e 1 ≠ e 2 := by
    intro h
    exact (by decide : (1 : Fin 3) ≠ 2) (e.injective h)
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hh : w 0 • (1 : PairMatrix ι) + w 1 • flipMatrix +
      w 2 • contraction b = 0 := by
    simpa [formGenerators, Fin.sum_univ_three, add_assoc] using hw
  obtain ⟨h0, h1, h2⟩ := identity_flip_contraction_coefficients
    (e 0) (e 1) (e 2) h01 h02 h12 b hb (w 0) (w 1) (w 2) hh
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2


/-! ## The actual matrix commutant, its lower bounds and conditional spans -/

/-- All matrices commuting with every actual tensor-square matrix. The
indexing family may be infinite, and need not be a group representation. -/
def pairCommutant {G : Type*} (U : G → Matrix ι ι ℂ) :
    Submodule ℂ (PairMatrix ι) where
  carrier := {T | ∀ g, T * tensorSquareMatrix (U g) = tensorSquareMatrix (U g) * T}
  zero_mem' := by intro g; simp
  add_mem' := by
    intro T S hT hS g
    simp only [add_mul, mul_add, hT g, hS g]
  smul_mem' := by
    intro z T hT g
    simp only [smul_mul_assoc, mul_smul_comm, hT g]

@[simp] theorem mem_pairCommutant_iff {G : Type*} (U : G → Matrix ι ι ℂ)
    (T : PairMatrix ι) :
    T ∈ pairCommutant U ↔
      ∀ g, T * tensorSquareMatrix (U g) = tensorSquareMatrix (U g) * T := Iff.rfl

/-- The concrete two-generator subspace, not a proposed definition of the
commutant. Its inclusion and dimension are proved separately. -/
def unitarySpan : Submodule ℂ (PairMatrix ι) :=
  Submodule.span ℂ (Set.range unitaryGenerators)

def formSpan (b : PairVector ι) : Submodule ℂ (PairMatrix ι) :=
  Submodule.span ℂ (Set.range (formGenerators b))

theorem unitarySpan_le_pairCommutant {G : Type*} (U : G → Matrix ι ι ℂ) :
    unitarySpan ≤ pairCommutant U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact fun g => identity_commutes (U g)
  · exact fun g => flip_commutes (U g)

theorem formSpan_le_pairCommutant {G : Type*} (U : G → Matrix ι ι ℂ)
    (B : Matrix ι ι ℂ) (hU : ∀ g, (U g).conjTranspose * U g = 1)
    (hB : ∀ g, U g * B * (U g).transpose = B) :
    formSpan (vec B) ≤ pairCommutant U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact fun g => identity_commutes (U g)
  · exact fun g => flip_commutes (U g)
  · exact fun g => form_contraction_commutes (U g) B (hU g) (hB g)

theorem finrank_unitarySpan (hd : 2 ≤ Fintype.card ι) :
    Module.finrank ℂ (unitarySpan (ι := ι)) = 2 := by
  simpa [unitarySpan] using finrank_span_eq_card (unitaryGenerators_linearIndependent hd)

theorem finrank_formSpan (hd : 3 ≤ Fintype.card ι)
    (b : PairVector ι) (hb : b ≠ 0) :
    Module.finrank ℂ (formSpan b) = 3 := by
  simpa [formSpan] using finrank_span_eq_card (formGenerators_linearIndependent hd b hb)

/-- These lower bounds follow from the actual commuting generators. -/
theorem two_le_finrank_pairCommutant {G : Type*} (U : G → Matrix ι ι ℂ)
    (hd : 2 ≤ Fintype.card ι) :
    2 ≤ Module.finrank ℂ (pairCommutant U) := by
  rw [← finrank_unitarySpan hd]
  exact Submodule.finrank_mono (unitarySpan_le_pairCommutant U)

theorem three_le_finrank_pairCommutant {G : Type*} (U : G → Matrix ι ι ℂ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hU : ∀ g, (U g).conjTranspose * U g = 1)
    (hB : ∀ g, U g * B * (U g).transpose = B) :
    3 ≤ Module.finrank ℂ (pairCommutant U) := by
  have hv : vec B ≠ 0 := by simpa using hBn
  rw [← finrank_formSpan hd (vec B) hv]
  exact Submodule.finrank_mono (formSpan_le_pairCommutant U B hU hB)

/-- A dimension-two hypothesis now implies the desired actual span equality;
it does not import a chosen basis or the desired span as a hypothesis. -/
theorem pairCommutant_eq_unitarySpan_of_finrank_two {G : Type*}
    (U : G → Matrix ι ι ℂ) (hd : 2 ≤ Fintype.card ι)
    (hC : Module.finrank ℂ (pairCommutant U) = 2) :
    pairCommutant U = unitarySpan := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (unitarySpan_le_pairCommutant U)
  rw [finrank_unitarySpan hd, hC]

/-- In the exact tensor-form case dimension three similarly forces the
actual identity/flip/contraction span. The dimension itself is not claimed. -/
theorem pairCommutant_eq_formSpan_of_finrank_three {G : Type*}
    (U : G → Matrix ι ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hU : ∀ g, (U g).conjTranspose * U g = 1)
    (hB : ∀ g, U g * B * (U g).transpose = B)
    (hC : Module.finrank ℂ (pairCommutant U) = 3) :
    pairCommutant U = formSpan (vec B) := by
  have hv : vec B ≠ 0 := by simpa using hBn
  symm
  apply Submodule.eq_of_le_of_finrank_eq (formSpan_le_pairCommutant U B hU hB)
  rw [finrank_formSpan hd (vec B) hv, hC]


/-! ## Faithful transport to the actual tensor-product commutant -/

open FiniteMomentCommutant

private def reverseCurry : (ι → ι → ℂ) ≃ₗ[ℂ] PairVector ι where
  toFun f p := f p.2 p.1
  invFun b j i := b (i, j)
  left_inv f := rfl
  right_inv b := by funext p; cases p; rfl
  map_add' f g := rfl
  map_smul' z f := rfl

/-- A genuine coordinate equivalence, constructed from the finite-product
universal property, not supplied as an intertwining hypothesis. -/
def tensorCoordinates : TensorSquare ι ≃ₗ[ℂ] PairVector ι :=
  (TensorProduct.piScalarRight ℂ ℂ (ι → ℂ) ι).trans reverseCurry

@[simp] theorem tensorCoordinates_tmul (u v : ι → ℂ) :
    tensorCoordinates (u ⊗ₜ[ℂ] v) = fun p => u p.1 * v p.2 := by
  funext p
  simp [tensorCoordinates, reverseCurry, smul_eq_mul, mul_comm]

/-- The equivalence sends the real tensor-product action to the explicitly
constructed pair matrix. Checked on pure tensors, then extended linearly. -/
theorem tensorCoordinates_intertwines {G : Type*} [Group G]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (g : G) (x : TensorSquare ι) :
    tensorCoordinates (tensorSquareRepresentation ρ g x) =
      Matrix.toLin' (tensorSquareMatrix (matrixValue ρ g)) (tensorCoordinates x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      rw [tensorSquareRepresentation_apply_tmul, tensorCoordinates_tmul,
        tensorCoordinates_tmul]
      funext p
      change ((matrixValue ρ g).mulVec u) p.1 * ((matrixValue ρ g).mulVec v) p.2 =
        (tensorSquareMatrix (matrixValue ρ g)).mulVec (fun q => u q.1 * v q.2) p
      simp only [Matrix.mulVec, dotProduct, tensorSquareMatrix, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Literal matrices on the pair basis become actual endomorphisms of
`V ⊗ V` by conjugation with the constructed coordinate equivalence. -/
def matrixToTensorEnd : PairMatrix ι ≃ₗ[ℂ] Module.End ℂ (TensorSquare ι) :=
  Matrix.toLin'.trans tensorCoordinates.symm.conj

theorem matrixToTensorEnd_coordinates (T : PairMatrix ι) (x : TensorSquare ι) :
    tensorCoordinates (matrixToTensorEnd T x) = Matrix.toLin' T (tensorCoordinates x) := by
  change tensorCoordinates (tensorCoordinates.symm _) = _
  exact tensorCoordinates.apply_symm_apply _

theorem matrixToTensorEnd_mul (S T : PairMatrix ι) :
    matrixToTensorEnd (S * T) = (matrixToTensorEnd S).comp (matrixToTensorEnd T) := by
  apply LinearMap.ext
  intro x
  apply tensorCoordinates.injective
  simp only [matrixToTensorEnd_coordinates, LinearMap.comp_apply, Matrix.toLin'_mul]

@[simp] theorem matrixToTensorEnd_tensorSquareMatrix {G : Type*} [Group G]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (g : G) :
    matrixToTensorEnd (tensorSquareMatrix (matrixValue ρ g)) =
      tensorSquareRepresentation ρ g := by
  apply LinearMap.ext
  intro x
  apply tensorCoordinates.injective
  rw [matrixToTensorEnd_coordinates]
  exact (tensorCoordinates_intertwines ρ g x).symm

@[simp] theorem matrixToTensorEnd_one :
    matrixToTensorEnd (1 : PairMatrix ι) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply tensorCoordinates.injective
  rw [matrixToTensorEnd_coordinates]
  simp

/-- The transported matrix is the physical flip on actual pure tensors. -/
theorem matrixToTensorEnd_flip_tmul (u v : ι → ℂ) :
    matrixToTensorEnd flipMatrix (u ⊗ₜ[ℂ] v) = v ⊗ₜ[ℂ] u := by
  apply tensorCoordinates.injective
  rw [matrixToTensorEnd_coordinates]
  change flipMatrix.mulVec (tensorCoordinates (u ⊗ₜ[ℂ] v)) =
    tensorCoordinates (v ⊗ₜ[ℂ] u)
  funext p
  rw [flip_mulVec]
  simp [tensorCoordinates_tmul, mul_comm]

/-- The source's vectorized form as a vector in the actual tensor product. -/
def formTensor (B : Matrix ι ι ℂ) : TensorSquare ι :=
  tensorCoordinates.symm (vec B)

@[simp] theorem formTensor_coordinates (B : Matrix ι ι ℂ) :
    tensorCoordinates (formTensor B) = vec B := tensorCoordinates.apply_symm_apply _


/-- Written as the source's literal sum of basis tensors. The basis vectors
are displayed as Kronecker-delta functions to make their meaning explicit. -/
theorem formTensor_eq_sum (B : Matrix ι ι ℂ) :
    formTensor B = ∑ i, ∑ j, B i j •
      ((fun k => if k = i then (1 : ℂ) else 0) ⊗ₜ[ℂ]
        (fun k => if k = j then (1 : ℂ) else 0)) := by
  apply tensorCoordinates.injective
  rw [formTensor_coordinates]
  simp only [map_sum, map_smul, tensorCoordinates_tmul]
  funext p
  simp [vec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, ite_mul]

/-- Membership in the actual tensor-product commutant is equivalent to the
actual pair-matrix commutation equations. Neither side is postulated. -/
theorem matrixToTensorEnd_mem_iff {G : Type*} [Group G]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (T : PairMatrix ι) :
    matrixToTensorEnd T ∈ tensorSquareCommutant ρ ↔
      T ∈ pairCommutant (matrixValue ρ) := by
  rw [mem_tensorSquareCommutant_iff, mem_pairCommutant_iff]
  constructor
  · intro h g
    apply matrixToTensorEnd.injective
    simpa only [matrixToTensorEnd_mul, matrixToTensorEnd_tensorSquareMatrix] using h g
  · intro h g
    have hh := congrArg matrixToTensorEnd (h g)
    simpa only [matrixToTensorEnd_mul, matrixToTensorEnd_tensorSquareMatrix] using hh

/-- Restriction of the constructed equivalence to the two actual commutants. -/
def pairCommutantEquiv {G : Type*} [Group G]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) :
    pairCommutant (matrixValue ρ) ≃ₗ[ℂ] tensorSquareCommutant ρ :=
  matrixToTensorEnd.ofSubmodules _ _ (by
    ext T
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact (matrixToTensorEnd_mem_iff ρ A).mpr hA
    · intro hT
      refine ⟨matrixToTensorEnd.symm T, ?_, matrixToTensorEnd.apply_symm_apply T⟩
      apply (matrixToTensorEnd_mem_iff ρ _).mp
      simpa only [LinearEquiv.apply_symm_apply] using hT)

theorem finrank_pairCommutant_eq_tensorSquareCommutant {G : Type*} [Group G]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) :
    Module.finrank ℂ (pairCommutant (matrixValue ρ)) =
      Module.finrank ℂ (tensorSquareCommutant ρ) :=
  (pairCommutantEquiv ρ).finrank_eq

/-- The already derived Reynolds/character formula now applies to these
literal matrices, with no equality-of-dimensions assumption. -/
theorem fourthMoment_eq_finrank_pairCommutant {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ) :
    FiniteMoment.fourthMoment (matrixValue ρ) =
      (Module.finrank ℂ (pairCommutant (matrixValue ρ)) : ℝ) := by
  rw [finrank_pairCommutant_eq_tensorSquareCommutant]
  exact fourthMoment_eq_finrank_tensorSquareCommutant ρ hρ

/-- Exact unitary fourth moment two forces the concrete identity/flip span.
The finite moment identity and independent-vector argument are both used. -/
theorem pairCommutant_eq_unitarySpan_of_moment_two
    {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (matrixValue ρ) = 2) :
    pairCommutant (matrixValue ρ) = unitarySpan := by
  apply pairCommutant_eq_unitarySpan_of_finrank_two _ hd
  have h := (fourthMoment_eq_finrank_pairCommutant ρ hρ).symm.trans hm
  exact_mod_cast h

/-- Exact tensor-form preservation and fourth moment three force the
concrete three-generator span. This is not a finite-group classification. -/
theorem pairCommutant_eq_formSpan_of_moment_three
    {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, matrixValue ρ g * B * (matrixValue ρ g).transpose = B)
    (hm : FiniteMoment.fourthMoment (matrixValue ρ) = 3) :
    pairCommutant (matrixValue ρ) = formSpan (vec B) := by
  apply pairCommutant_eq_formSpan_of_finrank_three _ hd B hBn hρ hB
  have h := (fourthMoment_eq_finrank_pairCommutant ρ hρ).symm.trans hm
  exact_mod_cast h

/-- The actual tensor-product commutant is precisely the transported pair
commutant, so the preceding span equalities apply to the original action. -/
theorem tensorSquareCommutant_eq_map_pairCommutant {G : Type*} [Group G]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) :
    tensorSquareCommutant ρ =
      (pairCommutant (matrixValue ρ)).map matrixToTensorEnd.toLinearMap := by
  ext T
  constructor
  · intro hT
    refine ⟨matrixToTensorEnd.symm T, ?_, matrixToTensorEnd.apply_symm_apply T⟩
    apply (matrixToTensorEnd_mem_iff ρ _).mp
    simpa using hT
  · rintro ⟨S, hS, rfl⟩
    exact (matrixToTensorEnd_mem_iff ρ S).mpr hS


/-- A dimension assumption on the original, actual tensor commutant gives
the concrete transported identity/flip span, not just a coordinate analogue. -/
theorem tensorSquareCommutant_eq_mappedUnitarySpan_of_finrank_two
    {G : Type*} [Group G] (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (hd : 2 ≤ Fintype.card ι)
    (hC : Module.finrank ℂ (tensorSquareCommutant ρ) = 2) :
    tensorSquareCommutant ρ =
      (unitarySpan (ι := ι)).map matrixToTensorEnd.toLinearMap := by
  have hp : Module.finrank ℂ (pairCommutant (matrixValue ρ)) = 2 := by
    rw [finrank_pairCommutant_eq_tensorSquareCommutant, hC]
  rw [tensorSquareCommutant_eq_map_pairCommutant,
    pairCommutant_eq_unitarySpan_of_finrank_two _ hd hp]

theorem tensorSquareCommutant_eq_mappedFormSpan_of_finrank_three
    {G : Type*} [Group G] (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (hρ : IsUnitary ρ) (hd : 3 ≤ Fintype.card ι)
    (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, matrixValue ρ g * B * (matrixValue ρ g).transpose = B)
    (hC : Module.finrank ℂ (tensorSquareCommutant ρ) = 3) :
    tensorSquareCommutant ρ =
      (formSpan (vec B)).map matrixToTensorEnd.toLinearMap := by
  have hp : Module.finrank ℂ (pairCommutant (matrixValue ρ)) = 3 := by
    rw [finrank_pairCommutant_eq_tensorSquareCommutant, hC]
  rw [tensorSquareCommutant_eq_map_pairCommutant,
    pairCommutant_eq_formSpan_of_finrank_three _ hd B hBn hρ hB hp]

end

end AdditiveDichotomyRebuild.DesignCommutantGenerators
