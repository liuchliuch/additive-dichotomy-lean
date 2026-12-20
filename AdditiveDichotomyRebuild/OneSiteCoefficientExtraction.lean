import AdditiveDichotomyRebuild.OneSitePauliAlgebra

/-!
# Coefficient extraction from one-site overlaps

Two finite matrix expansions share a single two-dimensional factor
and have separate tensor factors for their tails. Real linear independence
of Hermitian tails implies complex linear independence. This allows a
signed commutation relation on the overlap to be read coefficient by
coefficient. The finite coefficient criterion is expressed using
`LinearIndependent`.

The argument takes the expansions as input. For a nonzero operator
with signed self-overlap, its Hermitian one-site coefficients lie in
the span of the identity and one Pauli axis.
-/

namespace AdditiveDichotomyRebuild.OneSiteCoefficientExtraction

open scoped BigOperators Matrix
open OneSitePauliAlgebra

noncomputable section

/-! ## Exact independence hypotheses and the real-to-complex bridge -/

/-- The full finite coefficient criterion, with no orthogonality or chosen dual
functionals assumed. In particular, `𝕜 = ℝ` means genuine real independence. -/
def FiniteIndependent {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [Fintype ι] (v : ι → V) : Prop :=
  ∀ c : ι → 𝕜, (∑ a, c a • v a) = 0 → ∀ a, c a = 0

/-- This criterion is the usual finite-family notion, not an extra premise. -/
theorem finiteIndependent_iff_linearIndependent
    {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [Fintype ι] (v : ι → V) :
    FiniteIndependent (𝕜 := 𝕜) v ↔ LinearIndependent 𝕜 v := by
  classical
  rw [Fintype.linearIndependent_iff]
  simp only [FiniteIndependent, funext_iff, Matrix.zero_apply]

/-- Hermiticity of a tail of any finite dimension, not just a unary matrix. -/
def TailHermitian {m : Type*} (B : Matrix m m ℂ) : Prop :=
  B.conjTranspose = B

private theorem real_smul_entry {m n : Type*} (r : ℝ)
    (M : Matrix m n ℂ) (i : m) (j : n) :
    (r • M) i j = (r : ℂ) * M i j := by
  change r • (M i j) = (r : ℂ) * M i j
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem real_smul_matrix {m n : Type*} (r : ℝ)
    (M : Matrix m n ℂ) : r • M = (r : ℂ) • M := by
  apply Matrix.ext
  intro i j
  exact real_smul_entry r M i j

private theorem two_re (z : ℂ) :
    (2 : ℂ) * (z.re : ℂ) = z + star z := by
  apply Complex.ext <;>
    simp [Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring

private theorem two_I_im (z : ℂ) :
    (2 * Complex.I) * (z.im : ℂ) = z - star z := by
  apply Complex.ext <;>
    simp [Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring

/-- Hermitian tails that are independent over ℝ are independent over ℂ.
The proof conjugate-transposes a proposed complex relation and separates its
real and imaginary coefficient vectors. It does not assume a complex basis. -/
theorem hermitian_complex_independent_of_real
    {ι m : Type*} [Fintype ι] (B : ι → Matrix m m ℂ)
    (hH : ∀ a, TailHermitian (B a))
    (hR : FiniteIndependent (𝕜 := ℝ) B) :
    FiniteIndependent (𝕜 := ℂ) B := by
  classical
  intro c hc
  have hentry (i j : m) : ∑ a, c a * B a i j = 0 := by
    have h := congrArg (fun M : Matrix m m ℂ => M i j) hc
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] using h
  have hHerm (a : ι) (i j : m) : star (B a j i) = B a i j := by
    have h := congrArg (fun M : Matrix m m ℂ => M i j) (hH a)
    simpa only [Matrix.conjTranspose_apply] using h
  have hconj (i j : m) : ∑ a, star (c a) * B a i j = 0 := by
    have h := congrArg (starRingEnd ℂ) (hentry j i)
    simp only [map_sum, map_mul, map_zero] at h
    change (∑ a, star (c a) * star (B a j i)) = 0 at h
    simpa only [hHerm] using h
  have hre (i j : m) : ∑ a, ((c a).re : ℂ) * B a i j = 0 := by
    have htwo : (2 : ℂ) * (∑ a, ((c a).re : ℂ) * B a i j) = 0 := by
      calc
        _ = (∑ a, c a * B a i j) +
            (∑ a, star (c a) * B a i j) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          rw [← mul_assoc, two_re, add_mul]
        _ = 0 := by rw [hentry, hconj]; simp
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have him (i j : m) : ∑ a, ((c a).im : ℂ) * B a i j = 0 := by
    have htwo : (2 * Complex.I) *
        (∑ a, ((c a).im : ℂ) * B a i j) = 0 := by
      calc
        _ = (∑ a, c a * B a i j) -
            (∑ a, star (c a) * B a i j) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          rw [← mul_assoc, two_I_im, sub_mul]
        _ = 0 := by rw [hentry, hconj]; simp
    exact (mul_eq_zero.mp htwo).resolve_left (by simp)
  have hreM : (∑ a, (c a).re • B a) = 0 := by
    apply Matrix.ext
    intro i j
    simpa only [Matrix.sum_apply, real_smul_entry, Matrix.zero_apply] using hre i j
  have himM : (∑ a, (c a).im • B a) = 0 := by
    apply Matrix.ext
    intro i j
    simpa only [Matrix.sum_apply, real_smul_entry, Matrix.zero_apply] using him i j
  have hre0 := hR (fun a => (c a).re) hreM
  have him0 := hR (fun a => (c a).im) himM
  intro a
  apply Complex.ext <;> simp [hre0 a, him0 a]

theorem hermitian_linearIndependent_complex_of_real
    {ι m : Type*} [Fintype ι] (B : ι → Matrix m m ℂ)
    (hH : ∀ a, TailHermitian (B a)) (hR : LinearIndependent ℝ B) :
    LinearIndependent ℂ B := by
  apply (finiteIndependent_iff_linearIndependent B).mp
  exact hermitian_complex_independent_of_real B hH
    ((finiteIndependent_iff_linearIndependent B).mpr hR)

/-! ## Independence of the two disjoint tails -/

/-- Entrywise Kronecker product, with the order of the tail factors fixed. -/
def tailTensor {m n : Type*} (B : Matrix m m ℂ) (D : Matrix n n ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  fun p q => B p.1 q.1 * D p.2 q.2

/-- Two successive uses of scalar coefficient independence separate a double
sum. This is the actual tensor-tail independence step in the source proof. -/
theorem independent_tail_coefficients
    {ι κ m n : Type*} [Fintype ι] [Fintype κ]
    (B : ι → Matrix m m ℂ) (D : κ → Matrix n n ℂ)
    (hB : FiniteIndependent (𝕜 := ℂ) B)
    (hD : FiniteIndependent (𝕜 := ℂ) D)
    (c : ι → κ → ℂ)
    (hc : ∀ i j k l, ∑ a, ∑ b, c a b * B a i j * D b k l = 0) :
    ∀ a b, c a b = 0 := by
  classical
  have hinner (k l : n) (a : ι) : ∑ b, c a b * D b k l = 0 := by
    apply hB (fun a => ∑ b, c a b * D b k l) ?_ a
    apply Matrix.ext
    intro i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    calc
      _ = ∑ a, ∑ b, c a b * B a i j * D b k l := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b hb
        ring
      _ = 0 := hc i j k l
  intro a b
  apply hD (c a) ?_ b
  apply Matrix.ext
  intro k l
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] using hinner k l a

/-- The tensor products themselves form a complex-independent family. -/
theorem tailTensor_independent
    {ι κ m n : Type*} [Fintype ι] [Fintype κ]
    (B : ι → Matrix m m ℂ) (D : κ → Matrix n n ℂ)
    (hB : FiniteIndependent (𝕜 := ℂ) B)
    (hD : FiniteIndependent (𝕜 := ℂ) D) :
    FiniteIndependent (𝕜 := ℂ) (fun p : ι × κ => tailTensor (B p.1) (D p.2)) := by
  classical
  intro c hc p
  apply independent_tail_coefficients B D hB hD (fun a b => c (a, b)) ?_ p.1 p.2
  intro i j k l
  have h := congrArg (fun M : Matrix (m × n) (m × n) ℂ => M (i, k) (j, l)) hc
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    Fintype.sum_prod_type, tailTensor, mul_assoc] using h

/-- In particular, real-independent Hermitian tails suffice on both sides.
The two families may have different lengths and tail dimensions. -/
theorem hermitian_tailTensor_complex_independent
    {ι κ m n : Type*} [Fintype ι] [Fintype κ]
    (B : ι → Matrix m m ℂ) (D : κ → Matrix n n ℂ)
    (hBH : ∀ a, TailHermitian (B a)) (hDH : ∀ b, TailHermitian (D b))
    (hBR : FiniteIndependent (𝕜 := ℝ) B)
    (hDR : FiniteIndependent (𝕜 := ℝ) D) :
    FiniteIndependent (𝕜 := ℂ) (fun p : ι × κ => tailTensor (B p.1) (D p.2)) :=
  tailTensor_independent B D
    (hermitian_complex_independent_of_real B hBH hBR)
    (hermitian_complex_independent_of_real D hDH hDR)

/-! ## Concrete placement matrices and their products -/

/-- `A ⊗ B ⊗ I`, acting on the common qubit and the left tail. -/
def leftEmbed {m n : Type*} [DecidableEq n]
    (A : UnaryMatrix) (B : Matrix m m ℂ) :
    Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) ℂ :=
  fun p q => if p.2.2 = q.2.2 then A p.1 q.1 * B p.2.1 q.2.1 else 0

/-- `C ⊗ I ⊗ D`, acting on the same qubit and the right tail. -/
def rightEmbed {m n : Type*} [DecidableEq m]
    (C : UnaryMatrix) (D : Matrix n n ℂ) :
    Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) ℂ :=
  fun p q => if p.2.1 = q.2.1 then C p.1 q.1 * D p.2.2 q.2.2 else 0

def tripleTensor {m n : Type*} (A : UnaryMatrix)
    (B : Matrix m m ℂ) (D : Matrix n n ℂ) :
    Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) ℂ :=
  fun p q => A p.1 q.1 * B p.2.1 q.2.1 * D p.2.2 q.2.2

/-- Multiplication is proved by summing matrix entries and collapsing the two
identity-factor Kronecker deltas. No tensor multiplicativity axiom is used. -/
theorem leftEmbed_mul_rightEmbed
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A C : UnaryMatrix) (B : Matrix m m ℂ) (D : Matrix n n ℂ) :
    leftEmbed A B * rightEmbed C D = tripleTensor (A * C) B D := by
  apply Matrix.ext
  intro p q
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, leftEmbed, rightEmbed,
    tripleTensor, ite_mul, mul_ite, zero_mul, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const_zero]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  ring

theorem rightEmbed_mul_leftEmbed
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A C : UnaryMatrix) (B : Matrix m m ℂ) (D : Matrix n n ℂ) :
    rightEmbed C D * leftEmbed A B = tripleTensor (C * A) B D := by
  apply Matrix.ext
  intro p q
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, leftEmbed, rightEmbed,
    tripleTensor, ite_mul, mul_ite, zero_mul, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const_zero]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  ring

def leftOverlap {ι m n : Type*} [Fintype ι] [DecidableEq n]
    (A : ι → UnaryMatrix) (B : ι → Matrix m m ℂ) :
    Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) ℂ :=
  ∑ a, leftEmbed (A a) (B a)

def rightOverlap {κ m n : Type*} [Fintype κ] [DecidableEq m]
    (C : κ → UnaryMatrix) (D : κ → Matrix n n ℂ) :
    Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) ℂ :=
  ∑ b, rightEmbed (C b) (D b)

def tensorSum {ι κ m n : Type*} [Fintype ι] [Fintype κ]
    (K : ι → κ → UnaryMatrix) (B : ι → Matrix m m ℂ)
    (D : κ → Matrix n n ℂ) :
    Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) ℂ :=
  ∑ a, ∑ b, tripleTensor (K a b) (B a) (D b)

theorem leftOverlap_mul_rightOverlap
    {ι κ m n : Type*} [Fintype ι] [Fintype κ] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : ι → UnaryMatrix) (B : ι → Matrix m m ℂ)
    (C : κ → UnaryMatrix) (D : κ → Matrix n n ℂ) :
    leftOverlap A B * rightOverlap C D =
      tensorSum (fun a b => A a * C b) B D := by
  simp only [leftOverlap, rightOverlap, tensorSum, Finset.sum_mul,
    Finset.mul_sum, leftEmbed_mul_rightEmbed]
  exact Finset.sum_comm

theorem rightOverlap_mul_leftOverlap
    {ι κ m n : Type*} [Fintype ι] [Fintype κ] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : ι → UnaryMatrix) (B : ι → Matrix m m ℂ)
    (C : κ → UnaryMatrix) (D : κ → Matrix n n ℂ) :
    rightOverlap C D * leftOverlap A B =
      tensorSum (fun a b => C b * A a) B D := by
  simp only [leftOverlap, rightOverlap, tensorSum, Finset.sum_mul,
    Finset.mul_sum, rightEmbed_mul_leftEmbed]

/-! ## Extracting local coefficients from a full operator identity -/

/-- An equality of actual tensor sums has equal unary matrix coefficients.
Only independence of the tails is used; the coefficient matrices need not
be Hermitian, which is crucial because they will be products of Hermitians. -/
theorem tensorSum_signed_coefficients
    {ι κ m n : Type*} [Fintype ι] [Fintype κ]
    (K L : ι → κ → UnaryMatrix) (B : ι → Matrix m m ℂ)
    (D : κ → Matrix n n ℂ)
    (hB : FiniteIndependent (𝕜 := ℂ) B)
    (hD : FiniteIndependent (𝕜 := ℂ) D)
    (ε : ℂ) (h : tensorSum K B D = ε • tensorSum L B D) :
    ∀ a b, K a b = ε • L a b := by
  classical
  intro a b
  apply Matrix.ext
  intro i j
  have hc := independent_tail_coefficients B D hB hD
    (fun a b => K a b i j - ε * L a b i j) (by
      intro r s t u
      have he := congrArg
        (fun M : Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) ℂ =>
          M (i, (r, t)) (j, (s, u))) h
      have hz := sub_eq_zero.mpr he
      simpa only [tensorSum, Matrix.sum_apply, tripleTensor, Matrix.smul_apply,
        smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc] using hz)
  exact sub_eq_zero.mp (hc a b)

/-- The source's coefficient equation from real-independent Hermitian tails.
This is a relation between the actual overlapping matrices, not a hypothesis
that already states the desired local commutation relation. -/
theorem overlap_signed_coefficients
    {ι κ m n : Type*} [Fintype ι] [Fintype κ] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : ι → UnaryMatrix) (B : ι → Matrix m m ℂ)
    (C : κ → UnaryMatrix) (D : κ → Matrix n n ℂ)
    (hBH : ∀ a, TailHermitian (B a)) (hDH : ∀ b, TailHermitian (D b))
    (hBR : FiniteIndependent (𝕜 := ℝ) B)
    (hDR : FiniteIndependent (𝕜 := ℝ) D)
    (ε : ℂ)
    (h : leftOverlap A B * rightOverlap C D =
      ε • (rightOverlap C D * leftOverlap A B)) :
    ∀ a b, A a * C b = ε • (C b * A a) := by
  rw [leftOverlap_mul_rightOverlap, rightOverlap_mul_leftOverlap] at h
  exact tensorSum_signed_coefficients _ _ B D
    (hermitian_complex_independent_of_real B hBH hBR)
    (hermitian_complex_independent_of_real D hDH hDR) ε h

/-! ## A nonzero self-overlap must commute -/

/-- The operator before it is put on the two overlapping placements. -/
def expandedOperator {ι m : Type*} [Fintype ι]
    (A : ι → UnaryMatrix) (B : ι → Matrix m m ℂ) :
    Matrix (Fin 2 × m) (Fin 2 × m) ℂ :=
  fun p q => ∑ a, A a p.1 q.1 * B a p.2 q.2

/-- Place an arbitrary operator on the common qubit and left tail, leaving
only the right tail unchanged. -/
def placeLeft {m n : Type*} [DecidableEq n]
    (T : Matrix (Fin 2 × m) (Fin 2 × m) ℂ) :
    Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) ℂ :=
  fun p q => if p.2.2 = q.2.2 then T (p.1, p.2.1) (q.1, q.2.1) else 0

/-- Place an arbitrary operator on the common qubit and right tail. -/
def placeRight {m n : Type*} [DecidableEq m]
    (T : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) ℂ :=
  fun p q => if p.2.1 = q.2.1 then T (p.1, p.2.2) (q.1, q.2.2) else 0

theorem placeLeft_expandedOperator
    {ι m n : Type*} [Fintype ι] [DecidableEq n]
    (A : ι → UnaryMatrix) (B : ι → Matrix m m ℂ) :
    placeLeft (n := n) (expandedOperator A B) = leftOverlap A B := by
  classical
  apply Matrix.ext
  intro p q
  by_cases h : p.2.2 = q.2.2 <;>
    simp [Matrix.sum_apply, placeLeft, expandedOperator, leftOverlap, leftEmbed, h]

theorem placeRight_expandedOperator
    {ι m n : Type*} [Fintype ι] [DecidableEq m]
    (A : ι → UnaryMatrix) (B : ι → Matrix n n ℂ) :
    placeRight (m := m) (expandedOperator A B) = rightOverlap A B := by
  classical
  apply Matrix.ext
  intro p q
  by_cases h : p.2.1 = q.2.1 <;>
    simp [Matrix.sum_apply, placeRight, expandedOperator, rightOverlap, rightEmbed, h]

theorem exists_nonzero_coefficient_of_expandedOperator_ne_zero
    {ι m : Type*} [Fintype ι]
    (A : ι → UnaryMatrix) (B : ι → Matrix m m ℂ)
    (hT : expandedOperator A B ≠ 0) : ∃ a, A a ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  apply hT
  apply Matrix.ext
  intro p q
  simp [expandedOperator, h]

/-- The negative sign is excluded by a nonzero Hermitian square, after (not
before) separating independent tensor tails. Nonzeroness is required only
of the expanded operator; a nonzero unary coefficient is derived from it. -/
theorem self_overlap_sign_eq_one
    {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (A : ι → UnaryMatrix) (B : ι → Matrix m m ℂ)
    (hAH : ∀ a, Hermitian (A a)) (hBH : ∀ a, TailHermitian (B a))
    (hBR : FiniteIndependent (𝕜 := ℝ) B)
    (hT : expandedOperator A B ≠ 0)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (h : leftOverlap (n := m) A B * rightOverlap (m := m) A B =
      ε • (rightOverlap (m := m) A B * leftOverlap (n := m) A B)) :
    ε = 1 := by
  rcases hε with hpos | hneg
  · exact hpos
  · exfalso
    obtain ⟨a, ha⟩ := exists_nonzero_coefficient_of_expandedOperator_ne_zero A B hT
    have hs := overlap_signed_coefficients A B A B hBH hBH hBR hBR ε h a a
    rw [hneg, neg_one_smul] at hs
    apply nonzero_hermitian_not_anticommute_self (hAH a) ha
    unfold anticommutator
    calc
      A a * A a + A a * A a = -(A a * A a) + A a * A a :=
        congrArg (fun M : UnaryMatrix => M + A a * A a) hs
      _ = 0 := neg_add_cancel _

/-- Every two unary Schmidt coefficients at this selected port commute. -/
theorem self_overlap_local_commute
    {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (A : ι → UnaryMatrix) (B : ι → Matrix m m ℂ)
    (hAH : ∀ a, Hermitian (A a)) (hBH : ∀ a, TailHermitian (B a))
    (hBR : FiniteIndependent (𝕜 := ℝ) B)
    (hT : expandedOperator A B ≠ 0)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (h : leftOverlap (n := m) A B * rightOverlap (m := m) A B =
      ε • (rightOverlap (m := m) A B * leftOverlap (n := m) A B)) :
    ∀ a b, A a * A b = A b * A a := by
  have hs := self_overlap_sign_eq_one A B hAH hBH hBR hT ε hε h
  have hc := overlap_signed_coefficients A B A B hBH hBH hBR hBR ε h
  simpa only [hs, one_smul] using hc

/-- The source's first-paragraph conclusion for this given expansion: all
unary coefficients lie in the real plane spanned by I and one unary axis.
This axis is local to this port. It is not asserted to work at other ports. -/
theorem self_overlap_axis_plane
    {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (A : ι → UnaryMatrix) (B : ι → Matrix m m ℂ)
    (hAH : ∀ a, Hermitian (A a)) (hBH : ∀ a, TailHermitian (B a))
    (hBR : FiniteIndependent (𝕜 := ℝ) B)
    (hT : expandedOperator A B ≠ 0)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (h : leftOverlap (n := m) A B * rightOverlap (m := m) A B =
      ε • (rightOverlap (m := m) A B * leftOverlap (n := m) A B)) :
    ∃ P : UnaryMatrix, IsUnaryAxis P ∧
      ∀ a, ∃ r s : ℝ, A a = (r : ℂ) • (1 : UnaryMatrix) + (s : ℂ) • P := by
  have hc := self_overlap_local_commute A B hAH hBH hBR hT ε hε h
  obtain ⟨P, hP, hplane⟩ := commuting_hermitian_family_in_axis_plane
    (Set.range A)
    (by rintro M ⟨a, rfl⟩; exact hAH a)
    (by rintro M ⟨a, rfl⟩ N ⟨b, rfl⟩; exact hc a b)
  exact ⟨P, hP, fun a => hplane (A a) ⟨a, rfl⟩⟩

/-- Coefficient containment implies containment of the entire real local
Schmidt space. This is ordinary submodule-span closure, not an assumption
that the coefficients already span a special operator space. -/
theorem local_span_le_axis_plane
    {ι : Type*} (A : ι → UnaryMatrix) (P : UnaryMatrix)
    (hplane : ∀ a, ∃ r s : ℝ,
      A a = (r : ℂ) • (1 : UnaryMatrix) + (s : ℂ) • P) :
    Submodule.span ℝ (Set.range A) ≤
      Submodule.span ℝ ({(1 : UnaryMatrix), P} : Set UnaryMatrix) := by
  apply Submodule.span_le.mpr
  rintro M ⟨a, rfl⟩
  obtain ⟨r, s, ha⟩ := hplane a
  let W := Submodule.span ℝ ({(1 : UnaryMatrix), P} : Set UnaryMatrix)
  have hI : (1 : UnaryMatrix) ∈ W := Submodule.subset_span (by simp)
  have hP : P ∈ W := Submodule.subset_span (by simp)
  rw [ha, ← real_smul_matrix r (1 : UnaryMatrix), ← real_smul_matrix s P]
  exact W.add_mem (W.smul_mem r hI) (W.smul_mem s hP)

/-- First-paragraph result with the hypotheses written directly as in the
source: an actual nonzero operator T, a given Hermitian expansion, ordinary
real-linear independence of its tails, and commuting or anticommuting
one-site-overlapping placements of T. No local coefficient relation or
complex independence is included as an input. -/
theorem one_site_self_overlap_axis_plane
    {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (T : Matrix (Fin 2 × m) (Fin 2 × m) ℂ)
    (A : ι → UnaryMatrix) (B : ι → Matrix m m ℂ)
    (hexp : T = expandedOperator A B) (hne : T ≠ 0)
    (hAH : ∀ a, Hermitian (A a)) (hBH : ∀ a, TailHermitian (B a))
    (hBR : LinearIndependent ℝ B)
    (hoverlap :
      placeLeft (n := m) T * placeRight (m := m) T =
        placeRight (m := m) T * placeLeft (n := m) T ∨
      placeLeft (n := m) T * placeRight (m := m) T =
        -(placeRight (m := m) T * placeLeft (n := m) T)) :
    ∃ P : UnaryMatrix, IsUnaryAxis P ∧
      ∀ a, ∃ r s : ℝ, A a = (r : ℂ) • (1 : UnaryMatrix) + (s : ℂ) • P := by
  have hBR' := (finiteIndependent_iff_linearIndependent B).mpr hBR
  rw [hexp] at hne
  rw [hexp, placeLeft_expandedOperator, placeRight_expandedOperator] at hoverlap
  rcases hoverlap with hcomm | hanti
  · apply self_overlap_axis_plane A B hAH hBH hBR' hne 1 (Or.inl rfl)
    simpa only [one_smul] using hcomm
  · apply self_overlap_axis_plane A B hAH hBH hBR' hne (-1) (Or.inr rfl)
    simpa only [neg_one_smul] using hanti

end

end AdditiveDichotomyRebuild.OneSiteCoefficientExtraction
