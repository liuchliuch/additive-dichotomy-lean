import AdditiveDichotomyRebuild.DesignCommutantGenerators
import AdditiveDichotomyRebuild.MultiplicityBellForms
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Isometric compression to a multiplicity space

An isometric intertwiner `J` gives compression `J† A J` and extension
`J A J†`. On the tensor square, compression maps the ambient commutant
onto the commutant of the irreducible summand.

Suppose the ambient commutant lies in the span of the specified generators,
the single-copy operators compress to scalars, and the Bell vectors
transform by one character. The compressed commutant is spanned by the
identity and flip, possibly together with the contraction associated
with a nondegenerate symmetric or alternating form.
-/
namespace AdditiveDichotomyRebuild.MultiplicitySliceCompression

noncomputable section
open scoped BigOperators Matrix Kronecker
open DesignCommutantGenerators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {n m v : Type*} [Fintype n] [Fintype m] [Fintype v]
  [DecidableEq n] [DecidableEq m] [DecidableEq v]

/-- Compression by an actual rectangular matrix, linear in the operator. -/
def compress (J : Matrix n m ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun A := J.conjTranspose * A * J
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

/-- Extension by zero for an isometric inclusion. -/
def extend (J : Matrix n m ℂ) (A : Matrix m m ℂ) : Matrix n n ℂ :=
  J * A * J.conjTranspose

@[simp] theorem compress_apply (J : Matrix n m ℂ) (A : Matrix n n ℂ) :
    compress J A = J.conjTranspose * A * J := rfl

@[simp] theorem compress_extend (J : Matrix n m ℂ)
    (hJ : J.conjTranspose * J = 1) (A : Matrix m m ℂ) :
    compress J (extend J A) = A := by
  simp only [compress_apply, extend, ← Matrix.mul_assoc]
  rw [hJ, Matrix.one_mul]
  rw [Matrix.mul_assoc, hJ, Matrix.mul_one]

/-- The actual Hilbert subspace represented by the columns of J. -/
def euclideanRange (J : Matrix n m ℂ) : Submodule ℂ (EuclideanSpace ℂ n) :=
  (Matrix.toEuclideanLin J).range

/-- The matrix equation J†J=I really gives a Hilbert-space isometric embedding. -/
def euclideanIsometry (J : Matrix n m ℂ) (hJ : J.conjTranspose * J = 1) :
    EuclideanSpace ℂ m →ₗᵢ[ℂ] EuclideanSpace ℂ n :=
  (Matrix.toEuclideanLin J).isometryOfInner (by
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply]
    rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]
    exact dotProduct_comm _ _)

/-- The matrix extension really vanishes on the orthogonal complement. -/
theorem extend_vanishes_orthogonal (J : Matrix n m ℂ) (T : Matrix m m ℂ)
    (x : EuclideanSpace ℂ n) (hx : x ∈ (euclideanRange J)ᗮ) :
    Matrix.toEuclideanLin (extend J T) x = 0 := by
  have hh : (Matrix.toEuclideanLin J).adjoint x = 0 := by
    rw [euclideanRange, LinearMap.orthogonal_range] at hx
    exact hx
  have hh' : Matrix.toEuclideanLin J.conjTranspose x = 0 := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact hh
  simp only [extend, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hh']
  simp

/-- The literal doubled inclusion in the ordered-pair convention. -/
def pairInclusion (J : Matrix n m ℂ) : Matrix (n × n) (m × m) ℂ := J ⊗ₖ J

@[simp] theorem pairInclusion_adjoint (J : Matrix n m ℂ) :
    (pairInclusion J).conjTranspose = pairInclusion J.conjTranspose :=
  Matrix.conjTranspose_kronecker J J

@[simp] theorem pairInclusion_mul {k : Type*} [Fintype k]
    (J : Matrix n m ℂ) (K : Matrix m k ℂ) :
    pairInclusion (J * K) = pairInclusion J * pairInclusion K :=
  Matrix.mul_kronecker_mul J K J K

@[simp] theorem pairInclusion_one : pairInclusion (1 : Matrix m m ℂ) = 1 :=
  Matrix.one_kronecker_one

theorem pairInclusion_isometry (J : Matrix n m ℂ)
    (hJ : J.conjTranspose * J = 1) :
    (pairInclusion J).conjTranspose * pairInclusion J = 1 := by
  rw [pairInclusion_adjoint, ← pairInclusion_mul, hJ, pairInclusion_one]

/-- No coordinate change is hidden in the tensor-square convention. -/
theorem pairInclusion_square (A : Matrix n n ℂ) :
    pairInclusion A = tensorSquareMatrix A := rfl

/-- Tensor compression separates into the two actual one-replica compressions. -/
theorem compress_kronecker (J : Matrix n m ℂ) (A B : Matrix n n ℂ) :
    compress (pairInclusion J) (A ⊗ₖ B) = compress J A ⊗ₖ compress J B := by
  simp only [compress_apply, pairInclusion, Matrix.conjTranspose_kronecker]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- The actual flip intertwines every doubled inclusion. -/
theorem flip_intertwines (J : Matrix n m ℂ) :
    (flipMatrix : PairMatrix n) * pairInclusion J =
      pairInclusion J * (flipMatrix : PairMatrix m) := by
  ext p q
  simp [Matrix.mul_apply, flipMatrix, pairInclusion, Matrix.kroneckerMap_apply,
    mul_ite, show (∀ a b : m × m, a.swap = b ↔ a = b.swap) from
      fun a b => ⟨fun h => by simpa using congrArg Prod.swap h,
        fun h => by simpa using congrArg Prod.swap h⟩, mul_comm]

/-- Compressing a right physical swap gives a right multiplicity swap. -/
theorem compress_mul_flip (J : Matrix n m ℂ) (A : PairMatrix n) :
    compress (pairInclusion J) (A * flipMatrix) =
      compress (pairInclusion J) A * flipMatrix := by
  simp only [compress_apply, Matrix.mul_assoc]
  rw [flip_intertwines]

/-- Mixed Bell outer products are needed: the source ranges over ordered pairs. -/
def outer (b c : n → ℂ) : Matrix n n ℂ := fun i j => b i * star (c j)

@[simp] theorem outer_self (b : PairVector m) : outer b b = contraction b := rfl

private def column (b : n → ℂ) : Matrix n Unit ℂ := fun i _ => b i

private theorem outer_eq (b c : n → ℂ) :
    outer b c = column b * (column c).conjTranspose := by
  ext i j
  simp [outer, column, Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem mul_column (J : Matrix m n ℂ) (b : n → ℂ) :
    J * column b = column (J.mulVec b) := rfl

/-- Actual Bell vectors are compressed, not replaced by formal generators. -/
theorem compress_outer (J : Matrix n m ℂ) (b c : n → ℂ) :
    compress J (outer b c) = outer (J.conjTranspose.mulVec b) (J.conjTranspose.mulVec c) := by
  rw [outer_eq, outer_eq]
  simp only [compress_apply, ← mul_column, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The concrete unit-vector inclusion x ↦ e ⊗ x. -/
def sliceInclusion (e : v → ℂ) : Matrix (v × m) m ℂ :=
  fun p j => e p.1 * (1 : Matrix m m ℂ) p.2 j

/-- The compression coefficient is the actual matrix element ⟨e,Ae⟩. -/
def sliceCoefficient (e : v → ℂ) (A : Matrix v v ℂ) : ℂ :=
  ∑ i, ∑ j, star (e i) * A i j * e j

theorem sliceInclusion_isometry (e : v → ℂ)
    (he : ∑ i, star (e i) * e i = 1) :
    (sliceInclusion (m := m) e).conjTranspose * sliceInclusion (m := m) e = (1 : Matrix m m ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sliceInclusion,
    Fintype.sum_prod_type, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simpa [ite_mul, mul_ite] using he
  · simp [mul_ite, hij, Ne.symm hij]

/-- Compressing A ⊗ I to ℂe ⊗ M is scalar identity. -/
theorem compress_slice_block (e : v → ℂ) (A : Matrix v v ℂ) :
    compress (sliceInclusion (m := m) e) (A ⊗ₖ (1 : Matrix m m ℂ)) =
      sliceCoefficient e A • (1 : Matrix m m ℂ) := by
  ext i j
  simp only [compress_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    sliceInclusion, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, sliceCoefficient]
  by_cases hij : i = j
  · subst j
    simpa [ite_mul, mul_ite, Finset.sum_mul] using
      (Finset.sum_comm : (∑ x : v, ∑ y : v, star (e y) * A y x * e x) = _)
  · simp [mul_ite, hij, Ne.symm hij]

/-- First source family compresses to a scalar identity on M ⊗ M. -/
theorem compress_slice_two_blocks (e : v → ℂ) (A B : Matrix v v ℂ) :
    compress (pairInclusion (sliceInclusion (m := m) e))
      ((A ⊗ₖ (1 : Matrix m m ℂ)) ⊗ₖ (B ⊗ₖ (1 : Matrix m m ℂ))) =
      (sliceCoefficient e A * sliceCoefficient e B) • (1 : PairMatrix m) := by
  rw [compress_kronecker, compress_slice_block, compress_slice_block]
  simp [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, mul_comm]

/-- Second source family compresses to a scalar physical flip. -/
theorem compress_slice_two_blocks_flip (e : v → ℂ) (A B : Matrix v v ℂ) :
    compress (pairInclusion (sliceInclusion (m := m) e))
      (((A ⊗ₖ (1 : Matrix m m ℂ)) ⊗ₖ (B ⊗ₖ (1 : Matrix m m ℂ))) * flipMatrix) =
      (sliceCoefficient e A * sliceCoefficient e B) • (flipMatrix : PairMatrix m) := by
  rw [compress_mul_flip, compress_slice_two_blocks]
  simp

section Invariance
variable {G : Type*} [Group G]

/-- The column range is an actual invariant Hilbert subspace. -/
theorem euclideanRange_invariant (ρ : G →* Matrix.unitaryGroup n ℂ)
    (σ : G →* Matrix.unitaryGroup m ℂ) (J : Matrix n m ℂ)
    (hJ : ∀ g, (ρ g).val * J = J * (σ g).val) (g : G)
    {x : EuclideanSpace ℂ n} (hx : x ∈ euclideanRange J) :
    Matrix.toEuclideanLin (ρ g).val x ∈ euclideanRange J := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨Matrix.toEuclideanLin (σ g).val y, ?_⟩
  have h := congrArg (fun A : Matrix n m ℂ => Matrix.toEuclideanLin A y) (hJ g)
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using h.symm

/-- Inverse group elements turn invariance into adjoint invariance. -/
theorem adjoint_intertwines (ρ : G →* Matrix.unitaryGroup n ℂ)
    (σ : G →* Matrix.unitaryGroup m ℂ) (J : Matrix n m ℂ)
    (hJ : ∀ g, (ρ g).val * J = J * (σ g).val) (g : G) :
    J.conjTranspose * (ρ g).val = (σ g).val * J.conjTranspose := by
  have h := congrArg Matrix.conjTranspose (hJ g⁻¹)
  simpa [map_inv, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose] using h

/-- The square inclusion intertwines the actual square actions. -/
theorem pair_intertwines (ρ : G →* Matrix.unitaryGroup n ℂ)
    (σ : G →* Matrix.unitaryGroup m ℂ) (J : Matrix n m ℂ)
    (hJ : ∀ g, (ρ g).val * J = J * (σ g).val) (g : G) :
    tensorSquareMatrix (ρ g).val * pairInclusion J =
      pairInclusion J * tensorSquareMatrix (σ g).val := by
  change pairInclusion (ρ g).val * pairInclusion J =
    pairInclusion J * pairInclusion (σ g).val
  rw [← pairInclusion_mul, hJ g, pairInclusion_mul]

theorem pair_adjoint_intertwines (ρ : G →* Matrix.unitaryGroup n ℂ)
    (σ : G →* Matrix.unitaryGroup m ℂ) (J : Matrix n m ℂ)
    (hJ : ∀ g, (ρ g).val * J = J * (σ g).val) (g : G) :
    (pairInclusion J).conjTranspose * tensorSquareMatrix (ρ g).val =
      tensorSquareMatrix (σ g).val * (pairInclusion J).conjTranspose := by
  rw [pairInclusion_adjoint]
  change pairInclusion J.conjTranspose * pairInclusion (ρ g).val =
    pairInclusion (σ g).val * pairInclusion J.conjTranspose
  rw [← pairInclusion_mul, adjoint_intertwines ρ σ J hJ g, pairInclusion_mul]

/-- Extension by zero preserves commutation; both support factors are explicit. -/
theorem extend_mem_pairCommutant (ρ : G →* Matrix.unitaryGroup n ℂ)
    (σ : G →* Matrix.unitaryGroup m ℂ) (J : Matrix n m ℂ)
    (hJ : ∀ g, (ρ g).val * J = J * (σ g).val)
    {T : PairMatrix m} (hT : T ∈ pairCommutant (fun g => (σ g).val)) :
    extend (pairInclusion J) T ∈ pairCommutant (fun g => (ρ g).val) := by
  intro g
  let K := pairInclusion J
  let R := tensorSquareMatrix (ρ g).val
  let S := tensorSquareMatrix (σ g).val
  have ha : K.conjTranspose * R = S * K.conjTranspose :=
    pair_adjoint_intertwines ρ σ J hJ g
  have hi : R * K = K * S := pair_intertwines ρ σ J hJ g
  have ht : T * S = S * T := hT g
  change (K * T * K.conjTranspose) * R = R * (K * T * K.conjTranspose)
  calc
    (K * T * K.conjTranspose) * R = K * T * (K.conjTranspose * R) := Matrix.mul_assoc _ _ _
    _ = K * T * (S * K.conjTranspose) := by rw [ha]
    _ = K * (T * S) * K.conjTranspose := by simp only [Matrix.mul_assoc]
    _ = K * (S * T) * K.conjTranspose := by rw [ht]
    _ = (K * S) * T * K.conjTranspose := by rw [Matrix.mul_assoc K S T]
    _ = (R * K) * T * K.conjTranspose := by rw [hi]
    _ = R * (K * T * K.conjTranspose) := by simp only [Matrix.mul_assoc]

/-- Every actual multiplicity intertwiner is a compression of an ambient one. -/
theorem compress_pairCommutant_surjective (ρ : G →* Matrix.unitaryGroup n ℂ)
    (σ : G →* Matrix.unitaryGroup m ℂ) (J : Matrix n m ℂ)
    (hiso : J.conjTranspose * J = 1)
    (hJ : ∀ g, (ρ g).val * J = J * (σ g).val)
    {T : PairMatrix m} (hT : T ∈ pairCommutant (fun g => (σ g).val)) :
    ∃ A ∈ pairCommutant (fun g => (ρ g).val), compress (pairInclusion J) A = T :=
  ⟨extend (pairInclusion J) T, extend_mem_pairCommutant ρ σ J hJ hT,
    compress_extend _ (pairInclusion_isometry J hiso) T⟩

/-- Compressed Bell matrix, with exactly the source tensor convention. -/
def compressedBell (J : Matrix n m ℂ) (b : PairVector n) : Matrix m m ℂ :=
  fun i j => ((pairInclusion J).conjTranspose.mulVec b) (i, j)

@[simp] theorem vec_compressedBell (J : Matrix n m ℂ) (b : PairVector n) :
    vec (compressedBell J b) = (pairInclusion J).conjTranspose.mulVec b := rfl

/-- Orthogonal compression preserves the common character, including a
nontrivial one. This uses the actual ambient eigenvector equation. -/
theorem compressedBell_mem (ρ : G →* Matrix.unitaryGroup n ℂ)
    (σ : G →* Matrix.unitaryGroup m ℂ) (ξ : G →* ℂˣ) (J : Matrix n m ℂ)
    (hJ : ∀ g, (ρ g).val * J = J * (σ g).val) (b : PairVector n)
    (hb : ∀ g, (tensorSquareMatrix (ρ g).val).mulVec b = (ξ g : ℂ) • b) :
    compressedBell J b ∈ MultiplicityBellForms.tensorSpace σ ξ := by
  intro g
  apply (show Function.Injective (vec (ι := m)) from fun X Y h =>
    Matrix.ext fun i j => congrFun h (i, j))
  rw [← tensorSquareMatrix_mulVec_vec]
  change (tensorSquareMatrix (σ g).val).mulVec
    ((pairInclusion J).conjTranspose.mulVec b) =
      (ξ g : ℂ) • ((pairInclusion J).conjTranspose.mulVec b)
  rw [Matrix.mulVec_mulVec, ← pair_adjoint_intertwines ρ σ J hJ g,
    ← Matrix.mulVec_mulVec, hb g, Matrix.mulVec_smul]

end Invariance

@[simp] theorem outer_smul (a b : ℂ) (x y : n → ℂ) :
    outer (a • x) (b • y) = (a * star b) • outer x y := by
  ext i j
  change (a * x i) * star (b * y j) = (a * star b) * (x i * star (y j))
  rw [star_mul]
  ring

/-- A character-eigenvector produces a commuting rank-one operator.
The scalar is not assumed equal to one. -/
theorem contraction_commutes_character {G : Type*} [Group G]
    (σ : G →* Matrix.unitaryGroup m ℂ) (ξ : G →* ℂˣ)
    {T : Matrix m m ℂ} (hT : T ∈ MultiplicityBellForms.tensorSpace σ ξ) :
    contraction (vec T) ∈ pairCommutant (fun g => (σ g).val) := by
  by_cases hn : T = 0
  · subst T
    have hz : contraction (vec (0 : Matrix m m ℂ)) = 0 := by
      ext p q
      simp [contraction, vec]
    intro g
    rw [hz]
    simp
  intro g
  let A := tensorSquareMatrix (σ g).val
  have hu : A.conjTranspose * A = 1 :=
    tensorSquareMatrix_left_unitary (σ g).val (σ g).property.1
  have he : A.mulVec (vec T) = (ξ g : ℂ) • vec T := by
    rw [tensorSquareMatrix_mulVec_vec, hT g]
    rfl
  have hc : A * contraction (vec T) * A.conjTranspose = contraction (vec T) := by
    have hh := compress_outer A.conjTranspose (vec T) (vec T)
    simp only [compress_apply, Matrix.conjTranspose_conjTranspose] at hh
    rw [he, outer_smul, outer_self,
      MultiplicityBellForms.tensor_character_mul_star σ ξ hT hn g, one_smul] at hh
    exact hh
  have hh := congrArg (fun X : PairMatrix m => X * A) hc
  simpa only [Matrix.mul_assoc, hu, Matrix.mul_one] using hh.symm

/-- Literal source generator families, including mixed Bell outer products. -/
def sourceGenerator {α β : Type*} (A : α → Matrix n n ℂ) (b : β → PairVector n) :
    ((α × α) ⊕ (α × α)) ⊕ (β × β) → PairMatrix n
  | .inl (.inl p) => A p.1 ⊗ₖ A p.2
  | .inl (.inr p) => (A p.1 ⊗ₖ A p.2) * flipMatrix
  | .inr p => outer (b p.1) (b p.2)

/-- Actual ambient spanning passes to the actual slice commutant, because
extension by zero was proved rather than added as a surjectivity assumption. -/
theorem pairCommutant_le_of_source {G α β : Type*} [Group G]
    (ρ : G →* Matrix.unitaryGroup n ℂ) (σ : G →* Matrix.unitaryGroup m ℂ)
    (J : Matrix n m ℂ) (hiso : J.conjTranspose * J = 1)
    (hJ : ∀ g, (ρ g).val * J = J * (σ g).val)
    (A : α → Matrix n n ℂ) (b : β → PairVector n)
    (hspan : pairCommutant (fun g => (ρ g).val) ≤
      Submodule.span ℂ (Set.range (sourceGenerator A b)))
    (P : Submodule ℂ (PairMatrix m))
    (hgen : ∀ k, compress (pairInclusion J) (sourceGenerator A b k) ∈ P) :
    pairCommutant (fun g => (σ g).val) ≤ P := by
  intro T hT
  obtain ⟨X, hX, rfl⟩ := compress_pairCommutant_surjective ρ σ J hiso hJ hT
  have hx := hspan hX
  clear hX hT
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hgen k
  | zero => simpa only [map_zero] using P.zero_mem
  | add x y hx hy ihx ihy => simpa only [map_add] using P.add_mem ihx ihy
  | smul c x hx ih => simpa only [map_smul] using P.smul_mem c ih

/-- The first two families need only their derived one-replica scalar
compression; the final family is literally the compressed Bell outer product. -/
theorem source_compression_mem {α β : Type*}
    (J : Matrix n m ℂ) (A : α → Matrix n n ℂ) (b : β → PairVector n)
    (hscalar : ∀ a, ∃ c : ℂ, compress J (A a) = c • (1 : Matrix m m ℂ))
    (P : Submodule ℂ (PairMatrix m))
    (hI : (1 : PairMatrix m) ∈ P) (hS : (flipMatrix : PairMatrix m) ∈ P)
    (hB : ∀ i j, outer (vec (compressedBell J (b i)))
      (vec (compressedBell J (b j))) ∈ P) :
    ∀ k, compress (pairInclusion J) (sourceGenerator A b k) ∈ P := by
  rintro ((⟨a, c⟩ | ⟨a, c⟩) | ⟨i, j⟩)
  · obtain ⟨x, hx⟩ := hscalar a
    obtain ⟨y, hy⟩ := hscalar c
    change compress (pairInclusion J) (A a ⊗ₖ A c) ∈ P
    rw [compress_kronecker, hx, hy]
    simpa [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
      smul_smul, mul_comm] using P.smul_mem (x * y) hI
  · obtain ⟨x, hx⟩ := hscalar a
    obtain ⟨y, hy⟩ := hscalar c
    change compress (pairInclusion J) ((A a ⊗ₖ A c) * flipMatrix) ∈ P
    rw [compress_mul_flip, compress_kronecker, hx, hy]
    simpa [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
      smul_smul, mul_comm] using P.smul_mem (x * y) hS
  · simpa only [sourceGenerator, compress_outer, vec_compressedBell] using hB i j

private theorem identity_mem_unitarySpan : (1 : PairMatrix m) ∈ unitarySpan :=
  Submodule.subset_span ⟨0, rfl⟩

private theorem flip_mem_unitarySpan : (flipMatrix : PairMatrix m) ∈ unitarySpan :=
  Submodule.subset_span ⟨1, rfl⟩

private theorem identity_mem_formSpan (T : Matrix m m ℂ) :
    (1 : PairMatrix m) ∈ formSpan (vec T) := Submodule.subset_span ⟨0, rfl⟩

private theorem flip_mem_formSpan (T : Matrix m m ℂ) :
    (flipMatrix : PairMatrix m) ∈ formSpan (vec T) := Submodule.subset_span ⟨1, rfl⟩

private theorem contraction_mem_formSpan (T : Matrix m m ℂ) :
    contraction (vec T) ∈ formSpan (vec T) := Submodule.subset_span ⟨2, rfl⟩

/-- The source's algebraic compression step. The ambient spanning premise
is the literal second-bulk conclusion, not a small-commutant hypothesis.
The slice is an actual isometric intertwiner; all Bell vectors are actual
ambient eigenvectors with ONE character. Irreducibility is the usual
representation-theoretic typeclass. No form invertibility is assumed. -/
theorem pairCommutant_eq_unitary_or_form {G α β : Type*} [Group G]
    (ρ : G →* Matrix.unitaryGroup n ℂ) (σ : G →* Matrix.unitaryGroup m ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation σ)]
    (ξ : G →* ℂˣ) (J : Matrix n m ℂ) (hiso : J.conjTranspose * J = 1)
    (hJ : ∀ g, (ρ g).val * J = J * (σ g).val)
    (A : α → Matrix n n ℂ) (b : β → PairVector n)
    (hscalar : ∀ a, ∃ c : ℂ, compress J (A a) = c • (1 : Matrix m m ℂ))
    (hspan : pairCommutant (fun g => (ρ g).val) ≤
      Submodule.span ℂ (Set.range (sourceGenerator A b)))
    (hbell : ∀ i g, (tensorSquareMatrix (ρ g).val).mulVec (b i) = (ξ g : ℂ) • b i) :
    pairCommutant (fun g => (σ g).val) = unitarySpan ∨
      ∃ i, compressedBell J (b i) ≠ 0 ∧
        compressedBell J (b i) ∈ MultiplicityBellForms.tensorSpace σ ξ ∧
        IsUnit (compressedBell J (b i)) ∧
        ((compressedBell J (b i)).transpose = compressedBell J (b i) ∨
          (compressedBell J (b i)).transpose = -compressedBell J (b i)) ∧
        (Matrix.toLin' (contraction (vec (compressedBell J (b i))))).range =
          Submodule.span ℂ {vec (compressedBell J (b i))} ∧
        pairCommutant (fun g => (σ g).val) = formSpan (vec (compressedBell J (b i))) := by
  by_cases hz : ∀ i, compressedBell J (b i) = 0
  · left
    apply le_antisymm
    · apply pairCommutant_le_of_source ρ σ J hiso hJ A b hspan
      apply source_compression_mem J A b hscalar _ identity_mem_unitarySpan flip_mem_unitarySpan
      intro i j
      rw [hz i, hz j]
      have hzv : vec (0 : Matrix m m ℂ) = 0 := rfl
      rw [hzv]
      have hzo : outer (0 : PairVector m) 0 = 0 := by ext p q; simp [outer]
      rw [hzo]
      exact Submodule.zero_mem _
    · exact unitarySpan_le_pairCommutant _
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    let T := compressedBell J (b i)
    have hT : T ∈ MultiplicityBellForms.tensorSpace σ ξ :=
      compressedBell_mem ρ σ ξ J hJ (b i) (hbell i)
    right
    refine ⟨i, hi, hT, MultiplicityBellForms.tensor_isUnit σ ξ hT hi,
      MultiplicityBellForms.tensor_transpose_eq_or_neg σ ξ hT hi,
      contraction_range _ ((vec_eq_zero_iff (compressedBell J (b i))).not.mpr hi), le_antisymm ?_ ?_⟩
    · apply pairCommutant_le_of_source ρ σ J hiso hJ A b hspan
      apply source_compression_mem J A b hscalar _ (identity_mem_formSpan T) (flip_mem_formSpan T)
      intro j k
      obtain ⟨x, hx⟩ := MultiplicityBellForms.tensor_eq_smul σ ξ hT hi
        (compressedBell_mem ρ σ ξ J hJ (b j) (hbell j))
      obtain ⟨y, hy⟩ := MultiplicityBellForms.tensor_eq_smul σ ξ hT hi
        (compressedBell_mem ρ σ ξ J hJ (b k) (hbell k))
      rw [hx, hy]
      change outer (x • vec T) (y • vec T) ∈ _
      rw [outer_smul, outer_self]
      exact Submodule.smul_mem _ _ (contraction_mem_formSpan T)
    · apply Submodule.span_le.mpr
      rintro X ⟨k, rfl⟩
      fin_cases k
      · exact fun g => identity_commutes (σ g).val
      · exact fun g => flip_commutes (σ g).val
      · exact contraction_commutes_character σ ξ hT

end
end AdditiveDichotomyRebuild.MultiplicitySliceCompression
