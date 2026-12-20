import AdditiveDichotomyRebuild.BulkMatrixDensity

/-!
# Literal whole-leg regrouping and arbitrary tensor-power overlap

Finite coordinate constructions for `analytic:flattening-overlap`. No tensor
regrouping, normalization, or Schatten product identity is a hypothesis.
The one-site index split is an actual equivalence; physical qubit-leg splits
are supplied below for every replica number.
-/

namespace AdditiveDichotomyRebuild.BulkTensorGeometry

open scoped BigOperators InnerProduct Matrix
open BulkMatrixDensity BulkFlatteningOverlap

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {α r c ι : Type*} [Fintype α] [Fintype r] [Fintype c] [Fintype ι]
  [DecidableEq α] [DecidableEq r] [DecidableEq c] [DecidableEq ι]

/-- The literal regrouping from site-major coordinates to a whole row leg
and all remaining legs. -/
def wholeLegEquiv (n : ℕ) (e : α ≃ r × c) :
    (Fin n → α) ≃ (Fin n → r) × (Fin n → c) where
  toFun w := (fun i => (e (w i)).1, fun i => (e (w i)).2)
  invFun w := fun i => e.symm (w.1 i, w.2 i)
  left_inv w := by funext i; exact e.symm_apply_apply (w i)
  right_inv w := by ext i <;> simp

/-- The actual rectangular coefficient matrix of a vector after regrouping. -/
def legMatrix (e : α ≃ r × c) (x : EuclideanSpace ℂ α) : Matrix r c ℂ :=
  fun i j => x (e.symm (i, j))

def wholeLegMatrix (n : ℕ) (e : α ≃ r × c)
    (x : EuclideanSpace ℂ (Fin n → α)) : Matrix (Fin n → r) (Fin n → c) ℂ :=
  legMatrix (wholeLegEquiv n e) x

/-- The Hilbert--Schmidt normalization is derived from coefficient relabeling. -/
theorem legMatrix_norm_sq (e : α ≃ r × c) (x : EuclideanSpace ℂ α) :
    ∑ j, ∑ i, ‖legMatrix e x i j‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  simpa only [legMatrix, Fintype.sum_prod_type] using
    (Equiv.sum_comp e.symm (fun a => ‖x a‖ ^ 2))

/-- The tensor inner product is the literal Hilbert--Schmidt matrix pairing. -/
theorem legMatrix_inner (e : α ≃ r × c) (x y : EuclideanSpace ℂ α) :
    ((legMatrix e x)ᴴ * legMatrix e y).trace = inner ℂ x y := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simpa only [legMatrix, PiLp.inner_apply, RCLike.inner_apply, mul_comm,
    Fintype.sum_prod_type, starRingEnd_apply] using
    (Equiv.sum_comp e.symm (fun a => star (x a) * y a))

/-- A literal product tensor, including the empty tensor power. -/
def productVector (n : ℕ) (v : Fin n → EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (Fin n → α) :=
  WithLp.toLp 2 (fun w => ∏ i, v i (w i))

@[simp] theorem productVector_apply (n : ℕ) (v : Fin n → EuclideanSpace ℂ α)
    (w : Fin n → α) : productVector n v w = ∏ i, v i (w i) := rfl

theorem productVector_inner (n : ℕ) (v w : Fin n → EuclideanSpace ℂ α) :
    inner ℂ (productVector n v) (productVector n w) =
      ∏ i, inner ℂ (v i) (w i) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, productVector_apply,
    map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => w i a * star (v i a))).symm

theorem productVector_norm_sq (n : ℕ) (v : Fin n → EuclideanSpace ℂ α) :
    ‖productVector n v‖ ^ 2 = ∏ i, ‖v i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, productVector_apply, norm_prod,
    ← Finset.prod_pow]
  exact (Fintype.prod_sum (fun i a => ‖v i a‖ ^ 2)).symm

theorem productVector_norm (n : ℕ) (v : Fin n → EuclideanSpace ℂ α) :
    ‖productVector n v‖ = ∏ i, ‖v i‖ := by
  have h := productVector_norm_sq n v
  rw [Finset.prod_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp h

/-- The matrix tensor power is a product of its actual entries. -/
def matrixPower (n : ℕ) (A : Matrix r c ℂ) :
    Matrix (Fin n → r) (Fin n → c) ℂ :=
  fun y x => ∏ i, A (y i) (x i)

/-- The manuscript's regrouping identity, with every index specified. -/
theorem wholeLegMatrix_product (n : ℕ) (e : α ≃ r × c) (a : EuclideanSpace ℂ α) :
    wholeLegMatrix n e (productVector n (fun _ => a)) = matrixPower n (legMatrix e a) := rfl

/-- Product vectors really are sent to products of local images. -/
theorem flattening_matrixPower_productVector (n : ℕ) (A : Matrix r c ℂ)
    (v : Fin n → EuclideanSpace ℂ c) :
    flattening (matrixPower n A) (productVector n v) =
      productVector n (fun i => flattening A (v i)) := by
  ext y
  change (∑ z : Fin n → c, (∏ i, A (y i) (z i)) * (∏ i, v i (z i))) =
    ∏ i, ∑ z : c, A (y i) z * v i z
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => A (y i) z * v i z)).symm

/-- The product of any finite local orthonormal basis is proved orthonormal
in the concrete function-indexed Euclidean tensor space. -/
theorem productVector_orthonormal (n : ℕ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ c)) :
    Orthonormal ℂ (fun k : Fin n → ι => productVector n (fun i => b (k i))) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [productVector_inner]
  simp only [b.inner_eq_ite]
  by_cases h : k = l
  · subst l; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The actual product basis, constructed by orthonormality and dimension. -/
def productBasis (n : ℕ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ c)) :
    OrthonormalBasis (Fin n → ι) ℂ (EuclideanSpace ℂ (Fin n → c)) :=
  OrthonormalBasis.mk (productVector_orthonormal n b)
    ((productVector_orthonormal n b).linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fun]
      congr 1
      exact (Module.finrank_eq_card_basis b.toBasis).symm.trans
        (finrank_euclideanSpace (𝕜 := ℂ) (ι := c)))).ge

@[simp] theorem productBasis_apply (n : ℕ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ c))
    (k : Fin n → ι) : productBasis n b k = productVector n (fun i => b (k i)) := by
  simp only [productBasis, OrthonormalBasis.coe_mk]

/-- The n-fold column sum factors exactly; no trace norm multiplicativity
is assumed, and n = 0 is included. -/
theorem matrixPower_column_mass (n : ℕ) (A : Matrix r c ℂ)
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ c)) :
    ∑ k, ‖flattening (matrixPower n A) (productBasis n b k)‖ =
      (∑ j, ‖flattening A (b j)‖) ^ n := by
  simp only [productBasis_apply, flattening_matrixPower_productVector, productVector_norm]
  rw [← Fintype.prod_sum (fun (_ : Fin n) j => ‖flattening A (b j)‖)]
  simp

/-- The full arbitrary-width trace overlap bound is proved from the actual
Gram eigenbasis on each site. -/
theorem matrixPower_trace_overlap (n : ℕ)
    (X : Matrix (Fin n → r) (Fin n → c) ℂ) (A : Matrix r c ℂ) :
    ‖(Xᴴ * matrixPower n A).trace‖ ≤
      ‖flattening X‖ * traceNorm (flattening A) ^ n := by
  let h := (ContinuousLinearMap.isPositive_adjoint_comp_self (flattening A)).toLinearMap
  let b := h.isSymmetric.eigenvectorBasis rfl
  have ht := trace_overlap_le_columns (flattening X) (flattening (matrixPower n A))
    (productBasis n b)
  rw [← flattening_conjTranspose, ← flattening_mul, trace_flattening,
    matrixPower_column_mass] at ht
  simpa only [b, h, gram_eigenbasis_column_norm, traceNorm] using ht

/-- The literal `analytic:flattening-overlap` estimate on site-major tensors. -/
theorem wholeLeg_product_overlap (n : ℕ) (e : α ≃ r × c)
    (x : EuclideanSpace ℂ (Fin n → α)) (a : EuclideanSpace ℂ α) :
    ‖inner ℂ x (productVector n (fun _ => a))‖ ≤
      ‖flattening (wholeLegMatrix n e x)‖ * traceNorm (flattening (legMatrix e a)) ^ n := by
  rw [← legMatrix_inner (wholeLegEquiv n e)]
  change ‖((wholeLegMatrix n e x)ᴴ *
    wholeLegMatrix n e (productVector n (fun _ => a))).trace‖ ≤ _
  rw [wholeLegMatrix_product]
  exact matrixPower_trace_overlap n _ _

/-! ## All actual input and output replica legs -/

abbrev Bits (t : ℕ) := Fin t → Fin 2
abbrev SiteAlphabet (t : ℕ) := Bits t × Bits t
abbrev OtherReplicas {t : ℕ} (a : Fin t) := {b : Fin t // b ≠ a}

/-- Removing a designated replica bit, without discarding any other bit. -/
def splitBit {t : ℕ} (a : Fin t) : Bits t ≃ Fin 2 × (OtherReplicas a → Fin 2) where
  toFun x := (x a, fun b => x b.val)
  invFun x := fun b => if h : b = a then x.1 else x.2 ⟨b, h⟩
  left_inv x := by funext b; dsimp; split_ifs with h <;> simp [h]
  right_inv x := by
    apply Prod.ext
    · simp
    · funext b; simp [b.property]

/-- Literal one-qubit output leg against the other 2t-1 qubit legs. -/
def outputLegEquiv {t : ℕ} (a : Fin t) :
    SiteAlphabet t ≃ Fin 2 × ((OtherReplicas a → Fin 2) × Bits t) :=
  (Equiv.prodCongr (splitBit a) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

/-- Literal one-qubit input leg. This is coefficient rearrangement, with
no implicit complex conjugation of the vector coefficients. -/
def inputLegEquiv {t : ℕ} (a : Fin t) :
    SiteAlphabet t ≃ Fin 2 × ((OtherReplicas a → Fin 2) × Bits t) :=
  (Equiv.prodComm _ _).trans (outputLegEquiv a)

@[simp] theorem whole_output_leg {t : ℕ} (a : Fin t) (n : ℕ)
    (w : Fin n → SiteAlphabet t) (i : Fin n) :
    (wholeLegEquiv n (outputLegEquiv a) w).1 i = (w i).1 a := rfl

@[simp] theorem whole_input_leg {t : ℕ} (a : Fin t) (n : ℕ)
    (w : Fin n → SiteAlphabet t) (i : Fin n) :
    (wholeLegEquiv n (inputLegEquiv a) w).1 i = (w i).2 a := rfl

end
end AdditiveDichotomyRebuild.BulkTensorGeometry
