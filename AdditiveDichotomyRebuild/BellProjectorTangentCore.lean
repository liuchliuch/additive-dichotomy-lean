import Mathlib

/-!
# The four blocks of the tensor-power derivative at a projector

For `P * P = P`, compression by the tensor powers of `P` and their
complements splits the derivative into four blocks. Commutation with
the tensor power and the derivative implies commutation with each block.
For a rank-one projector the blocks admit explicit formulas in terms
of the defining vector. The Bell specialization uses a normalized
vector in computational coordinates.
-/

namespace AdditiveDichotomyRebuild.BellProjectorTangentCore

open scoped BigOperators Matrix.Norms.Elementwise

set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {ι : Type*} [Fintype ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℂ
abbrev TensorMat (ι : Type*) (n : ℕ) := Mat (Fin n → ι)

def tensorPower (A : Mat ι) (n : ℕ) : TensorMat ι n :=
  fun y x => ∏ i, A (y i) (x i)

def entry (y x : ι) : Mat ι →L[ℂ] ℂ := by
  change (ι → ι → ℂ) →L[ℂ] ℂ
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) x).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ι → ℂ) y)

@[simp] theorem entry_apply (y x : ι) (A : Mat ι) : entry y x A = A y x := rfl

def leftMul (A : Mat ι) : Mat ι →L[ℂ] Mat ι :=
  ContinuousLinearMap.pi fun y => ContinuousLinearMap.pi fun x =>
    ∑ z, A y z • entry z x

def rightMul (A : Mat ι) : Mat ι →L[ℂ] Mat ι :=
  ContinuousLinearMap.pi fun y => ContinuousLinearMap.pi fun x =>
    ∑ z, A z x • entry y z

@[simp] theorem leftMul_apply (A B : Mat ι) : leftMul A B = A * B := by
  ext y x
  change (∑ z, A y z • entry z x) B = (A * B) y x
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    entry_apply, smul_eq_mul, Matrix.mul_apply]

@[simp] theorem rightMul_apply (A B : Mat ι) : rightMul A B = B * A := by
  ext y x
  change (∑ z, A z x • entry y z) B = (B * A) y x
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    entry_apply, smul_eq_mul, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z hz
  exact mul_comm _ _

/-- The actual complex Fréchet derivative: replace one tensor factor by H. -/
def tangent (A : Mat ι) (n : ℕ) : Mat ι →L[ℂ] TensorMat ι n := by
  classical
  exact ContinuousLinearMap.pi fun y => ContinuousLinearMap.pi fun x =>
    ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, A (y j) (x j)) • entry (y i) (x i)

@[simp] theorem tangent_apply (A H : Mat ι) (n : ℕ) (y x : Fin n → ι) :
    tangent A n H y x =
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, A (y j) (x j)) * H (y i) (x i) := by
  classical
  change (∑ i : Fin n,
    (∏ j ∈ Finset.univ.erase i, A (y j) (x j)) • entry (y i) (x i)) H = _
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    entry_apply, smul_eq_mul]

theorem hasFDerivAt_tensorPower (A : Mat ι) (n : ℕ) :
    HasFDerivAt (fun B : Mat ι => tensorPower B n) (tangent A n) A := by
  classical
  unfold tangent
  apply hasFDerivAt_pi.mpr
  intro y
  apply hasFDerivAt_pi.mpr
  intro x
  exact HasFDerivAt.finsetProd (fun i _ => (entry (y i) (x i)).hasFDerivAt)

theorem tensorPower_mul (A B : Mat ι) (n : ℕ) :
    tensorPower (A * B) n = tensorPower A n * tensorPower B n := by
  classical
  ext y x
  simp only [tensorPower, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem tangent_mul_right (A B H : Mat ι) (n : ℕ) :
    tangent (A * B) n (H * B) = tangent A n H * tensorPower B n := by
  have h1 : HasFDerivAt (fun X : Mat ι => tensorPower (X * B) n)
      ((tangent (A * B) n).comp (rightMul B)) A := by
    have hbase : HasFDerivAt (fun X : Mat ι => tensorPower X n)
        (tangent (A * B) n) (rightMul B A) := by
      simpa only [rightMul_apply] using hasFDerivAt_tensorPower (A * B) n
    have hcomp := hbase.comp (f := fun X => rightMul B X) A (rightMul B).hasFDerivAt
    simpa only [Function.comp_def, rightMul_apply] using hcomp
  have h2 : HasFDerivAt (fun X : Mat ι => tensorPower (X * B) n)
      ((rightMul (tensorPower B n)).comp (tangent A n)) A := by
    simpa only [Function.comp_def, rightMul_apply, ← tensorPower_mul] using
      (rightMul (tensorPower B n)).hasFDerivAt.comp A (hasFDerivAt_tensorPower A n)
  have he := congrArg (fun L : Mat ι →L[ℂ] TensorMat ι n => L H) (h1.unique h2)
  simpa only [ContinuousLinearMap.comp_apply, rightMul_apply] using he

theorem tangent_mul_left (A B H : Mat ι) (n : ℕ) :
    tangent (A * B) n (A * H) = tensorPower A n * tangent B n H := by
  have h1 : HasFDerivAt (fun X : Mat ι => tensorPower (A * X) n)
      ((tangent (A * B) n).comp (leftMul A)) B := by
    have hbase : HasFDerivAt (fun X : Mat ι => tensorPower X n)
        (tangent (A * B) n) (leftMul A B) := by
      simpa only [leftMul_apply] using hasFDerivAt_tensorPower (A * B) n
    have hcomp := hbase.comp (f := fun X => leftMul A X) B (leftMul A).hasFDerivAt
    simpa only [Function.comp_def, leftMul_apply] using hcomp
  have h2 : HasFDerivAt (fun X : Mat ι => tensorPower (A * X) n)
      ((leftMul (tensorPower A n)).comp (tangent B n)) B := by
    simpa only [Function.comp_def, leftMul_apply, ← tensorPower_mul] using
      (leftMul (tensorPower A n)).hasFDerivAt.comp B (hasFDerivAt_tensorPower B n)
  have he := congrArg (fun L : Mat ι →L[ℂ] TensorMat ι n => L H) (h1.unique h2)
  simpa only [ContinuousLinearMap.comp_apply, leftMul_apply] using he

theorem tangent_radial (P : Mat ι) (n : ℕ) :
    tangent P n P = n • tensorPower P n := by
  classical
  ext y x
  simp only [tangent_apply]
  have hp (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, P (y j) (x j)) * P (y i) (x i) =
        tensorPower P n y x :=
    Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Matrix.smul_apply]

section ProjectorBlocks

variable [DecidableEq ι] {P : Mat ι} (hP : P * P = P)

include hP

/-- Local right compression really becomes global right compression. -/
theorem tangent_right_projector (H : Mat ι) (n : ℕ) :
    tangent P n (H * P) = tangent P n H * tensorPower P n := by
  simpa only [hP] using tangent_mul_right P P H n

theorem tangent_left_projector (H : Mat ι) (n : ℕ) :
    tangent P n (P * H) = tensorPower P n * tangent P n H := by
  simpa only [hP] using tangent_mul_left P P H n

theorem tangent_right_complement (H : Mat ι) (n : ℕ) :
    tangent P n (H * (1 - P)) = tangent P n H * (1 - tensorPower P n) := by
  rw [mul_sub, mul_one, map_sub, tangent_right_projector hP, mul_sub, mul_one]

theorem tangent_left_complement (H : Mat ι) (n : ℕ) :
    tangent P n ((1 - P) * H) = (1 - tensorPower P n) * tangent P n H := by
  rw [sub_mul, one_mul, map_sub, tangent_left_projector hP, sub_mul, one_mul]

/-- All four block identities, with the original single-site unknown H. -/
theorem tangent_four_compressions (H : Mat ι) (n : ℕ) :
    tangent P n (P * H * P) = tensorPower P n * tangent P n H * tensorPower P n ∧
    tangent P n ((1 - P) * H * P) =
      (1 - tensorPower P n) * tangent P n H * tensorPower P n ∧
    tangent P n (P * H * (1 - P)) =
      tensorPower P n * tangent P n H * (1 - tensorPower P n) ∧
    tangent P n ((1 - P) * H * (1 - P)) =
      (1 - tensorPower P n) * tangent P n H * (1 - tensorPower P n) := by
  simp only [tangent_right_projector hP, tangent_left_projector hP,
    tangent_right_complement hP, tangent_left_complement hP, and_self]

end ProjectorBlocks

/-- Algebraic four-block reconstruction, valid without Hermiticity. -/
theorem four_blocks_sum [DecidableEq ι] (P H : Mat ι) :
    P * H * P + (1 - P) * H * P + P * H * (1 - P) +
      (1 - P) * H * (1 - P) = H := by
  noncomm_ring

/-- Commuting operators commute with every Peirce compression. This proves
block invariance instead of adding it as a tangent assumption. -/
theorem commutes_compression (R A D B : Mat ι)
    (hA : R * A = A * R) (hD : R * D = D * R) (hB : R * B = B * R) :
    R * (A * D * B) = (A * D * B) * R := by
  calc
    _ = (R * A) * D * B := by simp only [mul_assoc]
    _ = (A * R) * D * B := by rw [hA]
    _ = A * (R * D) * B := by simp only [mul_assoc]
    _ = A * (D * R) * B := by rw [hD]
    _ = A * D * (R * B) := by simp only [mul_assoc]
    _ = _ := by rw [hB]; simp only [mul_assoc]

theorem commutes_complement [DecidableEq ι] (R P : Mat ι)
    (h : R * P = P * R) : R * (1 - P) = (1 - P) * R := by
  simp only [mul_sub, sub_mul, mul_one, one_mul, h]

/-- Commutation with the derivative of a projector solution separates into
four actual derivatives. Only the original two commutator equations enter. -/
theorem tangent_four_blocks_commute [DecidableEq ι] {P : Mat ι}
    (hP : P * P = P) (H : Mat ι) (n : ℕ) (R : TensorMat ι n)
    (hbase : R * tensorPower P n = tensorPower P n * R)
    (hlin : R * tangent P n H = tangent P n H * R) :
    R * tangent P n (P * H * P) = tangent P n (P * H * P) * R ∧
    R * tangent P n ((1 - P) * H * P) = tangent P n ((1 - P) * H * P) * R ∧
    R * tangent P n (P * H * (1 - P)) = tangent P n (P * H * (1 - P)) * R ∧
    R * tangent P n ((1 - P) * H * (1 - P)) =
      tangent P n ((1 - P) * H * (1 - P)) * R := by
  have hq := commutes_complement R (tensorPower P n) hbase
  simp only [tangent_right_projector hP, tangent_left_projector hP,
    tangent_right_complement hP, tangent_left_complement hP]
  exact ⟨commutes_compression _ _ _ _ hbase hlin hbase,
    commutes_compression _ _ _ _ hq hlin hbase,
    commutes_compression _ _ _ _ hbase hlin hq,
    commutes_compression _ _ _ _ hq hlin hq⟩

/-- The range-invariance step uses the actual matrix image, not a supplied
invariant subspace. A two-sided inverse upgrades inclusion to equality. -/
theorem image_range_eq_of_commute [DecidableEq ι] (R S M : Mat ι)
    (hRS : R * S = 1) (hSR : S * R = 1) (hRM : R * M = M * R) :
    Set.image R.mulVec (Set.range M.mulVec) = Set.range M.mulVec := by
  have hSM : S * M = M * S := by
    calc
      S * M = S * M * (R * S) := by rw [hRS, mul_one]
      _ = S * (M * R) * S := by simp only [mul_assoc]
      _ = S * (R * M) * S := by rw [hRM]
      _ = (S * R) * M * S := by simp only [mul_assoc]
      _ = M * S := by rw [hSR, one_mul]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨R.mulVec x, ?_⟩
    simp only [Matrix.mulVec_mulVec, hRM]
  · rintro _ ⟨x, rfl⟩
    refine ⟨M.mulVec (S.mulVec x), ⟨S.mulVec x, rfl⟩, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hRM,
      mul_assoc, hRS, mul_one]

/-! ## Normalized rank-one projectors, including the literal Bell vector -/

def outer (v w : ι → ℂ) : Mat ι := fun y x => v y * star (w x)
def pair (v w : ι → ℂ) : ℂ := ∑ i, star (v i) * w i

theorem outer_square (v : ι → ℂ) : outer v v * outer v v = pair v v • outer v v := by
  ext y x
  simp only [Matrix.mul_apply, outer, pair, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem outer_hermitian (v : ι → ℂ) : (outer v v).conjTranspose = outer v v := by
  ext y x
  simp [outer, Matrix.conjTranspose_apply, mul_comm]

theorem outer_idempotent {v : ι → ℂ} (hv : pair v v = 1) :
    outer v v * outer v v = outer v v := by rw [outer_square, hv, one_smul]

theorem outer_mulVec (v w x : ι → ℂ) :
    (outer v w).mulVec x = pair w x • v := by
  funext y
  simp only [Matrix.mulVec, dotProduct, outer, pair, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Exact one-dimensional range, derived from normalization. -/
theorem normalized_outer_range {v : ι → ℂ} (hv : pair v v = 1) :
    LinearMap.range (outer v v).mulVecLin = Submodule.span ℂ {v} := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    apply Submodule.mem_span_singleton.mpr
    exact ⟨pair v w, (outer_mulVec v v w).symm⟩
  · intro hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨c • v, ?_⟩
    change (outer v v).mulVec (c • v) = c • v
    rw [Matrix.mulVec_smul, outer_mulVec, hv, one_smul]

theorem normalized_outer_rank {v : ι → ℂ} (hv : pair v v = 1) :
    Matrix.rank (outer v v) = 1 := by
  have hn : v ≠ 0 := by
    intro hz
    rw [hz] at hv
    simpa [pair] using hv
  rw [Matrix.rank, normalized_outer_range hv]
  exact finrank_span_singleton hn

theorem outer_compression (v : ι → ℂ) (H : Mat ι) :
    outer v v * H * outer v v = pair v (H.mulVec v) • outer v v := by
  ext y x
  simp only [Matrix.mul_apply, outer, pair, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem tangent_rank_one_top_block (v : ι → ℂ) (H : Mat ι) (n : ℕ) :
    tangent (outer v v) n (outer v v * H * outer v v) =
      pair v (H.mulVec v) • (n • tensorPower (outer v v) n) := by
  rw [outer_compression, map_smul, tangent_radial]

/-! ## Explicit vacuum and one-excitation vectors -/

def tensorVector (v : ι → ℂ) (n : ℕ) : (Fin n → ι) → ℂ :=
  fun y => ∏ i, v (y i)

/-- The literal sum of vectors with b at one physical site and v elsewhere. -/
def collectiveVector (v b : ι → ℂ) (n : ℕ) : (Fin n → ι) → ℂ := by
  classical
  exact fun y => ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, v (y j)) * b (y i)

theorem outer_adjoint (v w : ι → ℂ) : (outer v w).conjTranspose = outer w v := by
  ext y x
  simp [outer, Matrix.conjTranspose_apply, mul_comm]

theorem tensorPower_outer (v w : ι → ℂ) (n : ℕ) :
    tensorPower (outer v w) n = outer (tensorVector v n) (tensorVector w n) := by
  ext y x
  simp [tensorPower, outer, tensorVector, Finset.prod_mul_distrib]

theorem mul_outer (H : Mat ι) (v w : ι → ℂ) :
    H * outer v w = outer (H.mulVec v) w := by
  ext y x
  simp only [Matrix.mul_apply, outer, Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem tangent_adjoint (A H : Mat ι) (n : ℕ) :
    (tangent A n H).conjTranspose = tangent A.conjTranspose n H.conjTranspose := by
  ext y x
  simp [Matrix.conjTranspose_apply, tangent_apply, map_sum, map_prod]

/-- The b block in the source's displayed four-term derivative, proved
entrywise from the product derivative. -/
theorem tangent_outer_right (v b : ι → ℂ) (n : ℕ) :
    tangent (outer v v) n (outer b v) =
      outer (collectiveVector v b n) (tensorVector v n) := by
  classical
  ext y x
  simp only [tangent_apply, outer, Finset.prod_mul_distrib, collectiveVector,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hx : (∏ j ∈ Finset.univ.erase i, star (v (x j))) * star (v (x i)) =
      star (tensorVector v n x) := by
    rw [Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
    simp [tensorVector]
  calc
    _ = ((∏ j ∈ Finset.univ.erase i, v (y j)) * b (y i)) *
        ((∏ j ∈ Finset.univ.erase i, star (v (x j))) * star (v (x i))) := by ring
    _ = _ := by rw [hx]

/-- The c block is independent of b: H need not be Hermitian. -/
theorem tangent_outer_left (v c : ι → ℂ) (n : ℕ) :
    tangent (outer v v) n (outer v c) =
      outer (tensorVector v n) (collectiveVector v c n) := by
  have he := congrArg Matrix.conjTranspose (tangent_outer_right v c n)
  simpa only [tangent_adjoint, outer_adjoint] using he

/-- An exact four-term tensor derivative. The top coefficient, both
one-excitation vectors, and lower-right inserted block all come from H.
Normalization is required only to interpret P as a projector, not for this identity. -/
theorem rank_one_derivative_four_blocks [DecidableEq ι]
    (v : ι → ℂ) (H : Mat ι) (n : ℕ) :
    tangent (outer v v) n H =
      pair v (H.mulVec v) • (n • tensorPower (outer v v) n) +
      outer (collectiveVector v (((1 - outer v v) * H).mulVec v) n) (tensorVector v n) +
      outer (tensorVector v n)
        (collectiveVector v (((1 - outer v v) * H.conjTranspose).mulVec v) n) +
      tangent (outer v v) n ((1 - outer v v) * H * (1 - outer v v)) := by
  have hl : (1 - outer v v) * H * outer v v =
      outer (((1 - outer v v) * H).mulVec v) v := mul_outer _ _ _
  have hu : outer v v * H * (1 - outer v v) =
      outer v (((1 - outer v v) * H.conjTranspose).mulVec v) := by
    have he := congrArg Matrix.conjTranspose
      (mul_outer ((1 - outer v v) * H.conjTranspose) v v)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      outer_adjoint, mul_assoc] using he
  have he := congrArg (fun K : Mat ι => tangent (outer v v) n K)
    (four_blocks_sum (outer v v) H)
  rw [map_add, map_add, map_add, tangent_rank_one_top_block, hl, hu,
    tangent_outer_right, tangent_outer_left] at he
  exact he.symm

abbrev TwoBits := Fin 2 × Fin 2

def bellVector : TwoBits → ℂ :=
  fun x => if x.1 = x.2 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

def bellProjector : Mat TwoBits := outer bellVector bellVector

theorem bellVector_normalized : pair bellVector bellVector = 1 := by
  have hr : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by
    intro hz
    rw [hz] at hr
    norm_num at hr
  simp [pair, bellVector, Fintype.sum_prod_type, Fin.sum_univ_two]
  field_simp [hn]
  linear_combination -hr

theorem bellProjector_idempotent : bellProjector * bellProjector = bellProjector :=
  outer_idempotent bellVector_normalized

theorem bellProjector_hermitian : bellProjector.conjTranspose = bellProjector :=
  outer_hermitian bellVector

theorem bellProjector_rank_one : Matrix.rank bellProjector = 1 :=
  normalized_outer_rank bellVector_normalized

theorem bell_tensor_hasFDerivAt (n : ℕ) :
    HasFDerivAt (fun A : Mat TwoBits => tensorPower A n)
      (tangent bellProjector n) bellProjector :=
  hasFDerivAt_tensorPower bellProjector n

end

end AdditiveDichotomyRebuild.BellProjectorTangentCore
