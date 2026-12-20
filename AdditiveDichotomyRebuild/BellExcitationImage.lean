import AdditiveDichotomyRebuild.BellProjectorTangentCore

/-!
# Image of the lower-right block of the Bell projector derivative

The distinguished coordinate represents the vacuum. The other coordinates
represent traceless excitations. Computing the tensor derivative on the
single-site embeddings identifies the image of its lower-right block
with the sum of the corresponding site ranges.
-/

namespace AdditiveDichotomyRebuild.BellExcitationImage

open BellProjectorTangentCore
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Zero ι]

def vacuum : ι → ℂ := fun a => if a = 0 then 1 else 0

def projector : Mat ι := fun a b => if a = 0 ∧ b = 0 then 1 else 0

def configuration {n : ℕ} (i : Fin n) (a : ι) : Fin n → ι :=
  Function.update (fun _ => 0) i a

def vacuumOff {n : ℕ} (i : Fin n) (y : Fin n → ι) : Prop :=
  ∀ j, j ≠ i → y j = 0

@[simp] theorem configuration_self {n : ℕ} (i : Fin n) (a : ι) :
    configuration i a i = a := by simp [configuration]

@[simp] theorem configuration_other {n : ℕ} {i j : Fin n} (h : j ≠ i) (a : ι) :
    configuration i a j = 0 := by simp [configuration, h]

theorem configuration_injective {n : ℕ} (i : Fin n) :
    Function.Injective (configuration (ι := ι) i) := by
  intro a b h
  simpa using congrFun h i

theorem eq_configuration_iff {n : ℕ} (i : Fin n) (y : Fin n → ι) (a : ι) :
    y = configuration i a ↔ vacuumOff i y ∧ y i = a := by
  constructor
  · rintro rfl
    exact ⟨fun j hj => configuration_other hj a, configuration_self i a⟩
  · rintro ⟨hy, ha⟩
    funext j
    by_cases hji : j = i
    · subst j; simpa using ha
    · rw [configuration_other hji, hy j hji]

theorem configuration_eq_different {n : ℕ} {i j : Fin n} (h : i ≠ j) (a b : ι) :
    configuration i a = configuration j b ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro he
    have hi := congrFun he i
    have hj := congrFun he j
    simp only [configuration_self, configuration_other h] at hi
    simp only [configuration_self, configuration_other (Ne.symm h)] at hj
    exact ⟨hi, hj.symm⟩
  · rintro ⟨rfl, rfl⟩
    simp [configuration]

/-- The columns are the literal coordinate vectors |i,a>, including a=0. -/
def embedding {n : ℕ} (i : Fin n) : Matrix (Fin n → ι) ι ℂ :=
  fun y a => if y = configuration i a then 1 else 0

@[simp] theorem embedding_adjoint_mulVec {n : ℕ} (i : Fin n) (w : (Fin n → ι) → ℂ)
    (a : ι) : (embedding (ι := ι) i).conjTranspose.mulVec w a = w (configuration i a) := by
  classical
  simp [embedding, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

theorem embedding_mulVec {n : ℕ} (i : Fin n) (v : ι → ℂ) (y : Fin n → ι) :
    (embedding (ι := ι) i).mulVec v y = if vacuumOff i y then v (y i) else 0 := by
  classical
  by_cases hy : vacuumOff i y <;>
    simp [embedding, Matrix.mulVec, dotProduct, eq_configuration_iff, hy]

/-- Different physical sites overlap only in the vacuum column. -/
theorem embedding_overlap {n : ℕ} (i j : Fin n) :
    (embedding (ι := ι) i).conjTranspose * embedding (ι := ι) j =
      if i = j then 1 else projector := by
  classical
  ext a b
  by_cases hij : i = j
  · subst j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, embedding,
      (configuration_injective (ι := ι) i).eq_iff, Matrix.one_apply, eq_comm]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, embedding,
      configuration_eq_different (Ne.symm hij), projector, hij, and_comm]

/-- The inserted operator has exactly the off-vacuum support claimed by the
source. This statement holds for every local matrix, including non-Hermitian ones. -/
theorem embedding_sandwich {n : ℕ} (i : Fin n) (M : Mat ι) (y x : Fin n → ι) :
    (embedding (ι := ι) i * M * (embedding (ι := ι) i).conjTranspose) y x =
      if vacuumOff i y ∧ vacuumOff i x then M (y i) (x i) else 0 := by
  classical
  by_cases hy : vacuumOff i y <;> by_cases hx : vacuumOff i x <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, embedding,
      eq_configuration_iff, hy, hx]

theorem projector_tail {n : ℕ} (i : Fin n) (y x : Fin n → ι) :
    (∏ j ∈ Finset.univ.erase i, projector (y j) (x j)) =
      if vacuumOff i y ∧ vacuumOff i x then 1 else 0 := by
  classical
  by_cases h : vacuumOff i y ∧ vacuumOff i x
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp [projector, h.1 j hji, h.2 j hji]
  · rw [if_neg h]
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ ¬ (y j = 0 ∧ x j = 0) := by
      by_contra hn
      push_neg at hn
      exact h ⟨fun j hj => (hn j hj).1, fun j hj => (hn j hj).2⟩
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      (by simp [projector, hj])

/-- Exact tensor derivative as a sum of the concrete excitation embeddings. -/
theorem tangent_eq_sum_embeddings (M : Mat ι) (n : ℕ) :
    tangent projector n M = ∑ i : Fin n, embedding (ι := ι) i * M * (embedding (ι := ι) i).conjTranspose := by
  classical
  ext y x
  rw [tangent_apply]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [projector_tail, embedding_sandwich]
  split_ifs <;> simp

/-- Applying the derivative to any single-site column recovers the original
local block. The support condition is proved below for the actual lower block. -/
theorem tangent_mul_embedding {n : ℕ} (M : Mat ι) (hM : M * projector = 0)
    (i : Fin n) : tangent projector n M * embedding (ι := ι) i = embedding (ι := ι) i * M := by
  classical
  rw [tangent_eq_sum_embeddings, Matrix.sum_mul]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, embedding_overlap]
    simp
  · intro j hj hji
    rw [Matrix.mul_assoc, Matrix.mul_assoc, embedding_overlap, if_neg hji, hM]
    simp
  · simp

/-- The sum of the images of the SAME local matrix at every physical site. -/
def siteRange (M : Mat ι) (n : ℕ) : Submodule ℂ ((Fin n → ι) → ℂ) :=
  ⨆ i : Fin n, LinearMap.range (embedding (ι := ι) i * M).mulVecLin

/-- The crucial image equality in the Bell proof, with no image-equality
premise and no dimension/positivity assumption. Arity zero is included. -/
theorem tangent_range_eq_siteRange (M : Mat ι) (hM : M * projector = 0) (n : ℕ) :
    LinearMap.range (tangent projector n M).mulVecLin = siteRange M n := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change (tangent projector n M).mulVec x ∈ siteRange M n
    rw [tangent_eq_sum_embeddings, Matrix.sum_mulVec]
    apply Submodule.sum_mem
    intro i hi
    have hm : (embedding (ι := ι) i * M * (embedding (ι := ι) i).conjTranspose).mulVec x ∈
        LinearMap.range (embedding (ι := ι) i * M).mulVecLin := by
      refine ⟨(embedding (ι := ι) i).conjTranspose.mulVec x, ?_⟩
      exact Matrix.mulVec_mulVec _ _ _
    exact (le_iSup (fun j : Fin n => LinearMap.range (embedding (ι := ι) j * M).mulVecLin) i) hm
  · apply iSup_le
    intro i
    rintro _ ⟨x, rfl⟩
    refine ⟨(embedding (ι := ι) i).mulVec x, ?_⟩
    change (tangent projector n M).mulVec ((embedding (ι := ι) i).mulVec x) =
      (embedding (ι := ι) i * M).mulVec x
    rw [Matrix.mulVec_mulVec, tangent_mul_embedding M hM i]

theorem projector_eq_outer : (projector : Mat ι) = outer vacuum vacuum := by
  ext a b
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [projector, outer, vacuum, ha, hb]

theorem vacuum_normalized : pair (vacuum : ι → ℂ) vacuum = 1 := by
  simp [pair, vacuum]

theorem projector_idempotent : (projector : Mat ι) * projector = projector := by
  rw [projector_eq_outer]
  exact outer_idempotent vacuum_normalized

theorem lower_block_supported (H : Mat ι) :
    ((1 - projector) * H * (1 - projector)) * projector = 0 := by
  have hq : ((1 - projector) * projector : Mat ι) = 0 := by
    rw [sub_mul, one_mul, projector_idempotent, sub_self]
  rw [mul_assoc, hq, mul_zero]

/-- Actual lower-right Bell block: every support premise is now discharged. -/
theorem lower_block_range_eq_siteRange (H : Mat ι) (n : ℕ) :
    LinearMap.range (tangent projector n ((1 - projector) * H * (1 - projector))).mulVecLin =
      siteRange ((1 - projector) * H * (1 - projector)) n :=
  tangent_range_eq_siteRange _ (lower_block_supported H) n

end

end AdditiveDichotomyRebuild.BellExcitationImage
