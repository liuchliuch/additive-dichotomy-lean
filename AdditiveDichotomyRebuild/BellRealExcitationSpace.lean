import AdditiveDichotomyRebuild.BellExcitationImage
import AdditiveDichotomyRebuild.BellPauliVectorization

/-!
# Realification of the actual Bell excitation image

The real space is constructed from the actual complex matrix image. Its
nonzeroness, repeated-site form, and native adjoint invariance are derived;
no real invariant-space witness is supplied. Physical Pauli-space transport
is kept separate from this coordinate-level result.
-/

namespace AdditiveDichotomyRebuild.BellRealExcitationSpace

open BellProjectorTangentCore BellExcitationImage
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {α β : Type*}

def realPart (α : Type*) : (α → ℂ) →ₗ[ℝ] (α → ℝ) where
  toFun v := fun a => (v a).re
  map_add' v w := by funext a; simp
  map_smul' r v := by funext a; simp

def realMatrix (A : Matrix α β ℂ) : Matrix α β ℝ := fun a b => (A a b).re

def realify (W : Submodule ℂ (α → ℂ)) : Submodule ℝ (α → ℝ) :=
  (W.restrictScalars ℝ).map (realPart α)

theorem realify_iSup {κ : Sort*} (W : κ → Submodule ℂ (α → ℂ)) :
    realify (⨆ k, W k) = ⨆ k, realify (W k) := by
  simp only [realify, Submodule.restrictScalars_iSup, Submodule.map_iSup]

/-- Imaginary components are not lost: multiplication by i stays inside a
complex subspace, so its realification vanishes only when the space does. -/
theorem realify_eq_bot_iff (W : Submodule ℂ (α → ℂ)) : realify W = ⊥ ↔ W = ⊥ := by
  constructor
  · intro h
    apply (Submodule.eq_bot_iff W).mpr
    intro v hv
    have hre : realPart α v = 0 := by
      have hm : realPart α v ∈ realify W := ⟨v, hv, rfl⟩
      simpa [h] using hm
    have him : realPart α (Complex.I • v) = 0 := by
      have hm : realPart α (Complex.I • v) ∈ realify W :=
        ⟨Complex.I • v, W.smul_mem Complex.I hv, rfl⟩
      simpa [h] using hm
    funext a
    apply Complex.ext
    · exact congrFun hre a
    · have he := congrFun him a
      simpa [realPart, Complex.mul_re] using he
  · rintro rfl
    simp [realify]

theorem realify_ne_bot {W : Submodule ℂ (α → ℂ)} (hW : W ≠ ⊥) : realify W ≠ ⊥ :=
  fun h => hW ((realify_eq_bot_iff W).mp h)

theorem real_entry_im_zero {z : ℂ} (hz : star z = z) : z.im = 0 := by
  have h := congrArg Complex.im hz
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

theorem realPart_mulVec [Fintype β] (A : Matrix α β ℂ)
    (hA : ∀ a b, star (A a b) = A a b) (v : β → ℂ) :
    realPart α (A.mulVec v) = (realMatrix A).mulVec (realPart β v) := by
  funext a
  simp only [realPart, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
    realMatrix, Complex.re_sum, Complex.mul_re, real_entry_im_zero (hA a _),
    zero_mul, sub_zero]

theorem restrictScalars_map_matrix [Fintype β] (W : Submodule ℂ (β → ℂ))
    (A : Matrix α β ℂ) :
    (W.map A.mulVecLin).restrictScalars ℝ =
      (W.restrictScalars ℝ).map (A.mulVecLin.restrictScalars ℝ) := by
  ext x
  rfl

/-- Realification commutes with an actual real matrix, including rectangular
site embeddings. This is proved by the coordinate multiplication formula. -/
theorem realify_map_matrix [Fintype β] (W : Submodule ℂ (β → ℂ))
    (A : Matrix α β ℂ) (hA : ∀ a b, star (A a b) = A a b) :
    realify (W.map A.mulVecLin) = (realify W).map (realMatrix A).mulVecLin := by
  unfold realify
  rw [restrictScalars_map_matrix, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro v
  exact realPart_mulVec A hA v

section SiteImage

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Zero ι]

/-- The same real local space at all sites, using the concrete embeddings. -/
def realSiteRange (L : Submodule ℝ (ι → ℝ)) (n : ℕ) :
    Submodule ℝ ((Fin n → ι) → ℝ) :=
  ⨆ i : Fin n, L.map (realMatrix (embedding (ι := ι) i)).mulVecLin

theorem embedding_real {n : ℕ} (i : Fin n) (y : Fin n → ι) (a : ι) :
    star (embedding (ι := ι) i y a) = embedding (ι := ι) i y a := by
  simp [embedding]

/-- The real part of the whole derivative image is the repeated local real
part of im M. Neither containment nor equality is presumed. -/
theorem realify_siteRange (M : Mat ι) (n : ℕ) :
    realify (siteRange M n) = realSiteRange (realify (LinearMap.range M.mulVecLin)) n := by
  rw [siteRange, realify_iSup]
  apply iSup_congr
  intro i
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact realify_map_matrix _ _ (embedding_real i)

/-- Matrix commutation plus an actual two-sided inverse gives submodule
image equality, using the already proved set-image theorem. -/
theorem range_map_eq_of_commute (R S D : Mat ι)
    (hRS : R * S = 1) (hSR : S * R = 1) (hRD : R * D = D * R) :
    (LinearMap.range D.mulVecLin).map R.mulVecLin = LinearMap.range D.mulVecLin := by
  ext v
  have hset := image_range_eq_of_commute R S D hRS hSR hRD
  simpa only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply,
    Set.mem_image, Set.mem_range] using Set.ext_iff.mp hset v

/-- All inputs are the original basepoint and derivative commutators. The
lower block, its exact image, and its real repeated-site form are derived. -/
theorem lower_real_siteRange_invariant (H : Mat ι) (n : ℕ) (R S : TensorMat ι n)
    (hRS : R * S = 1) (hSR : S * R = 1)
    (hR : ∀ y x, star (R y x) = R y x)
    (hbase : R * tensorPower projector n = tensorPower projector n * R)
    (hlin : R * tangent projector n H = tangent projector n H * R) :
    (realSiteRange (realify (LinearMap.range
      (((1 - projector) * H * (1 - projector))).mulVecLin)) n).map
        (realMatrix R).mulVecLin =
      realSiteRange (realify (LinearMap.range
        (((1 - projector) * H * (1 - projector))).mulVecLin)) n := by
  have hb := (tangent_four_blocks_commute projector_idempotent H n R hbase hlin).2.2.2
  have hi := range_map_eq_of_commute R S
    (tangent projector n ((1 - projector) * H * (1 - projector))) hRS hSR hb
  have he := congrArg realify hi
  rw [realify_map_matrix _ R hR, lower_block_range_eq_siteRange,
    realify_siteRange] at he
  exact he

end SiteImage

end

end AdditiveDichotomyRebuild.BellRealExcitationSpace
