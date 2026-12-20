import AdditiveDichotomyRebuild.FormConventionBridge
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Schur rigidity of actual multiplicity Bell tensors

Independent finite-dimensional step of `thm:bulk-multiplicity-rigidity`.
The action is a genuine unitary representation of an arbitrary group.
The defining equation is the tensor convention A T Aᵀ = ξ T.
Neither a self-duality, an invertible form, nor a Schur dimension is assumed.
-/

namespace AdditiveDichotomyRebuild.MultiplicityBellForms

noncomputable section
open Representation Matrix
open scoped ComplexOrder

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

abbrev Mat := Matrix ι ι ℂ

/-- The literal coordinate action of the unitary matrix representation. -/
def representation (ρ : G →* Matrix.unitaryGroup ι ℂ) : Representation ℂ G (ι → ℂ) where
  toFun g := Matrix.toLin' (ρ g).val
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by
    change Matrix.toLin' (ρ (g * h)).val =
      (Matrix.toLin' (ρ g).val).comp (Matrix.toLin' (ρ h).val)
    rw [map_mul, Matrix.UnitaryGroup.mul_val, Matrix.toLin'_mul]

/-- All actual tensors with the fixed scalar character, as a submodule. -/
def tensorSpace (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ) : Submodule ℂ (Mat (ι := ι)) where
  carrier := {T | ∀ g, (ρ g).val * T * (ρ g).val.transpose = (ξ g : ℂ) • T}
  zero_mem' := by simp
  add_mem' hT hS := by intro g; simp [mul_add, add_mul, hT g, hS g]
  smul_mem' c T hT := by
    intro g
    simp only [mul_smul_comm, smul_mul_assoc, hT g, smul_smul]
    rw [mul_comm c]

@[simp] theorem mem_tensorSpace (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    (T : Mat (ι := ι)) :
    T ∈ tensorSpace ρ ξ ↔ ∀ g, (ρ g).val * T * (ρ g).val.transpose = (ξ g : ℂ) • T := Iff.rfl

/-- Rearrangement uses the true inverse-transpose, not a same-matrix form identification. -/
theorem tensor_intertwining (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    {T : Mat (ι := ι)} (hT : T ∈ tensorSpace ρ ξ) (g : G) :
    (ρ g).val * T = (ξ g : ℂ) • (T * (ρ g⁻¹).val.transpose) := by
  have hi : (ρ g).val.transpose * (ρ g⁻¹).val.transpose = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.UnitaryGroup.mul_val, ← map_mul]
    simp
  calc
    (ρ g).val * T = (ρ g).val * T * ((ρ g).val.transpose * (ρ g⁻¹).val.transpose) := by rw [hi, mul_one]
    _ = ((ρ g).val * T * (ρ g).val.transpose) * (ρ g⁻¹).val.transpose := by simp only [mul_assoc]
    _ = _ := by rw [hT g, smul_mul_assoc]

/-- The actual matrix image is an invariant subspace. -/
def tensorImage (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    {T : Mat (ι := ι)} (hT : T ∈ tensorSpace ρ ξ) : Subrepresentation (representation ρ) where
  toSubmodule := LinearMap.range (Matrix.toLin' T)
  apply_mem_toSubmodule g := by
    rintro x ⟨y, rfl⟩
    refine ⟨(ξ g : ℂ) • ((ρ g⁻¹).val.transpose *ᵥ y), ?_⟩
    change T *ᵥ ((ξ g : ℂ) • ((ρ g⁻¹).val.transpose *ᵥ y)) =
      (ρ g).val *ᵥ (T *ᵥ y)
    rw [Matrix.mulVec_mulVec, tensor_intertwining ρ ξ hT g]
    simp [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

/-- A nonzero tensor has full image by irreducibility, hence is invertible. -/
theorem tensor_isUnit (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    [IsIrreducible (representation ρ)] {T : Mat (ι := ι)}
    (hT : T ∈ tensorSpace ρ ξ) (hne : T ≠ 0) : IsUnit T := by
  have htop : tensorImage ρ ξ hT = ⊤ := by
    rcases eq_bot_or_eq_top (tensorImage ρ ξ hT) with h | h
    · have hr : LinearMap.range (Matrix.toLin' T) = ⊥ :=
        congrArg Subrepresentation.toSubmodule h
      have hz := LinearMap.range_eq_bot.mp hr
      exact (hne (Matrix.toLin'.injective (by simpa using hz))).elim
    · exact h
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  exact LinearMap.range_eq_top.mp (show LinearMap.range (Matrix.toLin' T) = ⊤ from
    congrArg Subrepresentation.toSubmodule htop)

/-- Schur scalarity is derived from Mathlib's actual irreducible representation. -/
theorem commuting_eq_scalar (ρ : G →* Matrix.unitaryGroup ι ℂ)
    [IsIrreducible (representation ρ)] (F : Mat (ι := ι))
    (hF : ∀ g, F * (ρ g).val = (ρ g).val * F) :
    ∃ c : ℂ, F = c • (1 : Mat (ι := ι)) := by
  let f : IntertwiningMap (representation ρ) (representation ρ) :=
    { toLinearMap := Matrix.toLin' F
      isIntertwining' g := by
        change (Matrix.toLin' F).comp (Matrix.toLin' (ρ g).val) =
          (Matrix.toLin' (ρ g).val).comp (Matrix.toLin' F)
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hF g] }
  obtain ⟨c, hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective f
  refine ⟨c, ?_⟩
  apply Matrix.toLin'.injective
  have he := congrArg IntertwiningMap.toLinearMap hc
  change c • (LinearMap.id : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = Matrix.toLin' F at he
  simpa using he.symm

/-- Two nonzero tensors with the same character differ by a scalar. -/
theorem tensor_eq_smul (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    [IsIrreducible (representation ρ)] {T S : Mat (ι := ι)}
    (hT : T ∈ tensorSpace ρ ξ) (hne : T ≠ 0) (hS : S ∈ tensorSpace ρ ξ) :
    ∃ c : ℂ, S = c • T := by
  obtain ⟨U, hU⟩ := tensor_isUnit ρ ξ hT hne
  have hUT : (U : Mat (ι := ι)) = T := hU
  let V : Mat (ι := ι) := ↑(U⁻¹)
  have hTV : T * V = 1 := by rw [← hUT]; exact U.val_inv
  have hVT : V * T = 1 := by rw [← hUT]; exact U.inv_val
  have hcomm : ∀ g, (S * V) * (ρ g).val = (ρ g).val * (S * V) := by
    intro g
    let B := (ρ g⁻¹).val.transpose
    have hleft : V * (ρ g).val = (ξ g : ℂ) • (B * V) := by
      calc
        V * (ρ g).val = V * ((ρ g).val * T) * V := by simp [mul_assoc, hTV]
        _ = V * ((ξ g : ℂ) • (T * B)) * V := by rw [tensor_intertwining ρ ξ hT g]
        _ = _ := by simp [← mul_assoc, hVT]
    calc
      (S * V) * (ρ g).val = S * (V * (ρ g).val) := by rw [mul_assoc]
      _ = (ξ g : ℂ) • (S * B * V) := by rw [hleft]; simp [mul_assoc]
      _ = ((ρ g).val * S) * V := by rw [tensor_intertwining ρ ξ hS g]; simp [B]
      _ = _ := by rw [mul_assoc]
  obtain ⟨c, hc⟩ := commuting_eq_scalar ρ (S * V) hcomm
  refine ⟨c, ?_⟩
  calc
    S = (S * V) * T := by simp [mul_assoc, hVT]
    _ = c • T := by rw [hc]; simp

/-- The actual tensor submodule, not a postulated Hom dimension, has dimension ≤ 1. -/
theorem tensorSpace_finrank_le_one (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    [IsIrreducible (representation ρ)] : Module.finrank ℂ (tensorSpace ρ ξ) ≤ 1 := by
  classical
  by_cases hz : ∀ T : tensorSpace ρ ξ, T = 0
  · exact finrank_le_one (0 : tensorSpace ρ ξ) (fun T => ⟨0, by simpa using (hz T).symm⟩)
  · push Not at hz
    obtain ⟨T, hT⟩ := hz
    apply finrank_le_one T
    intro S
    obtain ⟨c, hc⟩ := tensor_eq_smul ρ ξ T.property
      (fun h => hT (Subtype.ext h)) S.property
    exact ⟨c, Subtype.ext hc.symm⟩

/-- Transpose preserves the same tensor-character space. -/
theorem transpose_mem_tensorSpace (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    {T : Mat (ι := ι)} (hT : T ∈ tensorSpace ρ ξ) : T.transpose ∈ tensorSpace ρ ξ := by
  intro g
  have h := congrArg Matrix.transpose (hT g)
  simpa [Matrix.transpose_mul, Matrix.transpose_smul, mul_assoc] using h

/-- The sign follows from one-dimensionality and transpose squared = identity. -/
theorem tensor_transpose_eq_or_neg (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    [IsIrreducible (representation ρ)] {T : Mat (ι := ι)}
    (hT : T ∈ tensorSpace ρ ξ) (hne : T ≠ 0) : T.transpose = T ∨ T.transpose = -T := by
  obtain ⟨c, hc⟩ := tensor_eq_smul ρ ξ hT hne (transpose_mem_tensorSpace ρ ξ hT)
  have hs : (c * c) • T = (1 : ℂ) • T := by
    calc
      (c * c) • T = c • T.transpose := by rw [hc, smul_smul]
      _ = T := by simpa [Matrix.transpose_smul] using (congrArg Matrix.transpose hc).symm
      _ = _ := by simp
  have hc2 : c * c = 1 := (smul_left_injective ℂ hne) hs
  have he : (c - 1) * (c + 1) = 0 := by linear_combination hc2
  rcases mul_eq_zero.mp he with he | he
  · left; rw [sub_eq_zero.mp he] at hc; simpa using hc
  · right
    have hc1 : c = -1 := eq_neg_of_add_eq_zero_left he
    rw [hc1] at hc; simpa using hc

/-- Gram covariance, before any unit-modulus property of the scalar is assumed. -/
theorem tensor_gram_covariance (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    {T : Mat (ι := ι)} (hT : T ∈ tensorSpace ρ ξ) (g : G) :
    (ρ g).val * (T * T.conjTranspose) * (ρ g).val.conjTranspose =
      ((ξ g : ℂ) * star (ξ g : ℂ)) • (T * T.conjTranspose) := by
  have hu : (ρ g).val.transpose * (ρ g).val.transpose.conjTranspose = 1 :=
    (Matrix.transpose_mem_unitaryGroup_iff.mpr (ρ g).property).2
  calc
    (ρ g).val * (T * T.conjTranspose) * (ρ g).val.conjTranspose =
        ((ρ g).val * T * (ρ g).val.transpose) *
          ((ρ g).val * T * (ρ g).val.transpose).conjTranspose := by
      simp only [Matrix.conjTranspose_mul, mul_assoc]
      rw [← mul_assoc (ρ g).val.transpose, hu]
      simp
    _ = _ := by
      rw [hT g, Matrix.conjTranspose_smul, smul_mul_smul_comm]

/-- Unitarity of the tensor forces the character values to have unit modulus.
This is a conclusion even for an arbitrary initially nonunitary character. -/
theorem tensor_character_mul_star (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    {T : Mat (ι := ι)} (hT : T ∈ tensorSpace ρ ξ) (hne : T ≠ 0) (g : G) :
    (ξ g : ℂ) * star (ξ g : ℂ) = 1 := by
  have htrace := congrArg Matrix.trace (tensor_gram_covariance ρ ξ hT g)
  have hu : (ρ g).val.conjTranspose * (ρ g).val = 1 := (ρ g).property.1
  rw [Matrix.trace_mul_cycle, hu, one_mul, Matrix.trace_smul, smul_eq_mul] at htrace
  have hn : Matrix.trace (T * T.conjTranspose) ≠ 0 :=
    mt Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hne
  apply mul_right_cancel₀ hn
  simpa using htrace.symm

/-- The positive Gram matrix commutes with the original representation. -/
theorem tensor_gram_commutes (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    {T : Mat (ι := ι)} (hT : T ∈ tensorSpace ρ ξ) (hne : T ≠ 0) (g : G) :
    (T * T.conjTranspose) * (ρ g).val = (ρ g).val * (T * T.conjTranspose) := by
  have hc := tensor_gram_covariance ρ ξ hT g
  rw [tensor_character_mul_star ρ ξ hT hne g, one_smul] at hc
  have hu : (ρ g).val.conjTranspose * (ρ g).val = 1 := (ρ g).property.1
  have he := congrArg (fun A : Mat (ι := ι) => A * (ρ g).val) hc
  simpa [mul_assoc, hu] using he.symm

/-- The scalar in TT† is real and strictly positive, derived from full rank. -/
theorem tensor_gram_eq_positive_scalar (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    [IsIrreducible (representation ρ)] {T : Mat (ι := ι)}
    (hT : T ∈ tensorSpace ρ ξ) (hne : T ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ T * T.conjTranspose = (r : ℂ) • (1 : Mat (ι := ι)) := by
  obtain ⟨c, hc⟩ := commuting_eq_scalar ρ (T * T.conjTranspose)
    (tensor_gram_commutes ρ ξ hT hne)
  have hp : (T * T.conjTranspose).PosDef := Matrix.PosDef.mul_conjTranspose_self T
    (Matrix.vecMul_injective_iff_isUnit.mpr (tensor_isUnit ρ ξ hT hne))
  have hi : Nonempty ι := by
    by_contra he
    have : IsEmpty ι := not_nonempty_iff.mp he
    exact hne (Subsingleton.elim _ _)
  let i : ι := Classical.choice hi
  have hcpos : 0 < c := by
    have h := hp.diag_pos (i := i)
    simpa [hc] using h
  obtain ⟨hr, him⟩ := Complex.pos_iff.mp hcpos
  refine ⟨c.re, hr, ?_⟩
  have hre : (c.re : ℂ) = c := by apply Complex.ext <;> simp [← him]
  rw [hre]
  exact hc

/-- Every nonzero tensor can be scaled by a positive real number to a unitary
matrix, while remaining in the same tensor-character submodule. -/
theorem tensor_positive_normalization (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    [IsIrreducible (representation ρ)] {T : Mat (ι := ι)}
    (hT : T ∈ tensorSpace ρ ξ) (hne : T ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ (a : ℂ) • T ∈ tensorSpace ρ ξ ∧
      (a : ℂ) • T ∈ Matrix.unitaryGroup ι ℂ := by
  obtain ⟨r, hr, hgram⟩ := tensor_gram_eq_positive_scalar ρ ξ hT hne
  refine ⟨(Real.sqrt r)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hr),
    (tensorSpace ρ ξ).smul_mem _ hT, ?_⟩
  apply Matrix.mem_unitaryGroup_iff.mpr
  have hs : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
  have hn : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have hscale : (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
    simp only [Complex.ofReal_inv, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← hs]
    field_simp
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    smul_mul_smul_comm, hgram, smul_smul, hscale, one_smul]

/-- For an irreducible unitary representation and a fixed character, the
Bell tensor space has dimension at most one. Each nonzero tensor is
invertible, has positive scalar Gram matrix, and is symmetric or
skew-symmetric. The group may be infinite. -/
theorem bell_tensor_rigidity (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    [IsIrreducible (representation ρ)] :
    Module.finrank ℂ (tensorSpace ρ ξ) ≤ 1 ∧
      ∀ T ∈ tensorSpace ρ ξ, T ≠ 0 →
        IsUnit T ∧
        (∃ r : ℝ, 0 < r ∧ T * T.conjTranspose = (r : ℂ) • (1 : Mat (ι := ι))) ∧
        (T.transpose = T ∨ T.transpose = -T) := by
  refine ⟨tensorSpace_finrank_le_one ρ ξ, ?_⟩
  intro T hT hne
  exact ⟨tensor_isUnit ρ ξ hT hne, tensor_gram_eq_positive_scalar ρ ξ hT hne,
    tensor_transpose_eq_or_neg ρ ξ hT hne⟩


/-- Application of the checked form-convention bridge: the covariant form
is the inverse matrix, with the same multiplier and the same sign type. -/
theorem tensor_inverse_covariant (ρ : G →* Matrix.unitaryGroup ι ℂ) (ξ : G →* ℂˣ)
    [IsIrreducible (representation ρ)] {T : Mat (ι := ι)}
    (hT : T ∈ tensorSpace ρ ξ) (hne : T ≠ 0) :
    ∃ U : (Mat (ι := ι))ˣ, (U : Mat (ι := ι)) = T ∧
      (∀ g, FiniteMoment.PreservesBilinearFormUpToScalar
        ((U⁻¹ : (Mat (ι := ι))ˣ) : Mat (ι := ι)) (ρ g).val (ξ g : ℂ)) ∧
      (FiniteMoment.IsSymmetricForm ((U⁻¹ : (Mat (ι := ι))ˣ) : Mat (ι := ι)) ∨
        FiniteMoment.IsSkewSymmetricForm ((U⁻¹ : (Mat (ι := ι))ˣ) : Mat (ι := ι))) := by
  obtain ⟨U, hU⟩ := tensor_isUnit ρ ξ hT hne
  refine ⟨U, hU, ?_, ?_⟩
  · intro g
    refine ⟨(ξ g).ne_zero, ?_⟩
    apply (FormConventionBridge.covariant_iff_tensor_inverse
      (Unitary.toUnits (ρ g)) U⁻¹ (ξ g)).mpr
    simpa only [inv_inv, Unitary.val_toUnits_apply, hU] using hT g
  · rcases tensor_transpose_eq_or_neg ρ ξ hT hne with hs | hs
    · left
      apply FormConventionBridge.symmetric_inverse U
      change (U : Mat (ι := ι)).transpose = (U : Mat (ι := ι))
      simpa only [hU] using hs
    · right
      apply FormConventionBridge.skewSymmetric_inverse U
      change (U : Mat (ι := ι)).transpose = -(U : Mat (ι := ι))
      simpa only [hU] using hs

end
end AdditiveDichotomyRebuild.MultiplicityBellForms
