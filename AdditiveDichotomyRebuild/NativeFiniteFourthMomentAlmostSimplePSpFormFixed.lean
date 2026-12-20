import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormAdjoint
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! The dimension of the trace-zero fixed space of the actual form
adjoint follows from its trace on the matrix units. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open FiniteMomentCommutant NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

private def transposeMap : Module.End ℂ (Mat ι) where
  toFun M := M.transpose
  map_add' := Matrix.transpose_add
  map_smul' := Matrix.transpose_smul

private theorem linearTrace_transposeMap :
    LinearMap.trace ℂ (Mat ι) transposeMap = Fintype.card ι := by
  classical
  let b := Matrix.stdBasis ℂ ι ι
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  have h (x : ι × ι) : LinearMap.toMatrix b b transposeMap x x =
      if x.1 = x.2 then 1 else 0 := by
    rcases x with ⟨i,j⟩
    have hT : transposeMap (b (i,j)) = b (j,i) := by
      simp only [b, Matrix.stdBasis_eq_single, transposeMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.transpose_single]
    rw [LinearMap.toMatrix_apply, hT, Basis.repr_self]
    by_cases he : i = j
    · subst j
      simp
    · simp [he, Ne.symm he, Prod.ext_iff]
  simp only [Matrix.trace, Matrix.diag, h, Fintype.sum_prod_type]
  simp

theorem linearTrace_formAdjoint (B : MatUnit ι) {s : ℂ} (hs : s ^ 2 = 1)
    (hB : (B : Mat ι).transpose = s • (B : Mat ι)) :
    LinearMap.trace ℂ (Mat ι) (formAdjoint B) = s * Fintype.card ι := by
  let e := B.mulRightLinearEquiv ℂ
  have hconj : e.conj (formAdjoint B) = s • (transposeMap (ι := ι)) := by
    apply LinearMap.ext
    intro M
    rw [LinearEquiv.conj_apply_apply]
    change ((B : Mat ι) * (M * (↑B⁻¹ : Mat ι)).transpose * (↑B⁻¹ : Mat ι)) *
        (B : Mat ι) = s • M.transpose
    rw [mul_assoc, show (↑B⁻¹ : Mat ι) * (B : Mat ι) = 1 from B.inv_val, Matrix.mul_one]
    have hx : (B : Mat ι) * (↑B⁻¹ : Mat ι).transpose = s • (1 : Mat ι) := by
      have h0 : s • ((B : Mat ι) * (↑B⁻¹ : Mat ι).transpose) = 1 := by
        have h := congrArg Matrix.transpose (show (↑B⁻¹ : Mat ι) * (B : Mat ι) = 1 from B.inv_val)
        simpa only [Matrix.transpose_mul, hB, Matrix.smul_mul, Matrix.transpose_one] using h
      have h := congrArg (s • ·) h0
      rwa [smul_smul, ← pow_two, hs, one_smul] at h
    rw [Matrix.transpose_mul, ← mul_assoc, hx, Matrix.smul_mul, Matrix.one_mul]
  rw [← LinearMap.trace_conj' _ e, hconj, map_smul, linearTrace_transposeMap, smul_eq_mul]

/-- Ordinary traceless matrices fixed by the original tensor's adjoint. -/
def formFixedTraceless (B : MatUnit ι) : Submodule ℂ (Mat ι) :=
  (traceMap (ι := ι)).ker ⊓ (formAdjoint B - LinearMap.id).ker

@[simp]
theorem mem_formFixedTraceless (B : MatUnit ι) (M : Mat ι) :
    M ∈ formFixedTraceless B ↔ Matrix.trace M = 0 ∧ formAdjoint B M = M := by
  change Matrix.trace M = 0 ∧ formAdjoint B M - M = 0 ↔ _
  rw [sub_eq_zero]

/-- Literal conjugation acts on the trace-zero fixed space. -/
def formFixedTracelessSubrep (u : G →* MatUnit ι) (B : MatUnit ι)
    (hB : ∀ g, (u g : Mat ι) * (B : Mat ι) * (u g : Mat ι).transpose = (B : Mat ι)) :
    Subrepresentation (conjugationRepresentation u) :=
  ⟨formFixedTraceless B, by
    intro g M hM
    obtain ⟨htr,hfix⟩ := (mem_formFixedTraceless B M).mp hM
    exact (mem_formFixedTraceless B _).mpr
      ⟨(Matrix.trace_units_conj (u g) M).trans htr,
        by rw [formAdjoint_conjugation u B hB, hfix]⟩⟩

/-- Projection onto the scalar endomorphisms by normalized trace. -/
def formTraceScalar : Module.End ℂ (Mat ι) :=
  (((Fintype.card ι : ℂ)⁻¹) • traceMap).smulRight (1 : Mat ι)

theorem formTraceScalar_apply (M : Mat ι) :
    formTraceScalar M = ((Fintype.card ι : ℂ)⁻¹ * Matrix.trace M) • (1 : Mat ι) := rfl

theorem formTraceScalar_one [Nonempty ι] : formTraceScalar (1 : Mat ι) = 1 := by
  rw [formTraceScalar_apply, Matrix.trace_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

private theorem trace_formTraceScalar [Nonempty ι] (M : Mat ι) :
    Matrix.trace (formTraceScalar M) = Matrix.trace M := by
  rw [formTraceScalar_apply, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    mul_comm ((Fintype.card ι : ℂ)⁻¹), mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]

/-- Orthogonal-sign average of the identity and the adjoint, minus
the scalar trace component. -/
def formFixedTracelessProjection (B : MatUnit ι) : Module.End ℂ (Mat ι) :=
  (2 : ℂ)⁻¹ • (LinearMap.id + formAdjoint B) - formTraceScalar

theorem formFixedTracelessProjection_isProj [Nonempty ι] (B : MatUnit ι)
    (hi : Function.Involutive (formAdjoint B)) :
    LinearMap.IsProj (formFixedTraceless B) (formFixedTracelessProjection B) := by
  have h (M : Mat ι) :
      formFixedTracelessProjection B M = (2 : ℂ)⁻¹ • (M + formAdjoint B M) - formTraceScalar M := rfl
  refine ⟨fun M => (mem_formFixedTraceless _ _).mpr ⟨?_,?_⟩, fun M hm => ?_⟩
  · rw [h, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, formAdjoint_trace,
      trace_formTraceScalar, smul_eq_mul]
    ring
  · rw [h, map_sub, map_smul, map_add, hi M, add_comm (formAdjoint B M)]
    congr 1
    rw [formTraceScalar_apply, map_smul, formAdjoint_one]
  · obtain ⟨htr,hfix⟩ := (mem_formFixedTraceless _ _).mp hm
    rw [h, formTraceScalar_apply, htr, hfix, mul_zero, zero_smul, sub_zero,
      ← two_smul ℂ M, smul_smul]
    norm_num

/-- Exact dimension of the trace-zero fixed space for either form sign.
The equality is in ℂ so it can be used directly in point traces. -/
theorem finrank_formFixedTraceless [Nonempty ι] (B : MatUnit ι)
    {s : ℂ} (hs : s ^ 2 = 1) (hB : (B : Mat ι).transpose = s • (B : Mat ι)) :
    (finrank ℂ (formFixedTraceless B) : ℂ) =
      (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + s) / 2 - 1 := by
  have hp := (formFixedTracelessProjection_isProj B (formAdjoint_involutive B hs hB)).trace
  have hT : LinearMap.trace ℂ (Mat ι) formTraceScalar = 1 := by
    unfold formTraceScalar
    rw [LinearMap.trace_smulRight]
    change (Fintype.card ι : ℂ)⁻¹ * Matrix.trace (1 : Mat ι) = 1
    rw [Matrix.trace_one, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hfin : (finrank ℂ (Mat ι) : ℂ) = (Fintype.card ι : ℂ) ^ 2 := by
    rw [finrank_matrix, finrank_self, mul_one, Nat.cast_mul, pow_two]
  rw [← hp, formFixedTracelessProjection, map_sub, map_smul, map_add, LinearMap.trace_id,
    hfin, linearTrace_formAdjoint B hs hB, hT, smul_eq_mul]
  ring

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
