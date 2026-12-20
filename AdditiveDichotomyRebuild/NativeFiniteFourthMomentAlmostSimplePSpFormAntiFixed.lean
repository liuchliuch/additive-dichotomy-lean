import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixedIrreducible

/-! The other actual conjugation constituent at moment three, consisting
of the matrices negated by the adjoint. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open FiniteMomentCommutant NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- The negative eigenspace of the actual invariant-form adjoint. -/
def formAntiFixed (B : MatUnit ι) : Submodule ℂ (Mat ι) :=
  (formAdjoint B + LinearMap.id).ker

@[simp] theorem mem_formAntiFixed (B : MatUnit ι) (M : Mat ι) :
    M ∈ formAntiFixed B ↔ formAdjoint B M = -M := by
  change formAdjoint B M + M = 0 ↔ _
  exact eq_neg_iff_add_eq_zero.symm

def formAntiFixedSubrep (u : G →* MatUnit ι) (B : MatUnit ι)
    (hB : ∀ g, (u g : Mat ι) * (B : Mat ι) * (u g : Mat ι).transpose = (B : Mat ι)) :
    Subrepresentation (conjugationRepresentation u) :=
  ⟨formAntiFixed B, by
    intro g M hM
    apply (mem_formAntiFixed _ _).mpr
    rw [formAdjoint_conjugation u B hB, (mem_formAntiFixed _ _).mp hM, map_neg]⟩

private def formAntiFixedProjection (B : MatUnit ι) : Module.End ℂ (Mat ι) :=
  (2 : ℂ)⁻¹ • (LinearMap.id - formAdjoint B)

private theorem formAntiFixedProjection_isProj (B : MatUnit ι)
    (hi : Function.Involutive (formAdjoint B)) :
    LinearMap.IsProj (formAntiFixed B) (formAntiFixedProjection B) := by
  have h (M : Mat ι) : formAntiFixedProjection B M = (2 : ℂ)⁻¹ •
      (M - formAdjoint B M) := rfl
  refine ⟨fun M => (mem_formAntiFixed _ _).mpr ?_, fun M hm => ?_⟩
  · rw [h, map_smul, map_sub, hi M, ← smul_neg, neg_sub]
  · rw [h, (mem_formAntiFixed _ _).mp hm, sub_neg_eq_add, ← two_smul ℂ M, smul_smul]
    norm_num

/-- The negative constituent has dimension (d(d-s)/2). -/
theorem finrank_formAntiFixed (B : MatUnit ι)
    {s : ℂ} (hs : s ^ 2 = 1) (hB : (B : Mat ι).transpose = s • (B : Mat ι)) :
    (finrank ℂ (formAntiFixed B) : ℂ) =
      (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) - s) / 2 := by
  have hp := (formAntiFixedProjection_isProj B (formAdjoint_involutive B hs hB)).trace
  have hfin : (finrank ℂ (Mat ι) : ℂ) = (Fintype.card ι : ℂ) ^ 2 := by
    rw [finrank_matrix, finrank_self, mul_one, Nat.cast_mul, pow_two]
  rw [← hp, formAntiFixedProjection, map_smul, map_sub, LinearMap.trace_id,
    hfin, linearTrace_formAdjoint B hs hB, smul_eq_mul]
  ring

/-- The actual negative form-adjoint constituent is irreducible at moment three. -/
theorem formAntiFixed_irreducible_of_moment_three [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (B : MatUnit ι) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (hsB : (B : Mat ι).transpose = s • (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    IsIrreducible (formAntiFixedSubrep (matrixUnitHom ρ) B hB).toRepresentation := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let u := matrixUnitHom ρ
  let W := formAntiFixedSubrep u B hB
  have hdim : 0 < finrank ℂ W.toSubmodule := by
    have hf := finrank_formAntiFixed B hs2 hsB
    change 0 < finrank ℂ (formAntiFixed B)
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at hf
    have h0 : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) - s) = 0 := by
      linear_combination -2 * hf
    have he := (mul_eq_zero.mp hmul).resolve_left h0
    have h := sub_eq_zero.mp he
    rcases hs with rfl | rfl
    · have he : Fintype.card ι = 1 := by exact_mod_cast h
      omega
    · have he : (Fintype.card ι : ℤ) = -1 := by exact_mod_cast h
      omega
  have : Nontrivial W.toSubmodule := Module.finrank_pos_iff.mp hdim
  let P := formAntiFixedProjection B
  have hθ : formAdjoint B ∈ commutant (conjugationRepresentation u) := by
    rw [mem_commutant_iff]
    intro g
    exact LinearMap.ext (formAdjoint_conjugation u B hB g)
  have hI : (LinearMap.id : Module.End ℂ (Mat ι)) ∈ commutant (conjugationRepresentation u) := by
    rw [mem_commutant_iff]
    simp
  have hP : P ∈ commutant (conjugationRepresentation u) :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hI hθ)
  refine isIrreducible_of_form_commutant_eq_span B
    (moment_three_form_commutant_eq_span ρ hd B hs hsB hB hm) W P
    (formAntiFixedProjection_isProj B (formAdjoint_involutive B hs2 hsB)) hP (-1) ?_ ?_
  · intro v
    rw [neg_one_smul]
    exact (mem_formAntiFixed _ _).mp v.property
  · intro v
    have hv := formAdjoint_trace B v.val
    rw [(mem_formAntiFixed _ _).mp v.property, Matrix.trace_neg] at hv
    have h0 : Matrix.trace v.val = 0 := by linear_combination (-1/2) * hv
    rw [formTraceScalar_apply, h0, mul_zero, zero_smul]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
