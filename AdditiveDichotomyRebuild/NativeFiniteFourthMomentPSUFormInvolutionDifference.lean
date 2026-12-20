import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUFormCharacters
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormAntiFixed

/-! At an involution the difference of the two original form traces is rigid. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives Representation Module Matrix
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The form-fixed trace minus the form-antifixed trace at a literal
involution equals the signed degree minus the scalar line. -/
theorem form_trace_difference_at_involution (u : G →* MatUnit ι) (B : MatUnit ι)
    {s : ℂ} (hs : s^2=1) (hsB : (B:Mat ι).transpose=s • (B:Mat ι))
    (hB : ∀ g, (u g:Mat ι)*(B:Mat ι)*(u g:Mat ι).transpose=(B:Mat ι))
    (g : G) (hg : g^2=1) :
    LinearMap.trace ℂ _ ((formFixedTracelessSubrep u B hB).toRepresentation g)-
        LinearMap.trace ℂ _ ((formAntiFixedSubrep u B hB).toRepresentation g)+1 =
      s*(Fintype.card ι : ℂ) := by
  let C : Module.End ℂ (Mat ι) := conjugationRepresentation u g
  let M := u g
  let P := formFixedTracelessProjection B
  let Q : Module.End ℂ (Mat ι) := (2:ℂ)⁻¹ • (LinearMap.id-formAdjoint B)
  have hI := formAdjoint_involutive B hs hsB
  have hP := formFixedTracelessProjection_isProj B hI
  have hQ : LinearMap.IsProj (formAntiFixed B) Q := by
    have h (X : Mat ι) : Q X=(2:ℂ)⁻¹ • (X-formAdjoint B X) := rfl
    refine ⟨fun X => (mem_formAntiFixed _ _).mpr ?_,fun X hx => ?_⟩
    · rw [h,map_smul,map_sub,hI X,← smul_neg,neg_sub]
    · rw [h,(mem_formAntiFixed _ _).mp hx,sub_neg_eq_add,← two_smul ℂ X,smul_smul]
      norm_num
  have hTraceCompression (W : Subrepresentation (conjugationRepresentation u))
      (T : Module.End ℂ (Mat ι)) (hT : LinearMap.IsProj W.toSubmodule T) :
      LinearMap.trace ℂ _ (W.toRepresentation g)=LinearMap.trace ℂ _ (C*T) := by
    let p := T.codRestrict W.toSubmodule hT.map_mem
    let i := W.toSubmodule.subtype
    have hComp : p.comp (C.comp i)=W.toRepresentation g := by
      apply LinearMap.ext
      intro X
      apply Subtype.ext
      change T (C X.val)=C X.val
      exact hT.map_id _ (W.apply_mem_toSubmodule g X.property)
    rw [← hComp,← LinearMap.trace_comp_comm' p (C.comp i)]
    rfl
  rw [hTraceCompression _ P hP,hTraceCompression _ Q hQ,← map_sub,← mul_sub]
  have hPQ : P-Q=formAdjoint B-formTraceScalar := by
    apply LinearMap.ext
    intro X
    change ((2:ℂ)⁻¹ • (X+formAdjoint B X)-formTraceScalar X) -
      (2:ℂ)⁻¹ • (X-formAdjoint B X) = formAdjoint B X-formTraceScalar X
    module
  rw [hPQ,mul_sub,map_sub]
  have hMi : M⁻¹=M := by
    apply inv_eq_of_mul_eq_one_right
    change u g*u g=1
    rw [← map_mul,← pow_two,hg,map_one]
  have hMM : (M:Mat ι)*(M:Mat ι)=1 := by
    simpa only [hMi] using Units.mul_inv M
  have hMB : (B:Mat ι)*(M:Mat ι).transpose=(M:Mat ι)*(B:Mat ι) := by
    have he := congrArg (fun X : Mat ι => (M:Mat ι)*X) (hB g)
    change (M:Mat ι)*((M:Mat ι)*(B:Mat ι)*(M:Mat ι).transpose)=(M:Mat ι)*(B:Mat ι) at he
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,hMM,Matrix.one_mul] at he
  have hMBsym : ((M*B:MatUnit ι):Mat ι).transpose=s • ((M*B:MatUnit ι):Mat ι) := by
    simp only [Units.val_mul,Matrix.transpose_mul,hsB,Matrix.smul_mul,hMB]
  have hAdj : C*formAdjoint B=formAdjoint (M*B) := by
    apply LinearMap.ext
    intro X
    change (M:Mat ι)*((B:Mat ι)*X.transpose*(↑B⁻¹:Mat ι))*(↑M⁻¹:Mat ι)=
      ((M*B:MatUnit ι):Mat ι)*X.transpose*(↑(M*B)⁻¹:Mat ι)
    simp only [_root_.mul_inv_rev,Units.val_mul,Matrix.mul_assoc]
  have hScalar : C*formTraceScalar=formTraceScalar := by
    apply LinearMap.ext
    intro X
    change (M:Mat ι)*formTraceScalar X*(↑M⁻¹:Mat ι)=formTraceScalar X
    rw [formTraceScalar_apply,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← Units.val_mul,
      mul_inv_cancel,Units.val_one]
  have hScalarTrace : LinearMap.trace ℂ (Mat ι) (formTraceScalar (ι:=ι))=1 := by
    rw [formTraceScalar,LinearMap.trace_smulRight]
    change (Fintype.card ι:ℂ)⁻¹*(1:Mat ι).trace=1
    rw [Matrix.trace_one,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [hAdj,hScalar,hScalarTrace,linearTrace_formAdjoint _ hs hMBsym,sub_add_cancel]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
