import AdditiveDichotomyRebuild.NativeMatrixFormFixedGram
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUFormCharacters

/-! Sandwiching by a self-adjoint operator acts on the same fixed space.
At an involution its character is determined by the original matrix trace. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Matrix NativeExtraspecialOperatorBasis
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sandwich action on the original form-fixed subspace. -/
def formFixedSandwich (B : MatUnit ι) (T : formFixedMatrices B) : Module.End ℂ (formFixedMatrices B) :=
  ((leftRightOperator T.val T.val).comp (formFixedMatrices B).subtype).codRestrict _ (by
    intro M
    apply (mem_formFixedMatrices B _).mpr
    change formAdjoint B (T.val*M.val*T.val)=T.val*M.val*T.val
    rw [formAdjoint_mul_rev,formAdjoint_mul_rev,(mem_formFixedMatrices B _).mp T.property,
      (mem_formFixedMatrices B _).mp M.property,Matrix.mul_assoc])

/-- The signed trace-square formula holds on the full fixed space. -/
theorem formFixedSandwich_involution_trace (B : MatUnit ι) {s : ℂ} (hs : s^2=1)
    (hsB : (B:Mat ι).transpose=s•(B:Mat ι)) (T : formFixedMatrices B) (hT : T.val^2=1) :
    LinearMap.trace ℂ (formFixedMatrices B) (formFixedSandwich B T)=
      (T.val.trace^2+s*(Fintype.card ι:ℂ))/2 := by
  have hTT : T.val*T.val=1 := by simpa only [pow_two] using hT
  let U : MatUnit ι := ⟨T.val,T.val,hTT,hTT⟩
  let C := leftRightOperator T.val T.val
  let P : Module.End ℂ (Mat ι) := (1/2:ℂ)•(1+formAdjoint B)
  have hP : LinearMap.IsProj (formFixedMatrices B) P :=
    formFixed_average_isProj B (formAdjoint_involutive B hs hsB)
  let p := P.codRestrict _ hP.map_mem
  let i := (formFixedMatrices B).subtype
  have hCI : C*formAdjoint B=formAdjoint (U*B) := by
    apply LinearMap.ext
    intro M
    change T.val*((B:Mat ι)*M.transpose*(↑B⁻¹:Mat ι))*T.val=
      ((U*B:MatUnit ι):Mat ι)*M.transpose*(↑(U*B)⁻¹:Mat ι)
    simp only [_root_.mul_inv_rev,Units.val_mul,Matrix.mul_assoc,U,Units.inv_mk]
  have hTB : (B:Mat ι)*T.val.transpose=T.val*(B:Mat ι) := by
    have h := congrArg (fun M : Mat ι => M*(B:Mat ι)) ((mem_formFixedMatrices B _).mp T.property)
    change ((B:Mat ι)*T.val.transpose*(↑B⁻¹:Mat ι))*(B:Mat ι)=T.val*(B:Mat ι) at h
    rwa [Matrix.mul_assoc _ (↑B⁻¹:Mat ι) (B:Mat ι),Units.inv_mul,Matrix.mul_one] at h
  have hUB : ((U*B:MatUnit ι):Mat ι).transpose=s•((U*B:MatUnit ι):Mat ι) := by
    simp only [Units.val_mul,Matrix.transpose_mul,hsB,Matrix.smul_mul,U,hTB]
  have hSame : p.comp (C.comp i)=formFixedSandwich B T := by
    apply LinearMap.ext
    intro M
    apply Subtype.ext
    change P (C M.val)=C M.val
    exact hP.map_id _ (formFixedSandwich B T M).property
  rw [←hSame,←LinearMap.trace_comp_comm' p (C.comp i)]
  change LinearMap.trace ℂ (Mat ι) (C*P)=_
  change LinearMap.trace ℂ (Mat ι) (C*((1/2:ℂ)•(1+formAdjoint B)))=_
  rw [mul_smul_comm,mul_add,mul_one,hCI,map_smul,map_add,
    linearTrace_formAdjoint _ hs hUB,show C=leftRightOperator T.val T.val from rfl,trace_leftRightOperator]
  ring

/-- A product of three commuting form-fixed operators is still fixed. -/
def formFixedCommutingTriple (B : MatUnit ι) (R S T : formFixedMatrices B)
    (hRS : Commute R.val S.val) (hRT : Commute R.val T.val) (hST : Commute S.val T.val) : formFixedMatrices B :=
  ⟨R.val*S.val*T.val,(mem_formFixedMatrices B _).mpr (by
    rw [formAdjoint_mul_rev,formAdjoint_mul_rev,(mem_formFixedMatrices B _).mp R.property,
      (mem_formFixedMatrices B _).mp S.property,(mem_formFixedMatrices B _).mp T.property]
    rw [←Matrix.mul_assoc,←hST.eq,Matrix.mul_assoc,hRT.symm.eq,←Matrix.mul_assoc,hRS.symm.eq])⟩

/-- Sandwiching by a commuting triple is the product of its sandwich actions. -/
theorem formFixedSandwich_commutingTriple (B : MatUnit ι) (R S T : formFixedMatrices B)
    (hRS : Commute R.val S.val) (hRT : Commute R.val T.val) (hST : Commute S.val T.val) :
    formFixedSandwich B (formFixedCommutingTriple B R S T hRS hRT hST)=
      formFixedSandwich B R*formFixedSandwich B S*formFixedSandwich B T := by
  have he : T.val*S.val*R.val=R.val*S.val*T.val := by
    rw [←hST.eq,Matrix.mul_assoc,hRT.symm.eq,←Matrix.mul_assoc,hRS.symm.eq]
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  change (R.val*S.val*T.val)*X.val*(R.val*S.val*T.val)=
    R.val*(S.val*(T.val*X.val*T.val)*S.val)*R.val
  calc
    _ = (R.val*S.val*T.val)*X.val*(T.val*S.val*R.val) := by rw [he]
    _ = _ := by simp only [Matrix.mul_assoc]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
