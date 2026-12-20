import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUWeilLocal
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixed

/-! The involution character of the actual form-fixed operators and the
negative multiplicity of the original unitary transvection. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open FiniteMomentCommutant NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module NativeResidualAlmostSimple
open Matrix CFSG.Blueprint CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

def leftRightOperator (A C : Mat ι) : Module.End ℂ (Mat ι) where
  toFun M := A*M*C
  map_add' M N := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c M := by simp [Matrix.mul_smul,Matrix.smul_mul]

theorem trace_leftRightOperator (A C : Mat ι) :
    LinearMap.trace ℂ (Mat ι) (leftRightOperator A C)=A.trace*C.trace := by
  classical
  let b := Matrix.stdBasis ℂ ι ι
  have hb (M : Mat ι) (i j : ι) : b.repr M (i,j)=M i j := by
    have he := congrArg (fun X : Mat ι => X i j) (b.sum_repr M)
    change (∑ p : ι×ι, (b.repr M p • b p)) i j=M i j at he
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at he
    rw [Finset.sum_eq_single (i,j)] at he
    · simpa [b,Matrix.stdBasis_eq_single] using he
    · rintro ⟨p,q⟩ _ hne
      have hb : (b (p,q)) i j=0 := by
        change (Matrix.stdBasis ℂ ι ι (p,q)) i j=0
        rw [Matrix.stdBasis_eq_single]
        by_cases hp : p=i
        · subst p
          have hq : q≠j := fun h => hne (by simp [h])
          simp [Matrix.single_apply,hq]
        · simp [Matrix.single_apply,hp]
      rw [hb,mul_zero]
    · simp
  have hval (i j : ι) : LinearMap.toMatrix b b (leftRightOperator A C) (i,j) (i,j)=A i i*C j j := by
    rw [LinearMap.toMatrix_apply,hb]
    change (A*(Matrix.stdBasis ℂ ι ι (i,j))*C) i j=_
    rw [Matrix.stdBasis_eq_single,Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · rw [Matrix.mul_single_apply_same,mul_one]
    · intro j' _ hj'
      rw [Matrix.mul_single_apply_of_ne 1 i j i j' hj' A,zero_mul]
    · simp
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  change (∑ p : ι×ι, LinearMap.toMatrix b b (leftRightOperator A C) p p)=_
  rw [Fintype.sum_prod_type]
  simp_rw [hval,←Finset.mul_sum]
  exact (Finset.sum_mul _ _ _).symm

/-- The trace of conjugation on form-fixed traceless matrices at an
involution is the signed square-character formula. -/
theorem trace_formFixedTraceless_involution [Nonempty ι] (u : G→*MatUnit ι)
    (B : MatUnit ι) {s : ℂ} (hs : s^2=1) (hsB : (B:Mat ι).transpose=s•(B:Mat ι))
    (hB : ∀ g, (u g:Mat ι)*(B:Mat ι)*(u g:Mat ι).transpose=(B:Mat ι))
    (g : G) (hg : g^2=1) :
    let σ := (formFixedTracelessSubrep u B hB).toRepresentation
    LinearMap.trace ℂ (formFixedTraceless B) (σ g)=((u g).val.trace^2+s*(Fintype.card ι:ℂ))/2-1 := by
  let W := formFixedTracelessSubrep u B hB
  let C := conjugationRepresentation u g
  let M := u g
  let P := formFixedTracelessProjection B
  let hP := formFixedTracelessProjection_isProj B (formAdjoint_involutive B hs hsB)
  let p : Mat ι→ₗ[ℂ] formFixedTraceless B := P.codRestrict _ hP.map_mem
  let i := (formFixedTraceless B).subtype
  have hMi : M⁻¹=M := by
    apply inv_eq_of_mul_eq_one_right
    change u g*u g=1
    rw [←map_mul,←pow_two,hg,map_one]
  have hMM : (M:Mat ι)*(M:Mat ι)=1 := by
    change ((u g*u g : MatUnit ι) : Mat ι)=1
    rw [←map_mul,←pow_two,hg,map_one,Units.val_one]
  have hMB : (B:Mat ι)*(M:Mat ι).transpose=(M:Mat ι)*(B:Mat ι) := by
    have he := congrArg (fun X : Mat ι => (M:Mat ι)*X) (hB g)
    change (M:Mat ι)*((M:Mat ι)*(B:Mat ι)*(M:Mat ι).transpose)=(M:Mat ι)*(B:Mat ι) at he
    rwa [←Matrix.mul_assoc,←Matrix.mul_assoc,hMM,Matrix.one_mul] at he
  have hMBsym : ((M*B:MatUnit ι):Mat ι).transpose=s•((M*B:MatUnit ι):Mat ι) := by
    simp only [Units.val_mul,Matrix.transpose_mul,hsB,Matrix.smul_mul,hMB]
  have hC : C=leftRightOperator (M:Mat ι) (M:Mat ι) := by
    apply LinearMap.ext
    intro X
    change (M:Mat ι)*X*(↑M⁻¹:Mat ι)=(M:Mat ι)*X*(M:Mat ι)
    rw [hMi]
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
    rw [formTraceScalar_apply,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,←Units.val_mul,
      mul_inv_cancel,Units.val_one]
  have hScalarTrace : LinearMap.trace ℂ (Mat ι) (formTraceScalar (ι:=ι))=1 := by
    rw [formTraceScalar,LinearMap.trace_smulRight]
    change (Fintype.card ι:ℂ)⁻¹*(1:Mat ι).trace=1
    rw [Matrix.trace_one,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hCompression : p.comp (C.comp i)=W.toRepresentation g := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change P (C X.val)=C X.val
    exact hP.map_id _ (W.apply_mem_toSubmodule g X.property)
  change LinearMap.trace ℂ (formFixedTraceless B) (W.toRepresentation g)=_
  rw [←hCompression,←LinearMap.trace_comp_comm' p (C.comp i)]
  change LinearMap.trace ℂ (Mat ι) (C*P)=_
  change LinearMap.trace ℂ (Mat ι) (C*((2:ℂ)⁻¹•(1+formAdjoint B)-formTraceScalar))=_
  rw [mul_sub,mul_smul_comm,mul_add,mul_one,hAdj,hScalar,map_sub,map_smul,map_add,hScalarTrace,
    linearTrace_formAdjoint _ hs hMBsym,hC,trace_leftRightOperator,pow_two]
  ring

variable [Fintype G]

/-- The actual nonlinear extraspecial degree divides the nonzero
negative multiplicity, with no fourth moment hypothesis. -/
theorem psu_two_radical_negative_multiplicity
    (ρ : G→*Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {F : Type} [Field F] {r ε : ℕ}
    (h : UnitaryFieldData 2 1 F) (hn : 8≤2*r+ε) (hK : LieModel K .PSU (2*r+ε) 2 1)
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (L : UnitaryLines h r ε)
    (t : socleLift A) (ht : t^2=1)
    (htL : u (socleLiftProjection A t)=hypProjectiveLineTransvection h (by omega) L) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card ι ∧ 2 ^ (2*r+ε-2) ∣ m ∧
      (ρ t.val).val.trace=(Fintype.card ι:ℂ)-2*(m:ℂ) := by
  classical
  let f := socleLiftProjection A
  obtain ⟨P,_,_,hP,hCard,z,a,hz₂,ha,hmatch⟩ := hypProjectiveLine_radical h (by omega) L
  let a₀ := u.symm.toMonoidHom.comp a
  have hc := socleLiftProjection_kernel_coprime_psu_two A e hn hK
  obtain ⟨b,hb,hf⟩ := exists_injective_lift_of_odd_kernel hP.1 f
    (socleLiftProjection_surjective A) hc a₀ (u.symm.injective.comp ha)
  have hfz : f (b z.val)=f t := by
    change (f.comp b) z.val=_
    rw [hf]
    change u.symm (a z.val)=_
    rw [hmatch,←htL,MulEquiv.symm_apply_apply]
  have hb₂ : (b z.val)^2=1 := by rw [←map_pow,hz₂,map_one]
  have hbt := involution_preimage_unique_of_central_odd_kernel f
    (socleLiftProjection_ker_central A) hc hb₂ ht hfz
  let σ := (MultiplicityBellForms.representation ρ).comp ((socleLift A).subtype.comp b)
  have hi : Function.Injective σ := by
    intro x y he
    apply hb
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective he
  have hz₁ : z.val≠1 := by
    intro he
    rw [he,map_one] at hmatch
    exact hypProjectiveLineTransvection_ne_one h (by omega) L hmatch.symm
  have hnt : σ z.val≠1 := fun he => hz₁ (hi (he.trans σ.map_one.symm))
  have hσ₂ : (σ z.val)^2=1 := by rw [←map_pow,hz₂,map_one]
  let W := extraspecialNegativeSpace σ z
  have hzNeg : W.toRepresentation z.val= -1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change σ z.val v.val= -v.val
    simpa only [neg_one_smul] using Module.End.mem_eigenspace_iff.mp v.property
  obtain ⟨v,hv⟩ : ∃ v, σ z.val v≠v := by
    by_contra! he
    exact hnt (LinearMap.ext (by simpa only [Module.End.one_apply] using he))
  have hvW : σ z.val v-v∈W.toSubmodule := by
    apply Module.End.mem_eigenspace_iff.mpr
    have hσv := LinearMap.congr_fun hσ₂ v
    change σ z.val (σ z.val v)=v at hσv
    rw [map_sub,hσv,neg_one_smul,neg_sub]
  letI : Nontrivial W.toSubmodule := ⟨⟨⟨_,hvW⟩,0,fun he => hv (sub_eq_zero.mp (congrArg Subtype.val he))⟩⟩
  have htr := trace_sub_twice_finrank_negative hσ₂
  change LinearMap.trace ℂ (ι→ℂ) (Matrix.toLin' (ρ (b z.val).val).val)=
    (finrank ℂ (ι→ℂ):ℂ)-2*(finrank ℂ W.toSubmodule:ℂ) at htr
  rw [Matrix.trace_toLin'_eq,hbt,Module.finrank_fintype_fun_eq_card] at htr
  refine ⟨finrank ℂ W.toSubmodule,Module.finrank_pos,?_,extraspecial_two_degree_dvd_of_center_neg hP hCard
    W.toRepresentation z hzNeg,htr⟩
  simpa only [Module.finrank_fintype_fun_eq_card] using (Submodule.finrank_le W.toSubmodule)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
