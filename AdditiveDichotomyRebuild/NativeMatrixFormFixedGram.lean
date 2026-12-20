import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixed
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryRootGramIsometry

/-! The trace form on the actual self-adjoint matrices is nondegenerate.
It therefore reconstructs a linear comparison directly from root Grams. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix Module NativeExtraspecialOperatorBasis
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- All self-adjoint operators for the literal transported bilinear form. -/
def formFixedMatrices (B : MatUnit ι) : Submodule ℂ (Mat ι) :=
  (formAdjoint B-LinearMap.id).ker

@[simp] theorem mem_formFixedMatrices (B : MatUnit ι) (M : Mat ι) :
    M ∈ formFixedMatrices B ↔ formAdjoint B M=M := by
  change formAdjoint B M-M=0 ↔ _
  exact sub_eq_zero

/-- The identity belongs to every form-fixed subspace. -/
def formFixedOne (B : MatUnit ι) : formFixedMatrices B :=
  ⟨1,(mem_formFixedMatrices B _).mpr (formAdjoint_one B)⟩

/-- The literal form-adjoint reverses products. -/
theorem formAdjoint_mul_rev (B : MatUnit ι) (M N : Mat ι) :
    formAdjoint B (M*N)=formAdjoint B N*formAdjoint B M := by
  simp only [formAdjoint_apply,Matrix.transpose_mul]
  symm
  calc
    _ = (B:Mat ι)*N.transpose*((↑B⁻¹:Mat ι)*(B:Mat ι))*M.transpose*(↑B⁻¹:Mat ι) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [Units.inv_mul,Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Jordan products stay in the space of form-self-adjoint operators. -/
def formFixedJordan (B : MatUnit ι) (M N : formFixedMatrices B) : formFixedMatrices B :=
  ⟨M.val*N.val+N.val*M.val,(mem_formFixedMatrices B _).mpr (by
    rw [map_add,formAdjoint_mul_rev,formAdjoint_mul_rev,
      (mem_formFixedMatrices B _).mp M.property,(mem_formFixedMatrices B _).mp N.property,add_comm])⟩

/-- The trace pairing restricted to the form-fixed subspace is nondegenerate. -/
theorem formFixed_trace_separates (B : MatUnit ι)
    (hi : Function.Involutive (formAdjoint B)) (M : formFixedMatrices B)
    (h : ∀ N : formFixedMatrices B, (M.val*N.val).trace=0) : M=0 := by
  apply Subtype.ext
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro N
  have hN : N+formAdjoint B N∈formFixedMatrices B := by
    rw [mem_formFixedMatrices,map_add,hi,add_comm]
  have hV : (M.val*(N+formAdjoint B N)).trace=0 := h ⟨_,hN⟩
  have hA : (M.val*formAdjoint B N).trace=(M.val*N).trace := by
    calc
      _ = (formAdjoint B (M.val*formAdjoint B N)).trace := (formAdjoint_trace B _).symm
      _ = (N*M.val).trace := by rw [formAdjoint_mul_rev,hi,(mem_formFixedMatrices B _).mp M.property]
      _ = _ := Matrix.trace_mul_comm _ _
  rw [Matrix.mul_add,Matrix.trace_add,hA] at hV
  simp only [Submodule.coe_zero,Matrix.zero_mul,Matrix.trace_zero]
  linear_combination hV/2

/-- Averaging the identity and form adjoint projects onto the fixed matrices. -/
theorem formFixed_average_isProj (B : MatUnit ι) (hI : Function.Involutive (formAdjoint B)) :
    LinearMap.IsProj (formFixedMatrices B) ((1/2:ℂ)•(1+formAdjoint B)) := by
  refine ⟨?_,?_⟩
  · intro M
    rw [mem_formFixedMatrices]
    change formAdjoint B ((1/2:ℂ)•(M+formAdjoint B M))=_
    rw [map_smul,map_add,hI,add_comm]
    rfl
  · intro M hM
    change (1/2:ℂ)•(M+formAdjoint B M)=M
    rw [(mem_formFixedMatrices B _).mp hM,←two_smul ℂ M,smul_smul]
    norm_num

/-- The dimension of the full form-fixed space includes the scalars. -/
theorem finrank_formFixedMatrices (B : MatUnit ι) {s : ℂ} (hs : s^2=1)
    (hB : (B:Mat ι).transpose=s•(B:Mat ι)) :
    (finrank ℂ (formFixedMatrices B):ℂ)=(Fintype.card ι:ℂ)*((Fintype.card ι:ℂ)+s)/2 := by
  have hP := formFixed_average_isProj B (formAdjoint_involutive B hs hB)
  have hDim : (finrank ℂ (Mat ι):ℂ)=(Fintype.card ι:ℂ)^2 := by
    rw [finrank_matrix,finrank_self,mul_one,Nat.cast_mul,pow_two]
  rw [←hP.trace]
  change LinearMap.trace ℂ (Mat ι) ((1/2:ℂ)•(1+formAdjoint B))=_
  rw [map_smul,map_add,LinearMap.trace_one,hDim,linearTrace_formAdjoint B hs hB,smul_eq_mul]
  ring

variable [Fintype X]

private def fixedSynthesis (B : MatUnit ι) (R : X→formFixedMatrices B) : (X→ℂ)→ₗ[ℂ]formFixedMatrices B :=
  ∑ x : X,(LinearMap.proj x).smulRight (R x)

private theorem fixedSynthesis_apply (B : MatUnit ι) (R : X→formFixedMatrices B) (v : X→ℂ) :
    fixedSynthesis B R v=∑ x,v x • R x := by simp [fixedSynthesis,LinearMap.sum_apply]

private theorem fixedSynthesis_surj (B : MatUnit ι) (R : X→formFixedMatrices B)
    (hR : Submodule.span ℂ (Set.range R)=⊤) : Function.Surjective (fixedSynthesis B R) := by
  classical
  apply LinearMap.range_eq_top.mp
  refine top_unique (hR ▸ Submodule.span_le.mpr ?_)
  rintro _ ⟨x,rfl⟩
  exact ⟨Pi.single x 1,by simp [fixedSynthesis_apply,Pi.single_apply]⟩

private theorem fixed_trace_span (B : MatUnit ι) (hB : Function.Involutive (formAdjoint B))
    (R : X→formFixedMatrices B) (hR : Submodule.span ℂ (Set.range R)=⊤) (Q : formFixedMatrices B)
    (hQ : ∀ x, (Q.val*(R x).val).trace=0) : Q=0 := by
  apply formFixed_trace_separates B hB Q
  intro N
  obtain ⟨v,rfl⟩ := fixedSynthesis_surj B R hR N
  rw [fixedSynthesis_apply]
  simp only [Submodule.coe_sum,Submodule.coe_smul,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,
    Matrix.trace_smul,hQ,smul_zero,Finset.sum_const_zero]

/-- The fixed-matrix comparison is determined by the labeled Gram and
only needs a spanning assumption on the given source. -/
theorem formFixed_gram_trace_isometry (B : MatUnit ι) (C : MatUnit κ)
    (hB : Function.Involutive (formAdjoint B)) (hC : Function.Involutive (formAdjoint C))
    (R : X→formFixedMatrices B) (S : X→formFixedMatrices C)
    (hR : Submodule.span ℂ (Set.range R)=⊤)
    (hd : finrank ℂ (formFixedMatrices B)=finrank ℂ (formFixedMatrices C))
    (hGram : ∀ x y, ((R x).val*(R y).val).trace=((S x).val*(S y).val).trace) :
    ∃ Φ : formFixedMatrices B ≃ₗ[ℂ] formFixedMatrices C,
      (∀ x, Φ (R x)=S x) ∧ ∀ M N, ((Φ M).val*(Φ N).val).trace=(M.val*N.val).trace := by
  classical
  let f := fixedSynthesis B R
  let g := fixedSynthesis C S
  have hf := fixedSynthesis_surj B R hR
  have hp (v : X→ℂ) (x : X) : ((f v).val*(R x).val).trace=((g v).val*(S x).val).trace := by
    dsimp only [f,g]
    simp only [fixedSynthesis_apply,Submodule.coe_sum,Submodule.coe_smul,Matrix.sum_mul,Matrix.smul_mul,
      Matrix.trace_sum,Matrix.trace_smul,hGram]
  have hker₁ : g.ker≤f.ker := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply fixed_trace_span B hB R hR
    intro x
    rw [hp,LinearMap.mem_ker.mp hv,Submodule.coe_zero,Matrix.zero_mul,Matrix.trace_zero]
  have hRank : finrank ℂ g.range=finrank ℂ (formFixedMatrices C) := by
    have hdim := f.finrank_range_add_finrank_ker
    have hdim' := g.finrank_range_add_finrank_ker
    have hge := Submodule.finrank_mono hker₁
    have hle := Submodule.finrank_le g.range
    rw [(LinearMap.range_eq_top.mpr hf),finrank_top,hd] at hdim
    omega
  have hg : Function.Surjective g := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hRank)
  have hS : Submodule.span ℂ (Set.range S)=⊤ := by
    apply top_unique
    intro M _
    obtain ⟨v,rfl⟩ := hg M
    change fixedSynthesis C S v∈_
    rw [fixedSynthesis_apply]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,rfl⟩)
  have hker : f.ker=g.ker := le_antisymm (by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply fixed_trace_span C hC S hS
    intro x
    rw [←hp,LinearMap.mem_ker.mp hv,Submodule.coe_zero,Matrix.zero_mul,Matrix.trace_zero]) hker₁
  let Φ := (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (g.quotKerEquivOfSurjective hg))
  have hΦ (v : X→ℂ) : Φ (f v)=g v := by
    simp only [Φ,LinearEquiv.trans_apply,LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
  refine ⟨Φ,?_,?_⟩
  · intro x
    have h₁ : f (Pi.single x 1)=R x := by simp [f,fixedSynthesis_apply,Pi.single_apply]
    have h₂ : g (Pi.single x 1)=S x := by simp [g,fixedSynthesis_apply,Pi.single_apply]
    rw [←h₁,hΦ,h₂]
  · intro M N
    obtain ⟨v,rfl⟩ := hf M
    obtain ⟨w,rfl⟩ := hf N
    rw [hΦ,hΦ,show f w=∑ x,w x•R x from fixedSynthesis_apply B R w,
      show g w=∑ x,w x•S x from fixedSynthesis_apply C S w]
    simp only [Submodule.coe_sum,Submodule.coe_smul,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul]
    exact Finset.sum_congr rfl (fun x _ => congrArg (w x • ·) (hp v x).symm)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
