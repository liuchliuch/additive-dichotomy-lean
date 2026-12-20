import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpBinarySignedTraceArithmetic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPointIncidence

/-! A zero-sum orbit of traceless involutions below augmentation
dimension gives both binary symplectic Gram trace equations. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

private def sumCoordinates (X : Type*) [Fintype X] : (X → ℂ) →ₗ[ℂ] ℂ :=
  ∑ x : X, LinearMap.proj x

private theorem sumCoordinates_surjective (X : Type*) [Fintype X] [Nonempty X] :
    Function.Surjective (sumCoordinates X) := by
  classical
  let x := Classical.arbitrary X
  intro c
  exact ⟨Pi.single x c,by simp [sumCoordinates,LinearMap.sum_apply,Pi.single_apply]⟩

private theorem finrank_sumCoordinates_ker (X : Type*) [Fintype X] [Nonempty X] :
    finrank ℂ (sumCoordinates X).ker=Fintype.card X-1 := by
  have h := (sumCoordinates X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (sumCoordinates_surjective X),finrank_top,finrank_self,
    Module.finrank_fintype_fun_eq_card] at h
  omega

private def gramSynthesis {X W : Type*} [Fintype X] [AddCommGroup W] [Module ℂ W]
    (L : X → W) : (X → ℂ) →ₗ[ℂ] W where
  toFun f := ∑ x, f x • L x
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c f := by
    change (∑ x, (c*f x) • L x) = c • ∑ x, f x • L x
    rw [Finset.smul_sum]
    simp only [smul_smul]

/-- The literal matrix Gram of an orbit in a subspace of dimension
less than the number of points minus one has a nonzero kernel vector
with coefficients of sum zero. -/
theorem trace_gram_has_augmentation_kernel {X ι : Type*}
    [Fintype X] [Nonempty X] [Fintype ι]
    (W : Submodule ℂ (Matrix ι ι ℂ)) (L : X → W)
    (hW : finrank ℂ W < Fintype.card X-1) :
    ∃ v : X → ℂ, v ≠ 0 ∧ (∑ x, v x=0) ∧
      (fun x y : X => Matrix.trace ((L x).val*(L y).val)) *ᵥ v=0 := by
  let T := (gramSynthesis L).comp (sumCoordinates X).ker.subtype
  have hK : T.ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by
      show finrank ℂ W < finrank ℂ (sumCoordinates X).ker
      rwa [finrank_sumCoordinates_ker])
  obtain ⟨z,hz,hzne⟩ := T.ker.ne_bot_iff.mp hK
  have hzsum : ∑ x, z.val x=0 := by
    have h := LinearMap.mem_ker.mp z.property
    simpa only [sumCoordinates,LinearMap.sum_apply,LinearMap.proj_apply] using h
  have hzL : ∑ y, z.val y • (L y).val=0 := by
    have h := LinearMap.mem_ker.mp hz
    change (∑ y, z.val y • L y) = 0 at h
    simpa only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero] using
      congrArg Subtype.val h
  refine ⟨z.val,fun h => hzne (Subtype.ext h),hzsum,?_⟩
  ext x
  have h := congrArg (fun M : Matrix ι ι ℂ => Matrix.trace ((L x).val*M)) hzL
  rw [Finset.mul_sum,Matrix.trace_sum,mul_zero,Matrix.trace_zero] at h
  simpa only [Matrix.mulVec,dotProduct,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    mul_comm,Pi.zero_apply] using h

/-- The binary point geometry gives the two polynomial trace
identities for the point orbit and its two off-diagonal pair types. -/
theorem binary_psp_gram_trace_equations {X ι : Type*}
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    (A : Matrix X X ℂ) (d : ℂ) (hd : d ≠ 0)
    (hCard : (Fintype.card X:ℂ)=d^2-1)
    (hI : (Fintype.card ι:ℂ)=d)
    (hA : A*A=(d/2)^2 • (1:Matrix X X ℂ)+(d^2/4-1) • rankThreeAllOnes X)
    (hRow : ∀ x, ∑ y, A x y=d^2/2-1)
    (W : Submodule ℂ (Matrix ι ι ℂ)) (L : X → W)
    (hW : finrank ℂ W < Fintype.card X-1)
    (hSum : ∑ x, L x=0) (R : X → Matrix ι ι ℂ)
    (t c₂ c₃ : ℂ) (htr : ∀ x, (R x).trace=t)
    (hL : ∀ x, (L x).val=R x-(t/d) • 1)
    (htrPairs : ∀ x y, Matrix.trace (R x * R y) =
      (d-c₂)*(if x=y then 1 else 0)+(c₂-c₃)*A x y+c₃) :
    (∃ ε : ℂ, (ε=1 ∨ ε= -1) ∧ 2*(d-c₂)=ε*d*(c₂-c₃)) ∧
      2*(d^2-1)*t^2=2*d^2+d*(d^2-4)*c₂+d^3*c₃ := by
  let G : Matrix X X ℂ := fun x y => Matrix.trace ((L x).val*(L y).val)
  let α := d-c₂
  let β := c₂-c₃
  let γ := c₃-t^2/d
  have hG : G=α • (1:Matrix X X ℂ)+β • A+γ • rankThreeAllOnes X := by
    ext x y
    simp only [G,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      rankThreeAllOnes,smul_eq_mul,mul_one]
    simp only [hL,sub_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul,Matrix.trace_smul,Matrix.trace_one,hI,htr,htrPairs]
    dsimp only [α,β,γ]
    simp only [smul_eq_mul]
    field_simp [hd]
    <;> ring
  obtain ⟨v,hv,hvsum,hKv⟩ := trace_gram_has_augmentation_kernel W L hW
  have he := rank_three_gram_equation_of_augmentation_kernel A G α β γ (d/2) (d^2/4-1)
    hA hG v hv hvsum hKv
  have he' : (α-β*(d/2))*(α+β*(d/2))=0 := by linear_combination he
  constructor
  · rcases mul_eq_zero.mp he' with he'|he'
    · exact ⟨1,Or.inl rfl,by dsimp only [α,β] at he'; linear_combination 2*he'⟩
    · exact ⟨-1,Or.inr rfl,by dsimp only [α,β] at he'; linear_combination 2*he'⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hzero : ∑ y, G x y=0 := by
      have hs : ∑ y, (L y).val=0 := by
        simpa only [Submodule.coe_sum,Submodule.coe_zero] using congrArg Subtype.val hSum
      have h := congrArg (fun M : Matrix ι ι ℂ => Matrix.trace ((L x).val*M)) hs
      rw [Finset.mul_sum,Matrix.trace_sum,mul_zero,Matrix.trace_zero] at h
      exact h
    have hrow : α+β*(d^2/2-1)+γ*(d^2-1)=0 := by
      rw [hG] at hzero
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
        rankThreeAllOnes,smul_eq_mul,mul_one] at hzero
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,hCard] at hzero
      have hh : (∑ y : X, if x=y then (1:ℂ) else 0)=1 := by simp
      rw [hh,hRow,mul_one] at hzero
      simpa only [mul_comm (d^2-1) γ] using hzero
    have hc : d*(t^2/d)=t^2 := by field_simp [hd]
    dsimp only [α,β,γ] at hrow
    linear_combination -2*d*hrow-2*(d^2-1)*hc

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
