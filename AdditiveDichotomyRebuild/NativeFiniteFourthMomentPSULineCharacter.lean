import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryLineProjection
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSULineTransvection

/-! The transvection character on each nonconstant line constituent is
read from the actual action on the isotropic lines. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix Module CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped Matrix BigOperators Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {r ε : ℕ} (h : UnitaryFieldData 2 1 F)
local notation "X" => UnitaryLines h r ε
local notation "V" => HypIndex r ε → F
local notation "B" => hypForm h r ε

/-- The lines moved by a transvection are precisely its opposite lines,
and each moved line is nonorthogonal to its own image. -/
theorem hypLineTransvection_fixed_and_self_orth (hn : 3≤2*r+ε) (L M : X) :
    let U := hypUnitaryLineTransvection h hn L
    (U • M=M ↔ LineOrth h L M) ∧ (LineOrth h (U • M) M ↔ LineOrth h L M) := by
  let U := hypUnitaryLineTransvection h hn L
  obtain ⟨e,he₀,he,hL⟩ := exists_eq_span_of_mem_hypIsotropicLines h L.property
  obtain ⟨v,_,hv,hM⟩ := exists_eq_span_of_mem_hypIsotropicLines h M.property
  have hUv : U • v=v+B e v • e := by
    rw [show U=hypUnitaryVectorTransvection h hn e he₀ he from
      hypUnitaryLineTransvection_eq h hn L e he₀ he hL,hypUnitaryVectorTransvection_action]
  have hSpan : ((U • M : X):Submodule F V)=F∙(U • v) := by
    change U.val • (M:Submodule F V)=_
    rw [hM,gl_smul_span]
    rfl
  have hLM : LineOrth h L M ↔ B e v=0 := by
    change SubOrtho B L.val M.val ↔ _
    rw [hL,hM]
    exact orth_span_iff e v
  have hθ : LineOrth h (U • M) M ↔ LineOrth h L M := by
    rw [hLM]
    change SubOrtho B (↑(U • M):Submodule F V) M.val ↔ _
    rw [hSpan,hM,SubOrtho,orth_span_iff,hUv,LinearMap.map_add₂,LinearMap.map_smulₛₗ,
      LinearMap.smul_apply,hv,zero_add,smul_eq_mul]
    constructor
    · intro hh
      rcases mul_eq_zero.mp hh with hh | hh
      · have hh₂ := congrArg h.bar hh
        rwa [h.bar_bar,map_zero] at hh₂
      · exact hh
    · intro hh
      rw [hh,mul_zero]
  refine ⟨⟨fun heq => hθ.mp (by rw [heq]; exact lineOrth_self h M),?_⟩,hθ⟩
  intro horth
  apply Subtype.ext
  rw [hSpan,hUv,hLM.mp horth,zero_smul,add_zero,hM]

/-- A rank-three projection gives both the degree and the drop from the
identity character to the literal transvection character. -/
theorem unitaryLine_projection_transvection_trace_cases
    [DecidableEq (UnitaryLines h r ε)] [Fintype (UnitaryLines h r ε)]
    (hr : 2≤r) (hn : 3≤2*r+ε)
    (P : Matrix X X ℂ) (hp : ∀ (g : hypSU h r ε) L M, P (g • L) (g • M)=P L M)
    (hPP : P*P=P) (hP1 : P*rankThreeAllOnes X=0) (ht₀ : P.trace≠0) (L : X) :
    let x := unitaryLineParameter r ε
    let t := P.trace
    let u := ∑ M : X, P (hypUnitaryLineTransvection h hn L • M) M
    (3*t=8*x^2+2*x-4 ∧ t-u=2*x^2) ∨
      (9*t=8*x^2+14*x-4 ∧ 3*(t-u)=2*(x^2+2*x)) ∨
      (9*t=16*x^2-8*x-8 ∧ 3*(t-u)=2*(2*x^2-2*x)) := by
  classical
  let x := unitaryLineParameter r ε
  let N := (Fintype.card X:ℂ)
  let k := 1+4*(x^2+x-2)/6
  let A := unitaryLineIncidence h r ε
  let t := P.trace
  let U := hypUnitaryLineTransvection h hn L
  let u := ∑ M : X, P (U • M) M
  obtain ⟨α,β,γ,hcoeff,hconst,hcases⟩ := unitaryLine_projection_trace_coefficients h hr P hp hPP hP1 ht₀
  have hv : N=(16*x^2+4*x-2)/6 := by
    dsimp only [N,x]
    rw [←Nat.card_eq_fintype_card]
    exact unitaryLines_card_eq h hr
  have hGap : N-k=2*x^2 := by rw [hv]; dsimp only [k]; ring
  have hDiag : t=(α+β+γ)*N := by
    change P.trace=_
    rw [hcoeff,Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul]
    have hA : A.trace=N := by simp [A,N,Matrix.trace,unitaryLineIncidence_diag h]
    have hJ : (rankThreeAllOnes X).trace=N := by simp [N,Matrix.trace,rankThreeAllOnes]
    rw [Matrix.trace_one,hA,hJ]
    ring
  have hUchar : u=(α+β)*k+γ*N := by
    calc
      u = ∑ M : X, ((α+β)*A L M+γ) := by
        apply Finset.sum_congr rfl
        intro M _
        have hM := hypLineTransvection_fixed_and_self_orth h hn L M
        change P (U • M) M=_
        rw [hcoeff]
        by_cases hL : LineOrth h L M
        · have heq : U • M = M := hM.1.mpr hL
          rw [heq]
          simp [A,unitaryLineIncidence,rankThreeAllOnes,hL,lineOrth_self,Matrix.one_apply]
        · have hne : U • M≠M := fun he => hL (hM.1.mp he)
          have ho : ¬LineOrth h (U • M) M := fun he => hL (hM.2.mp he)
          simp [A,unitaryLineIncidence,rankThreeAllOnes,hL,hne,ho,Matrix.one_apply]
      _ = _ := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,show ∑ M : X,A L M=k from unitaryLineIncidence_sum_row h hr L]
        simp [N,mul_comm]
  have hΔ : t-u=2*x^2*(α+β) := by
    rw [hDiag,hUchar]
    linear_combination (α+β)*hGap
  rcases hcases with ⟨h,a,b⟩ | ⟨h,a,b⟩ | ⟨h,a,b⟩
  · exact Or.inl ⟨by linear_combination 3*h+3*hv,by rw [hΔ,a,b,add_zero,mul_one]⟩
  · refine Or.inr (Or.inl ⟨?_,?_⟩)
    · linear_combination 3*h+3*hv
    · rw [hΔ,a]
      linear_combination 2*x*b
  · refine Or.inr (Or.inr ⟨?_,?_⟩)
    · linear_combination 3*h+6*hv
    · rw [hΔ,a]
      linear_combination 2*x*b

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
