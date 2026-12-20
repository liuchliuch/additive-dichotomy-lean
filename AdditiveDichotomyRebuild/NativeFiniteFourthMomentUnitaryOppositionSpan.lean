import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryEvenSynthesis
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryOddSynthesis

/-! The odd and even synthesis spaces, the identity and the fixed root
contribute independent dimensions to the span of the actual opponents. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {P Q ι : Type*} [Group P] [Group Q] [Fintype Q] [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ

omit [Group Q] [Fintype ι] [DecidableEq ι] in
private theorem even_range_in_trace_kernel (z : P) (w : Q → P) (R : P → A)
    (f : A →ₗ[ℂ] ℂ) (t : ℂ) (ht : ∀ p, f (R p)=t) :
    LinearMap.range ((evenOppositionSynthesis z w R).comp (oppositionAugmentation Q).subtype) ≤ f.ker := by
  rintro _ ⟨p,rfl⟩
  have hp := (mem_oppositionAugmentation p.val).mp p.property
  change f (evenOppositionSynthesis z w R p.val)=0
  simp only [evenOppositionSynthesis_apply,map_sum,map_smul,map_add,ht,smul_eq_mul]
  rw [←Finset.sum_mul,hp,zero_mul]

omit [Group P] [Fintype ι] [DecidableEq ι] in
private theorem odd_span_in_trace_kernel (z : Equiv.Perm P) (R : P → A)
    (f : A →ₗ[ℂ] ℂ) (t : ℂ) (ht : ∀ p, f (R p)=t) : oddOppositionSpan z R ≤ f.ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  change f (R p-R (z p))=0
  rw [map_sub,ht,ht,sub_self]

/-- The lower bound on the actual opposition span obtained by adding
both axial signs and the independent identity and axial root. -/
theorem unitary_opposition_span_lower_bound
    (z : P) (hz : z^2=1) (w : Q → P) (R : P → A) (T : A) (hT : T*T=1)
    (hR : ∀ p, T*R p*T=R (z*p))
    (τ κ : ℂ) (hTtr : T.trace=τ) (htr : ∀ p, (R p).trace=τ)
    (hTpair : ∀ p, (T*R p).trace=κ)
    (hdet : (Fintype.card ι:ℂ)^2-τ^2 ≠ 0)
    (he : Function.Injective ((evenOppositionSynthesis z w R).comp (oppositionAugmentation Q).subtype))
    (m : ℕ) (ho : m ≤ finrank ℂ (oddOppositionSpan (Equiv.mulLeft z) R)) :
    m+(Fintype.card Q-1)+2 ≤
      finrank ℂ (Submodule.span ℂ ({1,T} ∪ Set.range R : Set A)) := by
  classical
  let S : Submodule ℂ A := Submodule.span ℂ ({1,T} ∪ Set.range R : Set A)
  let O := oddOppositionSpan (Equiv.mulLeft z) R
  let E := (evenOppositionSynthesis z w R).comp (oppositionAugmentation Q).subtype
  let V := E.range
  let C : A →ₗ[ℂ] A := (LinearMap.mulRight ℂ T).comp (LinearMap.mulLeft ℂ T)
  have hC (M : A) : C M=T*M*T := rfl
  have hs (p : P) : z*(z*p)=p := by rw [←mul_assoc,←pow_two,hz,one_mul]
  have hO (M : A) (hM : M ∈ O) : C M=-M := by
    have hle : O ≤ (C+LinearMap.id).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      change C (R p-R (z*p))+(R p-R (z*p))=0
      rw [map_sub,hC,hC,hR,hR,hs]
      abel
    have h := hle hM
    change C M+M=0 at h
    exact eq_neg_of_add_eq_zero_left h
  have hV (M : A) (hM : M ∈ V) : C M=M := by
    obtain ⟨u,rfl⟩ := hM
    change C (evenOppositionSynthesis z w R u.val) = evenOppositionSynthesis z w R u.val
    simp only [evenOppositionSynthesis_apply,map_sum,map_smul,map_add]
    apply Finset.sum_congr rfl
    intro p _
    rw [hC,hC,hR,hR,hs,add_comm]
  have hOV : Disjoint O V := by
    rw [Submodule.disjoint_def]
    intro M hM hN
    have h := (hV M hN).symm.trans (hO M hM)
    have he : (2:ℂ) • M=0 := by
      rw [two_smul]
      calc
        M+M=(-M)+M := congrArg (fun N : A => N+M) h
        _ = _ := neg_add_cancel M
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  have hdimV : finrank ℂ V=Fintype.card Q-1 :=
    (LinearMap.finrank_range_of_inj he).trans finrank_oppositionAugmentation
  have hdimOV : finrank ℂ (↥(O ⊔ V))=finrank ℂ O+finrank ℂ V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq O V
    rw [hOV.eq_bot,finrank_bot,add_zero] at h
    exact h
  let f : A →ₗ[ℂ] ℂ := Matrix.traceLinearMap ι ℂ ℂ
  let g : A →ₗ[ℂ] ℂ := f.comp (LinearMap.mulLeft ℂ T)
  have hf : O ⊔ V ≤ f.ker := sup_le (odd_span_in_trace_kernel _ R f τ htr)
    (even_range_in_trace_kernel z w R f τ htr)
  have hg : O ⊔ V ≤ g.ker := sup_le (odd_span_in_trace_kernel _ R g κ hTpair)
    (even_range_in_trace_kernel z w R g κ hTpair)
  let D : (ℂ × ℂ) →ₗ[ℂ] A :=
    (LinearMap.fst ℂ ℂ ℂ).smulRight (1:A)+(LinearMap.snd ℂ ℂ ℂ).smulRight T
  let d := (Fintype.card ι:ℂ)
  have hD (u : ℂ × ℂ) : D u=u.1 • (1:A)+u.2 • T := rfl
  have hfD (u : ℂ × ℂ) : f (D u)=u.1*d+u.2*τ := by
    rw [hD]
    change (u.1 • (1:A)+u.2 • T).trace = _
    simp [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,d,hTtr]
  have hgD (u : ℂ × ℂ) : g (D u)=u.1*τ+u.2*d := by
    rw [hD]
    change (T*(u.1 • (1:A)+u.2 • T)).trace = _
    simp [Matrix.mul_add,hT,
      Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,d,hTtr]
  have hDzero (u : ℂ × ℂ) (h₁ : f (D u)=0) (h₂ : g (D u)=0) : u=0 := by
    rw [hfD] at h₁
    rw [hgD] at h₂
    have ha : u.1*(d^2-τ^2)=0 := by linear_combination d*h₁-τ*h₂
    have hb : u.2*(d^2-τ^2)=0 := by linear_combination d*h₂-τ*h₁
    exact Prod.ext ((mul_eq_zero.mp ha).resolve_right hdet) ((mul_eq_zero.mp hb).resolve_right hdet)
  have hDi : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    ext u
    rw [LinearMap.mem_ker,Submodule.mem_bot]
    refine ⟨fun h => hDzero u (by rw [h,map_zero]) (by rw [h,map_zero]),fun h => by rw [h,map_zero]⟩
  have hdimD : finrank ℂ D.range=2 := by
    rw [LinearMap.finrank_range_of_inj hDi,Module.finrank_prod,finrank_self]
  have hDOV : Disjoint (O ⊔ V) D.range := by
    rw [Submodule.disjoint_def]
    intro M hM hN
    obtain ⟨u,rfl⟩ := hN
    rw [hDzero u (hf hM) (hg hM),map_zero]
  have hS₁ : (1:A) ∈ S := Submodule.subset_span (Or.inl (by simp))
  have hST : T ∈ S := Submodule.subset_span (Or.inl (by simp))
  have hSR (p : P) : R p ∈ S := Submodule.subset_span (Or.inr (Set.mem_range_self p))
  have hOS : O ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact S.sub_mem (hSR p) (hSR (z*p))
  have hVS : V ≤ S := by
    rintro _ ⟨u,rfl⟩
    change evenOppositionSynthesis z w R u.val ∈ S
    rw [evenOppositionSynthesis_apply]
    exact S.sum_mem (fun p _ => S.smul_mem _ (S.add_mem (hSR (w p)) (hSR (z*w p))))
  have hDS : D.range ≤ S := by
    rintro _ ⟨u,rfl⟩
    rw [hD]
    exact S.add_mem (S.smul_mem _ hS₁) (S.smul_mem _ hST)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (O ⊔ V) D.range
  rw [hDOV.eq_bot,finrank_bot,add_zero,hdimOV,hdimV,hdimD] at hdim
  have hmono := Submodule.finrank_mono (sup_le (sup_le hOS hVS) hDS)
  change m+(Fintype.card Q-1)+2 ≤ finrank ℂ S
  change m ≤ finrank ℂ O at ho
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
