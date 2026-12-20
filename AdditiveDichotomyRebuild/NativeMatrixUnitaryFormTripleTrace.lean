import AdditiveDichotomyRebuild.NativeMatrixThreeInvolutionTrace

/-! The integer trace law distinguishes the sign in the only triple
case that is not covered by the nonorthogonal root relation. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Matrix NativeExtraspecialOperatorBasis
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The trace test for the symmetrized product of two actual roots. -/
def formRootTripleTrace (M N P : Mat ι) : ℂ := ((M*N+N*M)*P).trace

private theorem formRootTripleTrace_cycle (M N P : Mat ι) :
    formRootTripleTrace M N P=formRootTripleTrace N P M := by
  unfold formRootTripleTrace
  rw [Matrix.add_mul,Matrix.add_mul,Matrix.trace_add,Matrix.trace_add]
  rw [←Matrix.trace_mul_cycle N P M,Matrix.trace_mul_cycle N M P]

/-- For the two identity-charge families, equal trace squares of a
commuting triple imply equal ordinary traces. -/
theorem psu_form_commuting_three_trace_eq {d a : ℕ} (h8 : 8∣a) {s : ℤ} (hs : s=1 ∨ s= -1)
    (hD : 3*(d:ℤ)=4*(a:ℤ)+2*s) (hι : Fintype.card ι=d) (hκ : Fintype.card κ=d)
    (R₁ R₂ R₃ : Mat ι) (S₁ S₂ S₃ : Mat κ)
    (hR₁ : R₁^2=1) (hR₂ : R₂^2=1) (hR₃ : R₃^2=1) (hS₁ : S₁^2=1) (hS₂ : S₂^2=1) (hS₃ : S₃^2=1)
    (hR₁₂ : Commute R₁ R₂) (hR₁₃ : Commute R₁ R₃) (hR₂₃ : Commute R₂ R₃)
    (hS₁₂ : Commute S₁ S₂) (hS₁₃ : Commute S₁ S₃) (hS₂₃ : Commute S₂ S₃)
    (hRtr : R₁.trace=(d:ℂ)-2*(a:ℂ) ∧ R₂.trace=(d:ℂ)-2*(a:ℂ) ∧ R₃.trace=(d:ℂ)-2*(a:ℂ))
    (hStr : S₁.trace=(d:ℂ)-2*(a:ℂ) ∧ S₂.trace=(d:ℂ)-2*(a:ℂ) ∧ S₃.trace=(d:ℂ)-2*(a:ℂ))
    (hRP : (R₁*R₂).trace=(d:ℂ)-(a:ℂ) ∧ (R₁*R₃).trace=(d:ℂ)-(a:ℂ) ∧ (R₂*R₃).trace=(d:ℂ)-(a:ℂ))
    (hSP : (S₁*S₂).trace=(d:ℂ)-(a:ℂ) ∧ (S₁*S₃).trace=(d:ℂ)-(a:ℂ) ∧ (S₂*S₃).trace=(d:ℂ)-(a:ℂ))
    (hSq : (R₁*R₂*R₃).trace^2=(S₁*S₂*S₃).trace^2) : (R₁*R₂*R₃).trace=(S₁*S₂*S₃).trace := by
  obtain ⟨u,p,hu,hpu⟩ := three_commuting_involution_trace R₁ R₂ R₃ hR₁ hR₂ hR₃ hR₁₂ hR₁₃ hR₂₃
  obtain ⟨v,q,hv,hqv⟩ := three_commuting_involution_trace S₁ S₂ S₃ hS₁ hS₂ hS₃ hS₁₂ hS₁₃ hS₂₃
  rw [hu,hv]
  congr 1
  have huv : u^2=v^2 := by rw [hu,hv] at hSq; exact_mod_cast hSq
  rw [hι,hRtr.1,hRtr.2.1,hRtr.2.2,hRP.1,hRP.2.1,hRP.2.2] at hpu
  rw [hκ,hStr.1,hStr.2.1,hStr.2.2,hSP.1,hSP.2.1,hSP.2.2] at hqv
  have heU : 7*(d:ℤ)-9*(a:ℤ)+u=8*(p:ℤ) := by
    exact_mod_cast (show 7*(d:ℂ)-9*(a:ℂ)+(u:ℂ)=8*(p:ℂ) by linear_combination hpu)
  have heV : 7*(d:ℤ)-9*(a:ℤ)+v=8*(q:ℤ) := by
    exact_mod_cast (show 7*(d:ℂ)-9*(a:ℂ)+(v:ℂ)=8*(q:ℂ) by linear_combination hqv)
  have ha : (8:ℤ)∣(a:ℤ) := by exact_mod_cast h8
  have hu₈ : u%8=2 ∨ u%8=6 := by
    obtain ⟨m,hm⟩ := ha
    have hh : 3*u+14*s=8*(3*(p:ℤ))-(a:ℤ) := by linear_combination 3*heU-7*hD
    rcases hs with hs | hs <;> omega
  exact int_eq_of_sq_eq_of_mod_eight_two_or_six huv (by omega) hu₈

/-- Equal labeled pair traces and equal involution-character squares
force all symmetrized root triple traces to agree for the form type. -/
theorem psu_form_root_triple_trace_eq {d a : ℕ} (ha : 8∣a) {s : ℤ} (hs : s=1 ∨ s= -1)
    (hD : 3*(d:ℤ)=4*(a:ℤ)+2*s) (hι : Fintype.card ι=d) (hκ : Fintype.card κ=d)
    (R : X→Mat ι) (S : X→Mat κ) (orth : X→X→Prop) (third : X→X→X)
    (hR₂ : ∀ i, (R i)^2=1) (hS₂ : ∀ i, (S i)^2=1)
    (hRtr : ∀ i, (R i).trace=(d:ℂ)-2*(a:ℂ)) (hStr : ∀ i, (S i).trace=(d:ℂ)-2*(a:ℂ))
    (hGram : ∀ i j, (R i*R j).trace=(S i*S j).trace)
    (hOrth : ∀ {i j}, i≠j → orth i j → (R i*R j).trace=(d:ℂ)-(a:ℂ))
    (hcR : ∀ i j, orth i j → Commute (R i) (R j)) (hcS : ∀ i j, orth i j → Commute (S i) (S j))
    (hRJ : ∀ i j, ¬orth i j → R i*R j+R j*R i= -(1:Mat ι)-R i-R j-R (third i j))
    (hSJ : ∀ i j, ¬orth i j → S i*S j+S j*S i= -(1:Mat κ)-S i-S j-S (third i j))
    (hDbl : ∀ i j k, orth i j → orth j k → orth k i → (R i*R j*R k).trace^2=(S i*S j*S k).trace^2) :
    ∀ i j k, formRootTripleTrace (R i) (R j) (R k)=formRootTripleTrace (S i) (S j) (S k) := by
  have hRepeated (i j : X) : formRootTripleTrace (R i) (R i) (R j)=formRootTripleTrace (S i) (S i) (S j) := by
    have hR : R i*R i=1 := by simpa only [pow_two] using hR₂ i
    have hS : S i*S i=1 := by simpa only [pow_two] using hS₂ i
    simp only [formRootTripleTrace,hR,hS,Matrix.add_mul,Matrix.one_mul,Matrix.trace_add,hRtr,hStr]
  have hNonorth (i j k : X) (h : ¬orth i j) :
      formRootTripleTrace (R i) (R j) (R k)=formRootTripleTrace (S i) (S j) (S k) := by
    unfold formRootTripleTrace
    rw [hRJ i j h,hSJ i j h]
    simp only [Matrix.sub_mul,Matrix.neg_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_neg,hRtr,hStr,hGram]
  intro i j k
  by_cases hij : i=j
  · subst j
    exact hRepeated i k
  by_cases hjk : j=k
  · subst k
    rw [formRootTripleTrace_cycle (R i),formRootTripleTrace_cycle (S i)]
    exact hRepeated j i
  by_cases hki : k=i
  · subst k
    rw [←formRootTripleTrace_cycle (R i) (R i) (R j),←formRootTripleTrace_cycle (S i) (S i) (S j)]
    exact hRepeated i j
  by_cases ho₁ : orth i j
  · by_cases ho₂ : orth j k
    · by_cases ho₃ : orth k i
      · have hOrth' (i j : X) (hne : i≠j) (ho : orth i j) : (S i*S j).trace=(d:ℂ)-(a:ℂ) :=
          (hGram i j).symm.trans (hOrth hne ho)
        have hRik : (R i*R k).trace=(d:ℂ)-(a:ℂ) := (Matrix.trace_mul_comm _ _).trans (hOrth hki ho₃)
        have hSik : (S i*S k).trace=(d:ℂ)-(a:ℂ) := (Matrix.trace_mul_comm _ _).trans (hOrth' k i hki ho₃)
        have he := psu_form_commuting_three_trace_eq ha hs hD hι hκ (R i) (R j) (R k) (S i) (S j) (S k)
          (hR₂ i) (hR₂ j) (hR₂ k) (hS₂ i) (hS₂ j) (hS₂ k)
          (hcR i j ho₁) (hcR k i ho₃).symm (hcR j k ho₂) (hcS i j ho₁) (hcS k i ho₃).symm (hcS j k ho₂)
          ⟨hRtr i,hRtr j,hRtr k⟩ ⟨hStr i,hStr j,hStr k⟩
          ⟨hOrth hij ho₁,hRik,hOrth hjk ho₂⟩ ⟨hOrth' i j hij ho₁,hSik,hOrth' j k hjk ho₂⟩
          (hDbl i j k ho₁ ho₂ ho₃)
        unfold formRootTripleTrace
        rw [←(hcR i j ho₁).eq,←(hcS i j ho₁).eq,Matrix.add_mul,Matrix.add_mul,Matrix.trace_add,Matrix.trace_add,he]
      · rw [←formRootTripleTrace_cycle (R k),←formRootTripleTrace_cycle (S k)]
        exact hNonorth k i j ho₃
    · rw [formRootTripleTrace_cycle (R i),formRootTripleTrace_cycle (S i)]
      exact hNonorth j k i ho₂
  · exact hNonorth i j k ho₁

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
