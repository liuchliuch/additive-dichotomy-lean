import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenUnweightedOrbit
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenLargeExclusion

/-! The ordinary root averages span a proper quotient of the point
permutation space. One actual nontrivial root weight has the entire
point dimension, which is incompatible with moment three. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Open CFSG.RankThree.Classical
open CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem formFixed_rootAverage
    {G ι : Type*} {F : Type} [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Field F] [Fintype F] {a : ℕ}
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val*(B:Mat ι)*(ρ g).val.transpose=(B:Mat ι))
    (β : StatedSp a F →* G) (v : LongRootSpace a F) :
    (traceFree (rootAverage ρ β v)).val ∈ formFixedTraceless B := by
  apply (mem_formFixedTraceless B _).mpr
  refine ⟨(traceFree _).property,?_⟩
  have hA : formAdjoint B (rootAverage ρ β v) = rootAverage ρ β v := by
    let u := matrixUnitHom ρ
    have hterm (t : F) : formAdjoint B (ρ (β (spTransvection v t))).val =
        (ρ (β (spTransvection v (-t)))).val := by
      change formAdjoint B (u (β (spTransvection v t)) : Mat ι) =
        (u (β (spTransvection v (-t))) : Mat ι)
      rw [formAdjoint_representation u B hB,←map_inv β,spTransvection_inv]
    unfold rootAverage
    simp only [map_smul,map_sum,hterm]
    congr 1
    exact Function.Bijective.sum_comp (Equiv.neg F).bijective
      (fun t : F => (ρ (β (spTransvection v t))).val)
  let M := rootAverage ρ β v
  change formAdjoint B (M-(Matrix.trace M/(Fintype.card ι:ℂ)) • 1) =
    M-(Matrix.trace M/(Fintype.card ι:ℂ)) • 1
  rw [map_sub,map_smul,formAdjoint_one,show formAdjoint B M = M from hA]

/-- The actual signed fourth-moment-three action excludes all higher
rank even extension fields, in every complex dimension at least three. -/
theorem no_psp_even_extension_socle_of_moment_three_all_degrees
    {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι)
    (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a f : ℕ} (ha : 3 ≤ a) (hf : 2 ≤ f)
    (hK : LieModel A.simpleSubgroup .PSp a 2 f) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨B,rfl⟩,hs⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB hm
  obtain ⟨s,hs,hTranspose⟩ : ∃ s : ℂ, (s=1 ∨ s= -1) ∧
      (B:Mat ι).transpose=s • (B:Mat ι) := by
    rcases hs with h|h
    · exact ⟨1,Or.inl rfl,by rwa [one_smul]⟩
    · exact ⟨-1,Or.inr rfl,by rwa [neg_one_smul]⟩
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) B hB
  have : W.toRepresentation.IsIrreducible :=
    formFixedTraceless_irreducible_of_moment_three ρ hd B hs hTranspose hB hm
  have hW : 1 < finrank ℂ W.toSubmodule :=
    one_lt_finrank_formFixedTraceless B hd hs hTranspose
  have hspec := psp_even_extension_point_trace_cases_of_component_all_degrees ρ hρ W hW
    (fun β v => formFixed_rootAverage ρ B hB β v) A (MulEquiv.refl _) ha hf hK
  obtain ⟨N,hN0,hN,hLower,-,-⟩ :=
    even_psp_weighted_component_bounds ρ hρ W (by
      intro F _ _ _ r β η hη v hv
      exact (mem_formFixedTraceless B _).mpr ⟨even_root_weight_trace_eq_zero η hη ρ β hv,
        even_root_weight_formAdjoint_fixed η ρ β B hB v⟩)
      A (MulEquiv.refl _) (by omega) hf hK
  let q := (2:ℕ)^f
  let x := q^a
  let D := finrank ℂ W.toSubmodule
  change (q-1)*N=x^2-1 at hN
  change ((q-2)/2)*N ≤ D at hLower
  have hq4 : 4≤q := (by decide : 4≤(2:ℕ)^2).trans (Nat.pow_le_pow_right (by decide) hf)
  have hqN : q≤x := (by simpa using
    (Nat.pow_le_pow_right (show 0<q by omega) (show 1≤a by omega)))
  have hxSq1 : 1 ≤ x^2 := Nat.succ_le_of_lt (pow_pos (by omega : 0 < x) 2)
  have hND : N≤D := by
    have h := (show 1*N ≤ ((q-2)/2)*N from Nat.mul_le_mul_right N (by omega)).trans hLower
    simpa only [one_mul] using h
  have hxN : x≤N := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left (q-1) (show N≤x from h.le)
    have h₂ := Nat.mul_le_mul_right x (show q-1≤x-1 by omega)
    have h₃ : (x-1)*x < x^2-1 := by
      have h₄ : x-1+1=x := by omega
      nlinarith [congrArg (fun t : ℕ => t*x) h₄, Nat.sub_add_cancel hxSq1]
    exact (not_lt_of_ge (h₁.trans h₂)) (hN.symm ▸ h₃)
  have hq0 : ((q:ℂ)-1)≠0 := sub_ne_zero.mpr (by exact_mod_cast (show q≠1 by omega))
  have hNc : ((x:ℂ)^2-1)/((q:ℂ)-1)=(N:ℂ) := by
    apply (div_eq_iff hq0).mpr
    have hqCast : ((q-1 : ℕ) : ℂ) = (q:ℂ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
    have hxCast : ((x^2-1 : ℕ) : ℂ) = (x:ℂ)^2-1 := by
      rw [Nat.cast_sub hxSq1,Nat.cast_pow,Nat.cast_one]
    have hEq : ((q:ℂ)-1)*(N:ℂ) = (x:ℂ)^2-1 := by
      calc
        _ = (((q-1)*N : ℕ) : ℂ) := by rw [Nat.cast_mul,hqCast]
        _ = ((x^2-1 : ℕ) : ℂ) := congrArg (fun k : ℕ => (k:ℂ)) hN
        _ = _ := hxCast
    exact hEq.symm.trans (mul_comm _ _)
  have hspec' : (D:ℂ)=((x:ℂ)^2-1)/((q:ℂ)-1)-1 ∨
    2*(D:ℂ)=((x:ℂ)^2-1)/((q:ℂ)-1)-1+(x:ℂ) ∨
    2*(D:ℂ)=((x:ℂ)^2-1)/((q:ℂ)-1)-1-(x:ℂ) := by
    simpa only [q,x,D,Nat.cast_pow,Nat.cast_ofNat] using hspec
  rw [hNc] at hspec'
  rcases hspec' with h|h|h
  · have h' := congrArg Complex.re h
    simp at h'
    exact (by linarith [show (N:ℝ)≤D by exact_mod_cast hND])
  · have h' := congrArg Complex.re h
    simp at h'
    exact (by linarith [show (N:ℝ)≤D by exact_mod_cast hND,
      show (x:ℝ)≤N by exact_mod_cast hxN])
  · have h' := congrArg Complex.re h
    simp at h'
    exact (by linarith [show (N:ℝ)≤D by exact_mod_cast hND,
      show (0:ℝ)≤x by positivity])

/-- All even extension fields and all ranks are excluded at complex
degree at least (2^{14}) for the actual moment-three action. -/
theorem no_psp_even_extension_socle_of_moment_three_general
    {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^14 ≤ Fintype.card ι)
    (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a f : ℕ} (hf : 2 ≤ f) (hK : LieModel A.simpleSubgroup .PSp a 2 f) : False := by
  have ha : 2 ≤ a := hK.admissible.2.2.1
  by_cases ha₂ : a=2
  · exact no_psp_even_extension_socle_of_moment_three_large ρ hρ hd B hB0 hB hm A hf (Or.inl ha₂) hK
  · exact no_psp_even_extension_socle_of_moment_three_all_degrees (a := a) (f := f) ρ hρ (by omega)
      B hB0 hB hm A (by omega) hf hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
