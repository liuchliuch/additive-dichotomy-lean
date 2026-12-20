import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpBinarySignedSameRank
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpBinarySignedDegree
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixedIrreducible

/-! The actual binary symplectic socle exclusion at high dyadic
fourth-moment-three degrees. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem binary_psp_rank_three_no_large_dyadic
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    {j : ℕ} (hj : 6 ≤ j) (hd : Fintype.card ι=2^j)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (hK : LieModel A.simpleSubgroup .PSp 3 2 1) : False := by
  have hd₀ : 0 < Fintype.card ι := by rw [hd]; positivity
  have : Nonempty ι := Fintype.card_pos_iff.mp hd₀
  have hQ := psp_binary_actual_projective_eq_socle A (MulEquiv.refl _)
    (by decide : 3 ≤ (3 : ℕ)) hK
  have hOrder : Nat.card (G ⧸ Subgroup.center G)=1451520 := by
    rw [← Subgroup.card_top,← hQ]
    have ho := (symplectic_model_outer_two_part_bound A.simpleSubgroup 3 2 1
      (hK.statedClassicalModel_of_ne_zero (by decide))).1
    rw [ho]
    decide
  have h := degree_pow_four_le_moment_mul_projective_order ρ (by rw [hm]; norm_num)
  rw [hm,hOrder,hd,Nat.cast_pow,Nat.cast_ofNat] at h
  have hlo : (2:ℝ)^6 ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) hj
  have hn := (pow_le_pow_left₀ (by positivity) hlo 4).trans h
  norm_num at hn

/-- Full binary symplectic exclusion for the actual form-preserving
dyadic image above the finite rank-three degree bound. -/
theorem no_psp_binary_socle_of_moment_three_dyadic
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 6 ≤ j) (hd : Fintype.card ι = 2^j)
    (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a : ℕ} (hK : LieModel A.simpleSubgroup .PSp a 2 1) : False := by
  have ha : 3 ≤ a := by
    have he := hK.admissible.2.2.1
    by_contra! hh
    obtain rfl : a=2 := by omega
    exact hK.admissible.2.2.2 rfl
  by_cases h₃ : a=3
  · subst a
    exact binary_psp_rank_three_no_large_dyadic ρ hj hd hm A hK
  have hd₈ : 8 ≤ Fintype.card ι := by
    rw [hd]
    exact (by decide : 8 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨u,rfl⟩,hsgn⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB hm
  obtain ⟨s,hs,hsB⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧
      (u:Mat ι).transpose=(s:ℂ) • (u:Mat ι) := by
    rcases hsgn with h|h
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one,one_smul] using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using h⟩
  have hsC : (s:ℂ)=1 ∨ (s:ℂ)= -1 := by rcases hs with rfl|rfl <;> norm_num
  have hsC2 : (s:ℂ)^2=1 := by rcases hs with rfl|rfl <;> norm_num
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) u hB
  have : IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ (by omega) u hsC hsB hB hm
  have hdim : (finrank ℂ W.toSubmodule:ℂ) =
      (Fintype.card ι:ℂ)*((Fintype.card ι:ℂ)+(s:ℂ))/2-1 := finrank_formFixedTraceless u hsC2 hsB
  have hW : 2 < finrank ℂ W.toSubmodule := by
    have hc : 2*((finrank ℂ W.toSubmodule:ℂ)+1)=(Fintype.card ι:ℂ)*((Fintype.card ι:ℂ)+(s:ℂ)) := by
      rw [hdim]
      ring
    have hI : 2*((finrank ℂ W.toSubmodule:ℤ)+1) =
        (Fintype.card ι:ℤ)*((Fintype.card ι:ℤ)+s) := by exact_mod_cast hc
    have hd' : (8:ℤ) ≤ (Fintype.card ι:ℤ) := by exact_mod_cast hd₈
    have he' : (7:ℤ) ≤ (Fintype.card ι:ℤ)+s := by rcases hs with rfl|rfl <;> omega
    have hmin := mul_le_mul hd' he' (by norm_num : (0:ℤ) ≤ 7) (by omega : 0 ≤ (Fintype.card ι:ℤ))
    omega
  have hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule := by
    intro F _ _ a β v
    change (traceFree (rootAverage ρ β v)).val ∈ formFixedTraceless u
    apply (mem_formFixedTraceless u _).mpr
    refine ⟨(traceFree _).property,?_⟩
    have hA : formAdjoint u (rootAverage ρ β v)=rootAverage ρ β v := by
      let z := matrixUnitHom ρ
      have hterm (t : F) : formAdjoint u (ρ (β (spTransvection v t))).val =
          (ρ (β (spTransvection v (-t)))).val := by
        change formAdjoint u (z (β (spTransvection v t)):Mat ι) =
          (z (β (spTransvection v (-t))):Mat ι)
        rw [formAdjoint_representation z u hB,←map_inv β,spTransvection_inv]
      unfold rootAverage
      simp only [map_smul,map_sum,hterm]
      congr 1
      exact Function.Bijective.sum_comp (Equiv.neg F).bijective
        (fun t : F => (ρ (β (spTransvection v t))).val)
    let M := rootAverage ρ β v
    change formAdjoint u (M-(Matrix.trace M/(Fintype.card ι:ℂ)) • 1) =
      M-(Matrix.trace M/(Fintype.card ι:ℂ)) • 1
    rw [map_sub,map_smul,formAdjoint_one,show formAdjoint u M = M from hA]
  have h := psp_binary_point_trace_cases_of_component ρ hρ W
    (by omega : 1 < finrank ℂ W.toSubmodule) hmem A
    (MulEquiv.refl _) (by omega : 4 ≤ a) hK
  rw [hdim,hd] at h
  push_cast at h
  have haj : a=j := binary_psp_signed_point_spectrum_eq_rank
    (a := a) (j := j) (by omega) (by omega) hs h
  have hWBound : 2*(finrank ℂ W.toSubmodule+1) ≤ Fintype.card ι*(Fintype.card ι+1) := by
    have hC : 2*((finrank ℂ W.toSubmodule:ℂ)+1)=(Fintype.card ι:ℂ)*((Fintype.card ι:ℂ)+(s:ℂ)) := by
      rw [hdim]
      ring
    have hI : 2*((finrank ℂ W.toSubmodule:ℤ)+1)=
        (Fintype.card ι:ℤ)*((Fintype.card ι:ℤ)+s) := by exact_mod_cast hC
    have hs₁ : s ≤ 1 := by rcases hs with rfl|rfl <;> omega
    have he : (Fintype.card ι:ℤ)*((Fintype.card ι:ℤ)+s) ≤
        (Fintype.card ι:ℤ)*((Fintype.card ι:ℤ)+1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact_mod_cast hI.trans_le he
  exact no_binary_psp_at_same_rank_dyadic_degree ρ hρ W
    (by omega : 1 < finrank ℂ W.toSubmodule) hWBound hmem A
    (by omega : 4 ≤ a) (by simpa only [haj] using hd) hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
