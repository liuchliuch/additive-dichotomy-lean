import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenWeightExclusion
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpBinaryOrdinaryLarge

/-! General complex-degree fourth-moment exclusions for large even
symplectic fields and for all even extensions in rank two. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Open CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open Module Representation
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem no_small_even_psp_four_large_complex_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hd : 2^14 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)<4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {f : ℕ} (hf : 2 ≤ f) (hf4 : f ≤ 4) (hK : LieModel A.simpleSubgroup .PSp 2 2 f) :
    False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hModel := hK.statedClassicalModel_of_ne_zero (by decide)
  obtain ⟨hCard,hOut,-,-,-⟩ :=
    symplectic_model_outer_two_part_bound A.simpleSubgroup 2 2 f hModel
  have hCard' : Nat.card A.simpleSubgroup ≤ 2^40 := by
    rw [hCard]
    interval_cases f <;> decide
  have hb : A.simpleSubgroup.index ≤ 8 := by
    have h := (index_dvd_card_outer A).trans hOut
    have hgcd : Nat.gcd 2 ((2:ℕ)^f-1)=1 := by
      interval_cases f <;> decide
    rw [hgcd,mul_one] at h
    have := Nat.le_of_dvd (by omega : 0<2*f) h
    omega
  have hQ : Nat.card (G ⧸ Subgroup.center G) ≤ 2^43 := by
    rw [←A.simpleSubgroup.card_mul_index]
    exact (Nat.mul_le_mul hCard' hb).trans (by decide)
  have hM := degree_pow_four_le_moment_mul_projective_order ρ hm
  have hd' : (2:ℝ)^14≤(Fintype.card ι:ℝ) := by exact_mod_cast hd
  have hQ' : (Nat.card (G ⧸ Subgroup.center G):ℝ)≤(2:ℝ)^43 := by exact_mod_cast hQ
  have hb' : FiniteMoment.fourthMoment (fun g => (ρ g).val) *
      (Nat.card (G ⧸ Subgroup.center G):ℝ) ≤ 4*(2:ℝ)^43 :=
    (mul_le_mul_of_nonneg_right hm.le (by positivity)).trans
      (mul_le_mul_of_nonneg_left hQ' (by norm_num))
  have hn := (pow_le_pow_left₀ (by positivity) hd' 4).trans (hM.trans hb')
  norm_num at hn

/-- The actual ordinary complex representation excludes all rank-two
even extensions and all higher ranks over fields of size at least sixteen. -/
theorem no_psp_even_extension_socle_of_moment_two_large
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^14 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a f : ℕ} (hf : 2 ≤ f) (hr : a=2 ∨ 4 ≤ f)
    (hK : LieModel A.simpleSubgroup .PSp a 2 f) : False := by
  have ha : 2 ≤ a := hK.admissible.2.2.1
  by_cases hL : (3 ≤ a ∧ 4 ≤ f) ∨ 5 ≤ f
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let W := traceZeroSubrepresentation (matrixUnitHom ρ)
    have : W.toRepresentation.IsIrreducible := traceZero_irreducible ρ (by omega) hm
    exact no_large_even_psp_weighted_component ρ hρ W (by
      intro F _ _ _ r β η hη v hv
      exact even_root_weight_trace_eq_zero η hη ρ β hv)
      A (MulEquiv.refl _) ha hL hK
  · have ha₂ : a=2 := by omega
    subst a
    exact no_small_even_psp_four_large_complex_degree ρ hd (by rw [hm]; norm_num) A hf (by omega) hK

/-- The same actual exclusion for the original orthogonal or
symplectic fourth-moment-three action at arbitrary large degree. -/
theorem no_psp_even_extension_socle_of_moment_three_large
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^14 ≤ Fintype.card ι)
    (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a f : ℕ} (hf : 2 ≤ f) (hr : a=2 ∨ 4 ≤ f)
    (hK : LieModel A.simpleSubgroup .PSp a 2 f) : False := by
  have ha : 2 ≤ a := hK.admissible.2.2.1
  by_cases hL : (3 ≤ a ∧ 4 ≤ f) ∨ 5 ≤ f
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨⟨B,rfl⟩,hs⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB hm
    obtain ⟨s,hs,hTranspose⟩ : ∃ s : ℂ, (s=1 ∨ s= -1) ∧
        (B:Mat ι).transpose=s • (B:Mat ι) := by
      rcases hs with h|h
      · exact ⟨1,Or.inl rfl,by rwa [one_smul]⟩
      · exact ⟨-1,Or.inr rfl,by rwa [neg_one_smul]⟩
    let W := formFixedTracelessSubrep (matrixUnitHom ρ) B hB
    have : W.toRepresentation.IsIrreducible :=
      formFixedTraceless_irreducible_of_moment_three ρ (by omega) B hs hTranspose hB hm
    exact no_large_even_psp_weighted_component ρ hρ W (by
      intro F _ _ _ r β η hη v hv
      exact (mem_formFixedTraceless B _).mpr ⟨even_root_weight_trace_eq_zero η hη ρ β hv,
        even_root_weight_formAdjoint_fixed η ρ β B hB v⟩)
      A (MulEquiv.refl _) ha hL hK
  · have ha₂ : a=2 := by omega
    subst a
    exact no_small_even_psp_four_large_complex_degree ρ hd (by rw [hm]; norm_num) A hf (by omega) hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
