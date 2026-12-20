import AdditiveDichotomyRebuild.NativeBinarySiegelDegreeGeometry
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenGeneralForm

/-! Actual characteristic-two symplectic socles are incompatible with
a sufficiently large genuine moment-three action preserving a form. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Open CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem no_small_binary_psp_moment_three_large
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hd : 2^14 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a : ℕ} (ha : 3 ≤ a) (ha' : a ≤ 4) (hK : LieModel A.simpleSubgroup .PSp a 2 1) :
    False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hQ := psp_binary_actual_projective_eq_socle A (MulEquiv.refl _) ha hK
  have hOrder : Nat.card (G ⧸ Subgroup.center G) ≤ 2^40 := by
    rw [←Subgroup.card_top,←hQ]
    have ho := (symplectic_model_outer_two_part_bound A.simpleSubgroup a 2 1
      (hK.statedClassicalModel_of_ne_zero (by omega : a ≠ 0))).1
    rw [ho]
    interval_cases a <;> decide
  have h := degree_pow_four_le_moment_mul_projective_order ρ (by rw [hm]; norm_num)
  rw [hm] at h
  have hd' : (2:ℝ)^14≤(Fintype.card ι:ℝ) := by exact_mod_cast hd
  have hOrder' : (Nat.card (G ⧸ Subgroup.center G):ℝ)≤(2:ℝ)^40 := by exact_mod_cast hOrder
  have h' := (pow_le_pow_left₀ (by positivity) hd' 4).trans
    (h.trans (mul_le_mul_of_nonneg_left hOrder' (by norm_num : (0:ℝ)≤3)))
  norm_num at h'

private theorem no_binary_signed_spectrum_at_siegel_degree {a d : ℕ} (ha : 5≤a)
    (hd : 2^(2*(a-2))≤d) (s : ℂ) (hs : s=1 ∨ s= -1) :
    let x := (2:ℂ)^a
    let N := x^2-1
    let D := (d:ℂ)*((d:ℂ)+s)/2-1
    ¬ (D=N-1 ∨ 2*D=N-1+x ∨ 2*D=N-1-x) := by
  dsimp only
  let x := (2:ℝ)^a
  have hx : 2≤x := by
    dsimp [x]
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤a by omega))
  have hdx : 2*x≤(d:ℝ) := by
    have h := (Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤2*(a-2) by omega)).trans hd
    rw [pow_succ,mul_comm] at h
    simpa only [x,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (show (((2:ℕ)*(2:ℕ)^a:ℕ):ℝ)≤(d:ℝ) by exact_mod_cast h)
  have hb (t : ℝ) (ht : -1≤t) : (2*x)*(2*x-1)≤(d:ℝ)*((d:ℝ)+t) := by
    exact mul_le_mul hdx (by linarith) (by linarith) (by linarith)
  have hup : (2:ℝ)*(x^2-1)<(2*x)*(2*x-1) := by nlinarith [sq_nonneg (x-1)]
  have hupp : x^2+x<(2*x)*(2*x-1) := by nlinarith [sq_nonneg (x-1)]
  have hupm : x^2-x<(2*x)*(2*x-1) := by nlinarith [sq_nonneg (x-1)]
  obtain ⟨t,ht,hst⟩ : ∃ t : ℝ, -1≤t ∧ s=(t:ℂ) := by
    rcases hs with rfl|rfl
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨-1,le_rfl,by norm_num⟩
  rw [hst]
  rintro (h|h|h)
  · have he : (d:ℝ)*((d:ℝ)+t)=2*(x^2-1) := by
      apply Complex.ofReal_injective
      dsimp only [x]
      push_cast
      linear_combination 2*h
    linarith [hb t ht]
  · have he : (d:ℝ)*((d:ℝ)+t)=x^2+x := by
      apply Complex.ofReal_injective
      dsimp only [x]
      push_cast
      linear_combination h
    linarith [hb t ht]
  · have he : (d:ℝ)*((d:ℝ)+t)=x^2-x := by
      apply Complex.ofReal_injective
      dsimp only [x]
      push_cast
      linear_combination h
    linarith [hb t ht]

/-- An actual binary symplectic socle in rank at least five gives
incompatible upper and lower bounds in a genuine fourth-moment-three
action. Ranks three and four satisfy a uniform finite order bound. -/
theorem no_psp_binary_socle_of_moment_three_large
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^14≤Fintype.card ι)
    (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a : ℕ} (hK : LieModel A.simpleSubgroup .PSp a 2 1) : False := by
  have ha : 3≤a := by
    have he := hK.admissible.2.2.1
    by_contra! hh
    obtain rfl : a=2 := by omega
    exact hK.admissible.2.2.2 rfl
  by_cases hSmall : a≤4
  · exact no_small_binary_psp_moment_three_large ρ hd hm A ha hSmall hK
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F,_,_,hF,_,b,_,_⟩ :=
    psp_even_actual_perfect_lift A (MulEquiv.refl _) (a := a) (f := 1)
      (by omega : 2 ≤ a) le_rfl (by omega : a ≤ 3 → 2 ≤ (1 : ℕ)) hK
  rw [pow_one] at hF
  let : Fintype F := Fintype.ofFinite F
  have : CharP F 2 := finite_field_prime_power_characteristic Nat.prime_two
    (by decide : 0<1) (by simpa only [pow_one] using hF)
  let β := (socleLift A).subtype.comp b.toMonoidHom
  have hβ : Function.Injective β := Subtype.val_injective.comp b.injective
  let σ := MultiplicityBellForms.representation (ρ.comp β)
  have hσ : Function.Injective σ := by
    intro u v he
    apply hβ
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective he
  have hLower := binary_psp_degree_lower_of_faithful_siegel_action (a := a)
    hF (by omega : 2 ≤ a) σ hσ
  rw [Module.finrank_fintype_fun_eq_card] at hLower
  obtain ⟨⟨B,rfl⟩,hs⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB hm
  obtain ⟨s,hs,hTranspose⟩ : ∃ s : ℂ, (s=1 ∨ s= -1) ∧
      (B:Mat ι).transpose=s • (B:Mat ι) := by
    rcases hs with h|h
    · exact ⟨1,Or.inl rfl,by rwa [one_smul]⟩
    · exact ⟨-1,Or.inr rfl,by rwa [neg_one_smul]⟩
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) B hB
  have : W.toRepresentation.IsIrreducible :=
    formFixedTraceless_irreducible_of_moment_three ρ (by omega) B hs hTranspose hB hm
  have hW : 1 < finrank ℂ W.toSubmodule :=
    one_lt_finrank_formFixedTraceless B (by omega) hs hTranspose
  have hspec := psp_binary_point_trace_cases_of_component ρ hρ W hW
    (fun β v => formFixed_rootAverage ρ B hB β v) A (MulEquiv.refl _)
    (a := a) (by omega : 4 ≤ a) hK
  have hs2 : s^2=1 := by rcases hs with rfl|rfl <;> norm_num
  have hdim : (finrank ℂ W.toSubmodule:ℂ)=
      (Fintype.card ι:ℂ)*((Fintype.card ι:ℂ)+s)/2-1 :=
    finrank_formFixedTraceless B hs2 hTranspose
  dsimp only at hspec
  rw [hdim] at hspec
  exact no_binary_signed_spectrum_at_siegel_degree (a := a) (d := Fintype.card ι)
    (by omega : 5 ≤ a) hLower s hs hspec

/-- No characteristic-two symplectic socle occurs in a genuine
large complex fourth-moment-three representation with an actual
invariant bilinear form, of either sign. -/
theorem no_psp_characteristic_two_socle_of_moment_three_large
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^14≤Fintype.card ι)
    (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a f : ℕ} (hK : LieModel A.simpleSubgroup .PSp a 2 f) : False := by
  have hf : 0<f := hK.admissible.2.1
  by_cases hf₁ : f=1
  · subst f
    exact no_psp_binary_socle_of_moment_three_large ρ hρ hd B hB0 hB hm A hK
  · exact no_psp_even_extension_socle_of_moment_three_general ρ hρ hd B hB0 hB hm A
      (a := a) (f := f) (by omega : 2 ≤ f) hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
