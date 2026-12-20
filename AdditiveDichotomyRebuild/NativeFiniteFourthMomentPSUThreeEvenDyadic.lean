import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreePrimeToDegree
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeEvenCover
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeEvenDyadicProjection

/-! In a dyadic representation the characteristic-two root average
is nonscalar as well, so the entire even-field unitary rank-one family
is absent from both original fourth-moment branches. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativeClassTwoOperatorSystemRepresentatives
open NativeExtraspecialOperatorBasis NativePauliMomentOrbits Module Representation

noncomputable section
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

theorem no_even_psu_three_socle_of_dyadic_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    {j : ℕ} (hj : 4 ≤ j) (hD : Fintype.card ι = 2^j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {f : ℕ} (hM : LieModel A.simpleSubgroup .PSU 3 2 f) : False := by
  have hd : 16 ≤ Fintype.card ι := by
    rw [hD]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  have hf₂ : 2 ≤ f := by
    obtain ⟨_,hf,_,hne⟩ := hM.admissible
    by_contra! hlt
    obtain rfl : f = 1 := by omega
    exact hne (by decide)
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F,hField,h,⟨e⟩⟩ := nonempty_psu_three_hyp_model A hM
  let : Field F := hField
  let : Finite F := h.finite
  let : Fintype F := Fintype.ofFinite F
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : CharP F 2 := charP_of_card_eq_prime_pow (f := f*2)
    (by rw [← Nat.card_eq_fintype_card,h.card_eq_sq,←pow_mul])
  let : Fintype (Multiplicative h.traceZero) := Fintype.ofFinite _
  have hc := psu_three_socleLift_kernel_coprime_two A hM
  have hnsc := psuThreeRootAverage_not_scalar A h e hc ρ hρ
    (psu_three_root_invariants_ne_bot_even_dyadic A h e hc ρ hf₂ hD)
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have hW : 1 < finrank ℂ W.toSubmodule := by
    change 1 < finrank ℂ (TraceZero ι)
    rw [finrank_traceZero]
    have := Nat.pow_le_pow_left hd 2
    omega
  have hdim := psu_three_projection_finrank_of_not_scalar A h e hc ρ hnsc
    W (traceZero_irreducible ρ (by omega) hm) hW (fun _ => (traceFree _).property)
  change finrank ℂ (TraceZero ι) = (2^f)^3 at hdim
  rw [finrank_traceZero,←pow_mul] at hdim
  exact no_traceless_square_prime_power (by omega) h.prime hdim

theorem no_even_psu_three_socle_of_dyadic_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    {j : ℕ} (hj : 4 ≤ j) (hD : Fintype.card ι = 2^j) (B : Mat ι) (hB₀ : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {f : ℕ} (hM : LieModel A.simpleSubgroup .PSU 3 2 f) : False := by
  have hd : 16 ≤ Fintype.card ι := by
    rw [hD]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  have hf₂ : 2 ≤ f := by
    obtain ⟨_,hf,_,hne⟩ := hM.admissible
    by_contra! hlt
    obtain rfl : f = 1 := by omega
    exact hne (by decide)
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨T,rfl⟩,hs⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB₀ hB hm
  obtain ⟨s,hS,hsB⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (T : Mat ι).transpose = s • (T : Mat ι) := by
    rcases hs with h | h
    · exact ⟨1,Or.inl rfl,by simpa only [one_smul] using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_smul] using h⟩
  obtain ⟨F,hField,h,⟨e⟩⟩ := nonempty_psu_three_hyp_model A hM
  let : Field F := hField
  let : Finite F := h.finite
  let : Fintype F := Fintype.ofFinite F
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : CharP F 2 := charP_of_card_eq_prime_pow (f := f*2)
    (by rw [← Nat.card_eq_fintype_card,h.card_eq_sq,←pow_mul])
  let : Fintype (Multiplicative h.traceZero) := Fintype.ofFinite _
  have hc := psu_three_socleLift_kernel_coprime_two A hM
  have hnsc := psuThreeRootAverage_not_scalar A h e hc ρ hρ
    (psu_three_root_invariants_ne_bot_even_dyadic A h e hc ρ hf₂ hD)
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) T hB
  have hWi : W.toRepresentation.IsIrreducible :=
    formFixedTraceless_irreducible_of_moment_three ρ (by omega) T hS hsB hB hm
  have hW : 1 < finrank ℂ W.toSubmodule :=
    one_lt_finrank_formFixedTraceless T (by omega) hS hsB
  have hdim := psu_three_projection_finrank_of_not_scalar A h e hc ρ hnsc W hWi hW (fun x => by
    exact (mem_formFixedTraceless _ _).mpr
      ⟨(traceFree _).property,psuThreeRootAverage_formAdjoint A h e hc ρ T hB x⟩)
  have hs₂ : s^2 = 1 := by rcases hS with rfl | rfl <;> norm_num
  have hC := finrank_formFixedTraceless T hs₂ hsB
  change (finrank ℂ W.toSubmodule : ℂ) = _ at hC
  rw [hdim,Nat.cast_pow,Nat.cast_pow,←pow_mul] at hC
  exact no_form_fixed_traceless_prime_power (by omega) h.prime hS hC.symm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
