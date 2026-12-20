import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreePrimeToDegreeProjection
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentSoclePrimeKernel
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeDegreeArithmetic

/-! The actual PSU(3) orbit excludes prime-to-defining-prime degrees
in the ordinary and both bilinear-form fourth-moment cases. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open NativeResidualAlmostSimple NativeClassTwoOperatorSystemRepresentatives
open NativeExtraspecialOperatorBasis NativePauliMomentOrbits Module Representation

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Faithful moment-two images of degree at least five that is prime
to the defining prime have no PSU(3) simple socle. -/
theorem no_psu_three_socle_of_prime_to_degree_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hd : 5 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hnd : ¬ p ∣ Fintype.card ι) (hM : LieModel A.simpleSubgroup .PSU 3 p f) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F,hField,h,⟨e⟩⟩ := nonempty_psu_three_hyp_model A hM
  let : Field F := hField
  let : Finite F := h.finite
  let : Fintype F := Fintype.ofFinite F
  let : Fact p.Prime := ⟨h.prime⟩
  let : CharP F p := charP_of_card_eq_prime_pow (f := f*2)
    (by rw [← Nat.card_eq_fintype_card,h.card_eq_sq,←pow_mul])
  let : Fintype (Multiplicative h.traceZero) := Fintype.ofFinite _
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hm]; norm_num
  have hc := socleLift_kernel_coprime_of_degree ρ hρ hlt A h.prime
    (h.prime.coprime_iff_not_dvd.mpr hnd)
  have hnsc := psuThreeRootAverage_not_scalar A h e hc ρ hρ
    (psu_three_root_invariants_ne_bot_of_not_dvd A h e hc ρ hnd)
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have hW : 1 < finrank ℂ W.toSubmodule := by
    change 1 < finrank ℂ (TraceZero ι)
    rw [finrank_traceZero]
    have := Nat.pow_le_pow_left hd 2
    omega
  have hdim := psu_three_projection_finrank_of_not_scalar A h e hc ρ hnsc
    W (traceZero_irreducible ρ (by omega) hm) hW (fun _ => (traceFree _).property)
  change finrank ℂ (TraceZero ι) = (p^f)^3 at hdim
  rw [finrank_traceZero,←pow_mul] at hdim
  exact no_traceless_square_prime_power hd h.prime hdim

theorem no_form_fixed_traceless_prime_power
    {d p r : ℕ} (hd : 9 ≤ d) (hp : p.Prime) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (he : (d : ℂ) * ((d : ℂ) + s) / 2 - 1 = (p : ℂ)^r) : False := by
  rcases hs with rfl | rfl
  · have hn : 2*(p:ℂ)^r + 2 = (d:ℂ) * ((d:ℂ) + 1) := by linear_combination -2*he
    have hn' : 2*p^r + 2 = d*(d+1) := by exact_mod_cast hn
    have htri : d*(d+1)/2-1 = p^r := by rw [← hn']; omega
    exact no_symmetric_traceless_square_prime_power (by omega) hp htri
  · have hn : 2*(p:ℂ)^r + 2 = (d:ℂ) * ((d:ℂ) - 1) := by linear_combination -2*he
    have hcast : ((d-1 : ℕ) : ℂ) = (d:ℂ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    rw [← hcast] at hn
    have hn' : 2*p^r + 2 = d*(d-1) := by exact_mod_cast hn
    have hprod : (d-1)*(d-1+1) = d*(d-1) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d),mul_comm]
    have htri : (d-1)*(d-1+1)/2-1 = p^r := by rw [hprod,← hn']; omega
    exact no_symmetric_traceless_square_prime_power (by omega) hp htri

/-- Faithful moment-three images of degree at least nine that is prime
to the defining prime have no PSU(3) socle, for either tensor sign. -/
theorem no_psu_three_socle_of_prime_to_degree_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (hd : 9 ≤ Fintype.card ι) (B : Mat ι) (hB₀ : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hnd : ¬ p ∣ Fintype.card ι) (hM : LieModel A.simpleSubgroup .PSU 3 p f) : False := by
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
  let : Fact p.Prime := ⟨h.prime⟩
  let : CharP F p := charP_of_card_eq_prime_pow (f := f*2)
    (by rw [← Nat.card_eq_fintype_card,h.card_eq_sq,←pow_mul])
  let : Fintype (Multiplicative h.traceZero) := Fintype.ofFinite _
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hm]; norm_num
  have hc := socleLift_kernel_coprime_of_degree ρ hρ hlt A h.prime
    (h.prime.coprime_iff_not_dvd.mpr hnd)
  have hnsc := psuThreeRootAverage_not_scalar A h e hc ρ hρ
    (psu_three_root_invariants_ne_bot_of_not_dvd A h e hc ρ hnd)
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
  exact no_form_fixed_traceless_prime_power hd h.prime hS hC.symm

private theorem odd_prime_not_dvd_dyadic {p : ℕ}
    (hp : p.Prime) (hp₂ : p ≠ 2) (k : ℕ) : ¬ p ∣ (2:ℕ)^k := by
  intro h
  exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))

/-- The entire odd-field PSU(3) family is excluded from the dyadic
moment-two branch. -/
theorem no_odd_psu_three_socle_of_dyadic_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    {k : ℕ} (hk : 4 ≤ k) (hd : Fintype.card ι = 2^k)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {p f : ℕ}
    (hp₂ : p ≠ 2) (hM : LieModel A.simpleSubgroup .PSU 3 p f) : False := by
  have h₁₆ : 16 ≤ Fintype.card ι := by
    rw [hd]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
  exact no_psu_three_socle_of_prime_to_degree_moment_two ρ hρ hm (by omega) A
    (hd.symm ▸ odd_prime_not_dvd_dyadic hM.admissible.1 hp₂ k) hM

/-- The entire odd-field PSU(3) family is excluded from the dyadic
moment-three branch, for both symmetric and alternating tensors. -/
theorem no_odd_psu_three_socle_of_dyadic_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    {k : ℕ} (hk : 4 ≤ k) (hd : Fintype.card ι = 2^k)
    (B : Mat ι) (hB₀ : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {p f : ℕ}
    (hp₂ : p ≠ 2) (hM : LieModel A.simpleSubgroup .PSU 3 p f) : False := by
  have h₁₆ : 16 ≤ Fintype.card ι := by
    rw [hd]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
  exact no_psu_three_socle_of_prime_to_degree_moment_three ρ hρ hm (by omega) B hB₀ hB A
    (hd.symm ▸ odd_prime_not_dvd_dyadic hM.admissible.1 hp₂ k) hM

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
