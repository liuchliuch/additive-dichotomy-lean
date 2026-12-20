import AdditiveDichotomyRebuild.NativeFiniteLocalMomentReduction
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUFormDegree
import AdditiveDichotomyRebuild.NativeDyadicSocleExclusions
import AdditiveDichotomyRebuild.NativeDihedralSymplecticSocles
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSLBinaryGeneral
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpCharacteristicTwoOrdinary
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpCharacteristicTwoSigned
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalBinaryExclusion
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeFieldExclusion
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeGeneral
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUEvenHigher
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalThreeSigned
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddFieldEvenOrthogonalFieldThreeSigned

/-! The actual large-degree alternating, linear, symplectic and
binary unitary results discharge the corresponding local classification
branches before the remaining Lie families are considered. -/
namespace AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing

open CFSG.Blueprint CFSG.Open NativeExtraspecialOperatorBasis NativeResidualAlmostSimple
open CFSG.Blueprint.NativeSporadic (SporadicRep)
open NativeFiniteFourthMomentAlmostSimple NativeDihedralSocleExtraction
open NativeClassTwoOperatorSystemRepresentatives NativeParityOrthogonalGraph
open NativeDyadicMomentDegrees SparseDegreeArithmetic

noncomputable section
set_option backward.isDefEq.respectTransparency false

def finiteMomentSocleCutoff : ℕ :=
  max ((2:ℕ)^78) (max (evenOrthogonalBoundedRankCutoff 7)
    (max (4*sporadicProjectiveOrderBound) (4*titsProjectiveOrderBound))) + 1

structure GeneralMomentSocleExclusions (S : Type) [Group S] : Prop where
  alternating : ∀ n, ¬ Nonempty (S ≃* AltGroup n)
  rankOneLinear : ∀ p f, ¬ LieModel S .PSL 2 p f
  higherLinear : ∀ n p f, 3 ≤ n → ¬ LieModel S .PSL n p f
  oddSymplectic : ∀ a p f, p ≠ 2 → ¬ LieModel S .PSp a p f
  evenSymplectic : ∀ a f, ¬ LieModel S .PSp a 2 f
  evenOrthogonal : ∀ (split : Bool) a f,
    ¬ LieModel S (if split then .POmegaPlus else .POmegaMinus) a 2 f
  rankOneUnitary : ∀ p f, ¬ LieModel S .PSU 3 p f
  higherOddUnitary : ∀ n p f, 4 ≤ n → p ≠ 2 → ¬ LieModel S .PSU n p f
  higherEvenUnitaryExtension : ∀ n f, 4 ≤ n → 2 ≤ f → ¬ LieModel S .PSU n 2 f
  oddOrthogonal : ∀ a p f, ¬ LieModel S .POmegaOdd a p f
  oddFieldEvenOrthogonal : ∀ (split : Bool) a p f, p ≠ 2 →
    ¬ LieModel S (if split then .POmegaPlus else .POmegaMinus) a p f
  sporadic : ¬ SporadicRep S

/-- The local classification left after processing the proved families.
The ordinary residual also excludes the binary unitary Weil case. -/
structure LocalAlmostSimpleRemainingAbove (cutoff : ℕ) : Prop where
  unitary : ∀ {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ), Function.Injective ρ → cutoff ≤ Fintype.card ι →
    BigWireAlternating (sectorImage (matrixUnitHom ρ)) →
    FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 → (A : AlmostSimpleMomentImage ρ) →
    GeneralMomentSocleExclusions A.projectiveGroup.simpleSubgroup →
    (∀ n, ¬ LieModel A.projectiveGroup.simpleSubgroup .PSU n 2 1) →
    False
  form : ∀ {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ), Function.Injective ρ → cutoff ≤ Fintype.card ι →
    BigWireAlternating (sectorImage (matrixUnitHom ρ)) →
    FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 →
    ∀ T : Mat ι, T ≠ 0 → (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) →
    (A : AlmostSimpleMomentImage ρ) → GeneralMomentSocleExclusions A.projectiveGroup.simpleSubgroup →
    (∀ n, ¬ LieModel A.projectiveGroup.simpleSubgroup .PSU n 2 1) → False

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

theorem generalMomentSocleExclusions_of_no_oddSymplectic
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : finiteMomentSocleCutoff ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (hSp : ∀ a p f, p ≠ 2 → ¬ LieModel A.simpleSubgroup .PSp a p f) :
    GeneralMomentSocleExclusions A.simpleSubgroup := by
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by
    rcases hm with h | ⟨_,_,_,h⟩ <;> rw [h] <;> norm_num
  unfold finiteMomentSocleCutoff at hd
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  refine ⟨?_,?_,?_,hSp,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro n ⟨e⟩
    rcases hm with h | ⟨T,hT,hPr,h⟩
    · exact no_alternating_socle_of_large_moment_two ρ hρ h (by omega) A e
    · exact no_alternating_socle_of_large_moment_three_of_tensor ρ hρ h (by omega) T hT hPr A e
  · intro p f h
    exact no_psl_two_socle_of_small_fourth_moment ρ hρ hlt (by omega) A h
  · intro n p f hn h
    have hp := h.admissible.1
    have hf := h.admissible.2.1
    have hq₂ : 2 ≤ p^f := by
      have hpow := Nat.pow_le_pow_right hp.pos (show 1 ≤ f by omega)
      rw [pow_one] at hpow
      exact hp.two_le.trans hpow
    by_cases hq : p^f=2
    · have hP : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (show p ∣ 2 by rw [← hq]; exact dvd_pow_self p (by omega))
      subst p
      have hF : f=1 := Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))
        (hq.trans (pow_one 2).symm)
      subst f
      rcases hm with h₂ | ⟨T,hT,hPr,h₃⟩
      · exact no_higher_binary_psl_of_general_moment_two ρ hρ (by omega) h₂ A hn h
      · exact no_higher_binary_psl_of_general_moment_three ρ hρ (by omega) T hT hPr h₃ A hn h
    · have hq' : 3 ≤ p^f := by omega
      rcases hm with h₂ | ⟨T,hT,hPr,h₃⟩
      · exact no_higher_psl_of_general_moment_two ρ hρ (by omega) h₂ A hn hq' h
      · exact no_higher_psl_of_general_moment_three_field_ge_three ρ hρ (by omega) T hT hPr h₃ A hn hq' h
  · intro a f h
    rcases hm with h₂ | ⟨T,hT,hPr,h₃⟩
    · exact no_psp_characteristic_two_socle_of_moment_two_large ρ hρ (by omega) h₂ A h
    · exact no_psp_characteristic_two_socle_of_moment_three_large ρ hρ (by omega) T hT hPr h₃ A h
  · intro split a f h
    exact no_even_orthogonal_socle_of_fourthMoment ρ hρ A (by omega) h hm
  · intro p f h
    rcases hm with h₂ | ⟨T,hT,hPr,h₃⟩
    · exact no_psu_three_socle_of_general_moment_two ρ hρ (by omega) h₂ A h
    · exact no_psu_three_socle_of_general_moment_three ρ hρ (by omega) T hT hPr h₃ A h
  · intro n p f hn hp h
    exact PSUOddHigher.no_odd_psu_higher_socle_of_both_moments_of_degree_ge_102
      ρ hρ (by omega) A hn hp h hm
  · intro n f hn hf h
    have hq : 4 ≤ 2^f := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hf
    exact PSUEvenHigher.no_even_psu_higher_socle_of_both_moments ρ hρ (by omega) A hn hq h hm
  · intro a p f h
    rcases hm with h₂ | ⟨T,hT,hPr,h₃⟩
    · exact no_odd_orthogonal_socle_of_general_moment_two ρ hρ A (by omega) h h₂
    · exact no_odd_orthogonal_socle_of_general_moment_three ρ hρ A (by omega) h T hT hPr h₃
  · intro split a p f hp₂ h
    exact no_odd_field_even_orthogonal_socle_of_general_moments ρ hρ A split hp₂ (by omega) h hm
  · exact no_sporadic_socle_of_small_fourth_moment ρ hlt (by omega) A (MulEquiv.refl _)

private theorem odd_symplectic_moment_two_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^14 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a p f : ℕ} (hp : p ≠ 2) (h : LieModel A.simpleSubgroup .PSp a p f) :
    OddBaseWeilDegree .unitary (Fintype.card ι) := by
  have ha := h.admissible.2.2.1
  have hRefl := MulEquiv.refl A.simpleSubgroup
  rcases psp_odd_field_order_cases h.admissible.1 hp h.admissible.2.1 with ⟨rfl,hq⟩ | hq
  · rcases hq with rfl | rfl
    · by_cases ha₃ : 3 ≤ a
      · rcases psp_three_moment_two_exact_degree ρ hρ (by omega) hm A hRefl ha₃ h with hD | hD
        · exact ⟨a,by omega,1,Or.inl rfl,hD⟩
        · exact ⟨a,by omega,-1,Or.inr rfl,by simpa only [sub_eq_add_neg] using hD⟩
      · obtain rfl : a = 2 := by omega
        exact (no_psp_four_of_large_degree ρ (by rw [hm]; norm_num) hd A (Or.inl rfl) h).elim
    · exact (no_psp_prime_five_socle_of_moment_two ρ hρ (by omega) hm A hRefl ha h).elim
  · exact (no_psp_odd_field_socle_of_moment_two ρ hρ (by omega) hm A hRefl ha
      h.admissible.1 hp h.admissible.2.1 hq h).elim

private theorem odd_symplectic_moment_three_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^14 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (T : Mat ι) (hT : T ≠ 0) (hPr : ∀ g, (ρ g).val*T*(ρ g).val.transpose = T)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a p f : ℕ} (hp : p ≠ 2) (h : LieModel A.simpleSubgroup .PSp a p f) :
    OddBaseWeilDegree .orthogonal (Fintype.card ι) ∨ OddBaseWeilDegree .symplectic (Fintype.card ι) := by
  have ha := h.admissible.2.2.1
  have hRefl := MulEquiv.refl A.simpleSubgroup
  rcases psp_odd_field_order_cases h.admissible.1 hp h.admissible.2.1 with ⟨rfl,hq⟩ | hq
  · rcases hq with rfl | rfl
    · by_cases ha₃ : 3 ≤ a
      · exact (no_psp_three_socle_of_moment_three ρ hρ (by omega) T hT hPr hm A hRefl ha₃ h).elim
      · obtain rfl : a = 2 := by omega
        exact (no_psp_four_of_large_degree ρ (by rw [hm]; norm_num) hd A (Or.inl rfl) h).elim
    · obtain ⟨_,hSign⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) T hT hPr hm
      rcases hSign with hS | hA
      · have he := psp_prime_five_moment_three_degree_of_form ρ hρ (by omega) T hT hPr
          (s := 1) (Or.inl rfl) (by simpa only [Int.cast_one,one_smul] using hS) hm A hRefl ha h
        exact Or.inl ⟨a,ha,he⟩
      · have he := psp_prime_five_moment_three_degree_of_form ρ hρ (by omega) T hT hPr
          (s := -1) (Or.inr rfl) (by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using hA)
          hm A hRefl ha h
        exact Or.inr ⟨a,ha,by simpa only [sub_eq_add_neg] using he⟩
  · exact (no_psp_odd_field_socle_of_moment_three ρ hρ (by omega) T hT hPr hm A hRefl ha
      h.admissible.1 hp h.admissible.2.1 hq h).elim

private theorem binary_unitary_rank_large
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hd : 2^14 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {n : ℕ}
    (h : LieModel A.simpleSubgroup .PSU n 2 1) : 8 ≤ n := by
  have hn4 : 4 ≤ n := by
    obtain ⟨_,_,hn,he⟩ := h.admissible
    by_contra! hsmall
    exact he (Prod.ext (by omega) rfl)
  by_contra! hsmall
  exact no_small_psu_two_socle_of_small_fourth_moment ρ hm hd A
    (MulEquiv.refl _) hn4 (by omega) h

/-- At an ordinary Weil width where odd-base degrees have been removed,
the socle of the actual almost-simple action is the binary unitary
socle, with the precise degree of the original representation. -/
theorem actual_binary_unitary_socle_of_moment_two {cutoff : ℕ}
    (remaining : LocalAlmostSimpleRemainingAbove cutoff)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : max cutoff finiteMomentSocleCutoff ≤ Fintype.card ι)
    (hAlt : BigWireAlternating (sectorImage (matrixUnitHom ρ)))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleMomentImage ρ) (hOdd : ¬ OddBaseWeilDegree .unitary (Fintype.card ι)) :
    ∃ n : ℕ, 8 ≤ n ∧ LieModel A.projectiveGroup.simpleSubgroup .PSU n 2 1 ∧
      3*(Fintype.card ι : ℤ) = (2:ℤ)^n-(-1:ℤ)^n := by
  let B := A.projectiveGroup
  have hC : finiteMomentSocleCutoff ≤ Fintype.card ι := (le_max_right _ _).trans hd
  have hd' : 2^14 ≤ Fintype.card ι := by unfold finiteMomentSocleCutoff at hC; omega
  have hSp (a p f : ℕ) (hp : p ≠ 2) : ¬ LieModel B.simpleSubgroup .PSp a p f :=
    fun h => hOdd (odd_symplectic_moment_two_degree ρ hρ hd' hm B hp h)
  have hU : ∃ n, LieModel B.simpleSubgroup .PSU n 2 1 := by
    by_contra h
    exact remaining.unitary ρ hρ ((le_max_left _ _).trans hd) hAlt hm A
      (generalMomentSocleExclusions_of_no_oddSymplectic ρ hρ hC (Or.inl hm) B hSp)
      (fun n hn => h ⟨n,hn⟩)
  obtain ⟨n,hn⟩ := hU
  have hn8 := binary_unitary_rank_large ρ hd' (by rw [hm]; norm_num) B hn
  exact ⟨n,hn8,hn,psu_two_moment_two_exact_degree ρ hρ (by omega) hm B (MulEquiv.refl _) hn8 hn⟩

/-- At a form-preserving Weil width where the odd-base cases have been
removed, retain the actual binary unitary socle and the actual form sign. -/
theorem actual_binary_unitary_socle_of_moment_three {cutoff : ℕ}
    (remaining : LocalAlmostSimpleRemainingAbove cutoff)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : max cutoff finiteMomentSocleCutoff ≤ Fintype.card ι)
    (hAlt : BigWireAlternating (sectorImage (matrixUnitHom ρ)))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (T : Mat ι) (hT : T ≠ 0) (hPr : ∀ g, (ρ g).val*T*(ρ g).val.transpose = T)
    (A : AlmostSimpleMomentImage ρ)
    (hOdd : ¬ (OddBaseWeilDegree .orthogonal (Fintype.card ι) ∨
      OddBaseWeilDegree .symplectic (Fintype.card ι))) :
    ∃ n : ℕ, 8 ≤ n ∧ LieModel A.projectiveGroup.simpleSubgroup .PSU n 2 1 ∧
      T.transpose = ((-1:ℂ)^n) • T ∧
      3*(Fintype.card ι : ℤ) = (2:ℤ)^n+2*(-1:ℤ)^n := by
  let B := A.projectiveGroup
  have hC : finiteMomentSocleCutoff ≤ Fintype.card ι := (le_max_right _ _).trans hd
  have hd' : 2^14 ≤ Fintype.card ι := by unfold finiteMomentSocleCutoff at hC; omega
  have hSp (a p f : ℕ) (hp : p ≠ 2) : ¬ LieModel B.simpleSubgroup .PSp a p f :=
    fun h => hOdd (odd_symplectic_moment_three_degree ρ hρ hd' hm T hT hPr B hp h)
  have hU : ∃ n, LieModel B.simpleSubgroup .PSU n 2 1 := by
    by_contra h
    exact remaining.form ρ hρ ((le_max_left _ _).trans hd) hAlt hm T hT hPr A
      (generalMomentSocleExclusions_of_no_oddSymplectic ρ hρ hC (Or.inr ⟨T,hT,hPr,hm⟩) B hSp)
      (fun n hn => h ⟨n,hn⟩)
  obtain ⟨n,hn⟩ := hU
  have hn8 := binary_unitary_rank_large ρ hd' (by rw [hm]; norm_num) B hn
  exact ⟨n,hn8,hn,psu_two_moment_three_exact_degree_of_actual_form ρ hρ (by omega)
    T hT hPr hm B (MulEquiv.refl _) hn8 hn⟩

/-- The remaining numerical theorem excludes the symplectic families,
binary unitary moment two, and the other excluded
groups of `GeneralMomentSocleExclusions`. -/
theorem local_almostSimple_moment_classification_of_remaining {cutoff : ℕ}
    (C : LocalAlmostSimpleRemainingAbove cutoff) :
    LocalAlmostSimpleMomentClassificationAbove (max cutoff finiteMomentSocleCutoff) := by
  constructor
  · intro G ι _ _ _ _ ρ hρ hd hAlt hm A
    let B := A.projectiveGroup
    have hC := (le_max_right _ _).trans hd
    have hd' : 2^14 ≤ Fintype.card ι := by unfold finiteMomentSocleCutoff at hC; omega
    by_cases hSp : ∃ a p f, p ≠ 2 ∧ LieModel B.simpleSubgroup .PSp a p f
    · obtain ⟨a,p,f,hp,h⟩ := hSp
      exact Or.inl (odd_symplectic_moment_two_degree ρ hρ hd' hm B hp h)
    by_cases hU : ∃ n, LieModel B.simpleSubgroup .PSU n 2 1
    · obtain ⟨n,h⟩ := hU
      have hn8 := binary_unitary_rank_large ρ hd' (by rw [hm]; norm_num) B h
      exact Or.inr (Or.inl ⟨n,by change 4 ≤ n; omega,-((-1:ℤ)^n),rfl,by
        simpa only [sub_eq_add_neg] using psu_two_moment_two_exact_degree ρ hρ (by omega)
          hm B (MulEquiv.refl _) hn8 h⟩)
    exact (C.unitary ρ hρ ((le_max_left _ _).trans hd) hAlt hm A
      (generalMomentSocleExclusions_of_no_oddSymplectic ρ hρ hC (Or.inl hm) B
        (fun a p f hp h => hSp ⟨a,p,f,hp,h⟩)) (fun n h => hU ⟨n,h⟩)).elim
  · intro G ι _ _ _ _ ρ hρ hd hAlt hm T hT hPr A
    let B := A.projectiveGroup
    have hC := (le_max_right _ _).trans hd
    have hd' : 2^14 ≤ Fintype.card ι := by unfold finiteMomentSocleCutoff at hC; omega
    by_cases hSp : ∃ a p f, p ≠ 2 ∧ LieModel B.simpleSubgroup .PSp a p f
    · obtain ⟨a,p,f,hp,h⟩ := hSp
      exact (odd_symplectic_moment_three_degree ρ hρ hd' hm T hT hPr B hp h).imp Or.inl Or.inl
    by_cases hU : ∃ n, LieModel B.simpleSubgroup .PSU n 2 1
    · obtain ⟨n,h⟩ := hU
      have hn8 := binary_unitary_rank_large ρ hd' (by rw [hm]; norm_num) B h
      have hD := (psu_two_moment_three_exact_degree_of_actual_form ρ hρ (by omega) T hT hPr
        hm B (MulEquiv.refl _) hn8 h).2
      rcases Nat.even_or_odd n with hEven | hOdd
      · exact Or.inl (Or.inr (Or.inl ⟨n,by change 4 ≤ n; omega,2,⟨hEven,rfl⟩,
          by simpa only [hEven.neg_one_pow,mul_one] using hD⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨n,by change 5 ≤ n; omega,-2,⟨hOdd,rfl⟩,
          by simpa only [hOdd.neg_one_pow,mul_neg,mul_one] using hD⟩))
    exact (C.form ρ hρ ((le_max_left _ _).trans hd) hAlt hm T hT hPr A
      (generalMomentSocleExclusions_of_no_oddSymplectic ρ hρ hC (Or.inr ⟨T,hT,hPr,hm⟩) B
        (fun a p f hp h => hSp ⟨a,p,f,hp,h⟩)) (fun n h => hU ⟨n,h⟩)).elim

end
end AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing
