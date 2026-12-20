import AdditiveDichotomyRebuild.NativePSLRootAverageOrbit
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSLOddHigher

/-! General-degree exclusion of higher-rank projective linear socles
from the original fourth-moment images. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open NativePSLRootFlagGeometry Representation Module Matrix
open scoped MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private theorem flag_ratio_le_ordinary {q a : ℚ} (hq : 3 ≤ q) (ha : 9 ≤ a) :
    ((q*a-1)/(q-1))*((a-1)/(q-1)) ≤ 3*a*(a-1)/4 := by
  have hqpos : 0 < q-1 := by linarith
  have hden : 0 < (q-1)*(q-1) := mul_pos hqpos hqpos
  rw [div_mul_div_comm]
  apply (div_le_iff₀ hden).mpr
  have hQ : 4*q ≤ 3*((q-1)*(q-1)) := by
    nlinarith [mul_nonneg (show 0 ≤ q-3 by linarith) (show 0 ≤ 3*q-1 by linarith)]
  have hProd := mul_le_mul_of_nonneg_right hQ
    (mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ a-1 by linarith))
  nlinarith

private theorem flag_ratio_le_form {q a : ℚ} (hq : 4 ≤ q) (ha : 25 ≤ a) :
    ((q*a-1)/(q-1))*((a-1)/(q-1)) ≤ 4*a*(a-1)/9 := by
  have hqpos : 0 < q-1 := by linarith
  have hden : 0 < (q-1)*(q-1) := mul_pos hqpos hqpos
  rw [div_mul_div_comm]
  apply (div_le_iff₀ hden).mpr
  have hQ : 9*q ≤ 4*((q-1)*(q-1)) := by
    nlinarith [mul_nonneg (show 0 ≤ q-4 by linarith) (show 0 ≤ 4*q-1 by linarith)]
  have hProd := mul_le_mul_of_nonneg_right hQ
    (mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ a-1 by linarith))
  nlinarith

private theorem flag_bound_lt_ordinary {q a d : ℚ} (hq : 3 ≤ q) (ha : 9 ≤ a)
    (hd : a-1 ≤ d) :
    ((q*a-1)/(q-1))*((a-1)/(q-1)) < d^2-1 := by
  apply (flag_ratio_le_ordinary hq ha).trans_lt
  have hprod := mul_le_mul hd hd (show (0:ℚ) ≤ a-1 by linarith) (show (0:ℚ) ≤ d by linarith)
  nlinarith [mul_pos (show (0:ℚ) < a by linarith) (show (0:ℚ) < a-5 by linarith)]

private theorem flag_bound_lt_form {q a d : ℚ} (hq : 4 ≤ q) (ha : 25 ≤ a)
    (hd : a-1 ≤ d) :
    ((q*a-1)/(q-1))*((a-1)/(q-1)) < d*(d-1)/2-1 := by
  apply (flag_ratio_le_form hq ha).trans_lt
  have hprod := mul_le_mul hd (show a-2 ≤ d-1 by linarith)
    (show (0:ℚ) ≤ a-2 by linarith) (show (0:ℚ) ≤ d by linarith)
  nlinarith [mul_nonneg (show (0:ℚ) ≤ a-25 by linarith) (show (0:ℚ) ≤ a-1 by linarith)]

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem no_exceptional_small_linear_socle
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hd : 128 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n p f : ℕ} (he : (n=3 ∧ p^f=4) ∨ (n=4 ∧ p^f=3))
    (h : LieModel A.simpleSubgroup .PSL n p f) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let S := A.simpleSubgroup
  have hf := h.admissible.2.1
  have hp := h.admissible.1
  obtain ⟨hCard,_,_,_,hOut⟩ := linear_model_outer_two_part_bound S n p f
    (h.statedClassicalModel_of_ne_zero (by omega))
  have hOrder : Nat.card (G ⧸ Subgroup.center G) ≤ 24261120 := by
    rcases he with ⟨rfl,hq⟩ | ⟨rfl,hq⟩
    · have hp₂ : p = 2 := Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two (m := 2)
        (by rw [show 2^2=4 by decide,← hq]; exact dvd_pow_self p (by omega))
      subst p
      have hf₂ : f = 2 := Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) hq
      subst f
      have hS : Nat.card S = 20160 := by rw [hCard]; decide
      have hI : S.index ∣ 12 := (index_dvd_card_outer A).trans (hOut (by decide))
      rw [← S.card_mul_index,hS]
      exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by decide) hI)).trans (by decide)
    · have hp₃ := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        (show p ∣ 3 by rw [← hq]; exact dvd_pow_self p (by omega))
      subst p
      have hf₁ : f = 1 := Nat.pow_right_injective (by decide : 2 ≤ (3:ℕ)) (hq.trans (pow_one 3).symm)
      subst f
      have hS : Nat.card S = 6065280 := by rw [hCard]; decide
      have hI : S.index ∣ 4 := (index_dvd_card_outer A).trans (hOut (by decide))
      rw [← S.card_mul_index,hS]
      exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by decide) hI)
  have hQpos : (0:ℝ) < Nat.card (G ⧸ Subgroup.center G) := Nat.cast_pos.mpr Nat.card_pos
  have hCard' : Fintype.card ι ^ 4 < 4*Nat.card (G ⧸ Subgroup.center G) := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hm).trans_lt
      (mul_lt_mul_of_pos_right hm hQpos)
  exact (by decide : ¬ (128:ℕ)^4 < 4*24261120)
    (((Nat.pow_le_pow_left hd 4).trans_lt hCard').trans_le (Nat.mul_le_mul_left 4 hOrder))

/-- Above a fixed dimension, the actual fourth-moment-two representation
excludes all higher PSL models over fields of order at least three. -/
theorem no_higher_psl_of_general_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 128 ≤ Fintype.card ι)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n p f : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ p^f)
    (hK : LieModel A.simpleSubgroup .PSL n p f) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_cases he : (n=3 ∧ p^f=4) ∨ (n=4 ∧ p^f=3)
  · exact no_exceptional_small_linear_socle ρ hd (by rw [hmom]; norm_num) A he hK
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  let : IsIrreducible W.toRepresentation := traceZero_irreducible ρ (by omega) hmom
  obtain ⟨hLow,hUpper⟩ := psl_actual_root_component_flag_bound ρ hρ W A (by omega)
    hq (fun h => he (Or.inl h)) (fun h => he (Or.inr h)) hK (fun β X => (traceFree _).property)
  let q : ℚ := ((p^f:ℕ):ℚ)
  let a : ℚ := q^(m+1)
  have hq' : (3:ℚ) ≤ q := by
    dsimp only [q]
    exact_mod_cast hq
  have haNat : 9 ≤ (p^f)^(m+1) :=
    ((by decide : 9 ≤ (3:ℕ)^2).trans (Nat.pow_le_pow_left hq 2)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have ha : (9:ℚ) ≤ a := by
    dsimp only [a,q]
    exact_mod_cast haNat
  have hSub : 1 ≤ (p^f)^(m+1) := by omega
  have hlo : a-1 ≤ (Fintype.card ι:ℚ) := by
    dsimp only [a,q]
    have hc : (((p^f)^(m+1)-1 : ℕ) : ℚ) ≤ (Fintype.card ι : ℚ) := by
      exact_mod_cast hLow
    simpa only [Nat.cast_sub hSub,Nat.cast_pow,Nat.cast_one] using hc
  have hFlag := flag_bound_lt_ordinary hq' ha hlo
  have hEq : q^(m+2) = q*a := by rw [show m+2=m+1+1 by omega,pow_succ]; ring
  change (finrank ℂ W.toSubmodule : ℚ) ≤
    ((q^(m+2)-1)/(q-1))*((a-1)/(q-1)) at hUpper
  rw [hEq] at hUpper
  have hDim : (finrank ℂ W.toSubmodule : ℚ) = (Fintype.card ι:ℚ)^2-1 := by
    change (finrank ℂ (TraceZero ι):ℚ) = _
    rw [finrank_traceZero,Nat.cast_sub (by have := Nat.pow_le_pow_left hd 2; omega)]
    push_cast
    rfl
  rw [hDim] at hUpper
  exact (not_lt_of_ge hUpper) hFlag

/-- At either sign of the preserved nondegenerate form, the actual
fourth-moment-three representation excludes all higher PSL models
over fields of order at least four. -/
theorem no_higher_psl_of_general_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 128 ≤ Fintype.card ι)
    (B : Mat ι) (hB₀ : B ≠ 0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose = B)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n p f : ℕ} (hn : 3 ≤ n) (hq : 4 ≤ p^f)
    (hK : LieModel A.simpleSubgroup .PSL n p f) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_cases he : n=3 ∧ p^f=4
  · exact no_exceptional_small_linear_socle ρ hd (by rw [hmom]; norm_num) A (Or.inl he) hK
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  obtain ⟨⟨u,rfl⟩,hsgn⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB₀ hB hmom
  obtain ⟨s,hs,hsB⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧
      (u : Mat ι).transpose = (s : ℂ) • (u : Mat ι) := by
    rcases hsgn with hs | hs
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one,one_smul] using hs⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using hs⟩
  have hsC : (s:ℂ)=1 ∨ (s:ℂ)= -1 := by rcases hs with rfl | rfl <;> norm_num
  have hsC₂ : (s:ℂ)^2=1 := by rcases hs with rfl | rfl <;> norm_num
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) u hB
  let : IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ (by omega) u hsC hsB hB hmom
  have hmem {L : Type} [Field L] [Fintype L] (β : SL(m+2,L) →* G)
      (X : RootPair L (m+2)) : (traceFree (rootAverageMat ρ β X)).val ∈ W.toSubmodule := by
    apply (mem_formFixedTraceless u _).mpr
    refine ⟨(traceFree _).property,?_⟩
    let M := rootAverageMat ρ β X
    change formAdjoint u (M-(Matrix.trace M/(Fintype.card ι:ℂ)) • 1) =
      M-(Matrix.trace M/(Fintype.card ι:ℂ)) • 1
    rw [map_sub,map_smul,formAdjoint_one,show formAdjoint u M = M from
      rootAverageMat_formAdjoint_fixed ρ β X u hB]
  obtain ⟨hLow,hUpper⟩ := psl_actual_root_component_flag_bound ρ hρ W A (by omega)
    (by omega) he (by omega) hK hmem
  let q : ℚ := ((p^f:ℕ):ℚ)
  let a : ℚ := q^(m+1)
  have hq' : (4:ℚ) ≤ q := by
    dsimp only [q]
    exact_mod_cast hq
  have haNat : 25 ≤ (p^f)^(m+1) := by
    by_cases h4 : p^f=4
    · rw [h4]
      have hm₂ : 2 ≤ m := by
        by_contra! h
        exact he ⟨by omega,h4⟩
      exact (by decide : 25 ≤ (4:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact ((by decide : 25 ≤ (5:ℕ)^2).trans
        (Nat.pow_le_pow_left (by omega : 5 ≤ p^f) 2)).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
  have ha : (25:ℚ) ≤ a := by
    dsimp only [a,q]
    exact_mod_cast haNat
  have hSub : 1 ≤ (p^f)^(m+1) := by omega
  have hlo : a-1 ≤ (Fintype.card ι:ℚ) := by
    dsimp only [a,q]
    have hc : (((p^f)^(m+1)-1 : ℕ) : ℚ) ≤ (Fintype.card ι : ℚ) := by
      exact_mod_cast hLow
    simpa only [Nat.cast_sub hSub,Nat.cast_pow,Nat.cast_one] using hc
  have hFlag := flag_bound_lt_form hq' ha hlo
  have hEq : q^(m+2) = q*a := by rw [show m+2=m+1+1 by omega,pow_succ]; ring
  change (finrank ℂ W.toSubmodule : ℚ) ≤
    ((q^(m+2)-1)/(q-1))*((a-1)/(q-1)) at hUpper
  rw [hEq] at hUpper
  have hD : (finrank ℂ W.toSubmodule : ℚ) =
      (Fintype.card ι : ℚ)*((Fintype.card ι:ℚ)+(s:ℚ))/2-1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact finrank_formFixedTraceless u hsC₂ hsB
  have hmin : (Fintype.card ι:ℚ)*((Fintype.card ι:ℚ)-1)/2-1 ≤
      (finrank ℂ W.toSubmodule : ℚ) := by
    rw [hD]
    have hsQ : (-1:ℚ) ≤ s := by rcases hs with rfl | rfl <;> norm_num
    nlinarith [mul_nonneg (show (0:ℚ) ≤ Fintype.card ι by positivity)
      (show (0:ℚ) ≤ (s:ℚ)+1 by linarith)]
  exact (not_lt_of_ge (hmin.trans hUpper)) hFlag

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
