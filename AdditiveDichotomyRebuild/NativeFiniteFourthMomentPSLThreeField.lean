import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSLRootExclusion
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSp4Form
import CFSG.LinearAlgebra.SL2MinimalFaithfulZsigmondy

/-! For the three-element field the exact row multiplicity removes the
gap in the flag bound, except possibly the minimal row degree itself. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open NativePSLRootFlagGeometry Representation Module Matrix
open scoped MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem no_psl_three_field_small_rank
    (ρ : G →* Matrix.unitaryGroup ι ℂ) [Nonempty ι]
    (hd : 128 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {n : ℕ} (hn : n=3 ∨ n=4)
    (h : LieModel A.simpleSubgroup .PSL n 3 1) : False := by
  let S := A.simpleSubgroup
  obtain ⟨hCard,_,_,_,hOut⟩ := linear_model_outer_two_part_bound S n 3 1
    (h.statedClassicalModel_of_ne_zero (by omega))
  have hOrder : Nat.card (G ⧸ Subgroup.center G) ≤ 24261120 := by
    rcases hn with rfl | rfl
    · have hS : Nat.card S = 5616 := by rw [hCard]; decide
      have hI : S.index ∣ 2 := (index_dvd_card_outer A).trans (hOut (by decide))
      rw [← S.card_mul_index,hS]
      exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by decide) hI)).trans (by decide)
    · have hS : Nat.card S = 6065280 := by rw [hCard]; decide
      have hI : S.index ∣ 4 := (index_dvd_card_outer A).trans (hOut (by decide))
      rw [← S.card_mul_index,hS]
      exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by decide) hI)
  have hQpos : (0:ℝ) < Nat.card (G ⧸ Subgroup.center G) := Nat.cast_pos.mpr Nat.card_pos
  have hCard' : Fintype.card ι ^ 4 < 4*Nat.card (G ⧸ Subgroup.center G) := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hm).trans_lt
      (mul_lt_mul_of_pos_right hm hQpos)
  exact (by decide : ¬ (128:ℕ)^4 < 4*24261120)
    (((Nat.pow_le_pow_left hd 4).trans_lt hCard').trans_le (Nat.mul_le_mul_left 4 hOrder))

/-- At general large degree a surviving normalized form for a three-field
linear socle must have exactly the minimum full row degree. -/
theorem psl_three_field_form_degree_eq_row_minimum
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 128 ≤ Fintype.card ι)
    (B : Mat ι) (hB₀ : B ≠ 0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose = B)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (hn : 3 ≤ n) (hK : LieModel A.simpleSubgroup .PSL n 3 1) :
    5 ≤ n ∧ Fintype.card ι = 3^(n-1)-1 := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_cases hn₅ : 5 ≤ n
  swap
  · exact (no_psl_three_field_small_rank ρ hd (by rw [hmom]; norm_num) A (by omega) hK).elim
  refine ⟨hn₅,?_⟩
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
  let d := Fintype.card ι
  let a : ℚ := 3^(m+1)
  have ha : 27 ≤ a := by
    change (27:ℚ) ≤ (3:ℚ)^(m+1)
    exact (by norm_num : (27:ℚ) ≤ (3:ℚ)^3).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hMin : (d:ℚ)*((d:ℚ)-1)/2-1 ≤ (finrank ℂ W.toSubmodule : ℚ) := by
    have hD : (finrank ℂ W.toSubmodule : ℚ) = (d:ℚ)*((d:ℚ)+(s:ℚ))/2-1 := by
      apply Rat.cast_injective (α := ℂ)
      push_cast
      exact finrank_formFixedTraceless u hsC₂ hsB
    rw [hD]
    have hsQ : (-1:ℚ) ≤ s := by rcases hs with rfl | rfl <;> norm_num
    nlinarith [mul_nonneg (show (0:ℚ) ≤ d by positivity) (show (0:ℚ) ≤ (s:ℚ)+1 by linarith)]
  obtain ⟨K,_,_,hKcard,e,b,hb,_⟩ := psl_actual_root_transport A (by omega)
    (by decide : 3 ≤ (3:ℕ)^1) (by omega) (by omega) hK
  have hCardK : Fintype.card K = 3 := Fintype.card_eq_nat_card.trans hKcard
  let β := (socleLift A).subtype.comp b
  let σ := (MultiplicityBellForms.representation ρ).comp β
  let i : Fin (m+1) := ⟨0,by omega⟩
  let t : LineRow m K := Pi.single i 1
  have ht : t ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have hσ : σ (slRowTranslation t) ≠ 1 := by
    intro h
    have hρb : ρ (b (slRowTranslation t)).val = ρ 1 := by
      apply Subtype.ext
      apply Matrix.toLin'.injective
      change σ (slRowTranslation t) = (MultiplicityBellForms.representation ρ) 1
      rw [h,map_one]
    have hx : b (slRowTranslation t) = 1 := Subtype.ext (hρ hρb)
    have he := DFunLike.congr_fun hb (slRowTranslation t)
    change e (socleLiftProjection A (b (slRowTranslation t))) = _ at he
    rw [hx,map_one,map_one] at he
    exact projective_slRowTranslation_ne_one ht he.symm
  have hLow := slRow_degree_lower (by omega : 1 ≤ m) σ ⟨t,hσ⟩
  rw [hCardK,Module.finrank_fintype_fun_eq_card] at hLow
  have hlo : a-1 ≤ (d:ℚ) := by
    have hPos : 1 ≤ (3:ℕ)^(m+1) := Nat.one_le_pow _ _ (by decide)
    dsimp only [a,d]
    have hc : (((3:ℕ)^(m+1)-1 : ℕ) : ℚ) ≤ (Fintype.card ι : ℚ) := by
      exact_mod_cast hLow
    simpa only [Nat.cast_sub hPos,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using hc
  by_cases hAvg : slRowAverage σ = 0
  · obtain ⟨j,c,hj,hDegree,h₀⟩ := slRow_degree_data (by omega : 1 ≤ m) σ ⟨t,hσ⟩
    rw [h₀ hAvg,add_zero,hCardK,Module.finrank_fintype_fun_eq_card] at hDegree
    by_cases hj₁ : j=1
    · simpa only [hj₁,mul_one,show m+2-1=m+1 by omega] using hDegree.symm
    exfalso
    have hD₂ : 2*(a-1) ≤ (d:ℚ) := by
      have hNat := Nat.mul_le_mul_left ((3:ℕ)^(m+1)-1) (show 2 ≤ j by omega)
      rw [hDegree,mul_comm] at hNat
      have hPos : 1 ≤ (3:ℕ)^(m+1) := Nat.one_le_pow _ _ (by decide)
      dsimp only [a,d]
      have hc : (2:ℚ)*(((3:ℕ)^(m+1)-1 : ℕ) : ℚ) ≤ (Fintype.card ι : ℚ) := by
        exact_mod_cast hNat
      simpa only [Nat.cast_sub hPos,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using hc
    have hmem {L : Type} [Field L] [Fintype L] (b₀ : SL(m+2,L) →* G) (X : RootPair L (m+2)) :
        (traceFree (rootAverageMat ρ b₀ X)).val ∈ W.toSubmodule := by
      apply (mem_formFixedTraceless u _).mpr
      refine ⟨(traceFree _).property,?_⟩
      let M := rootAverageMat ρ b₀ X
      change formAdjoint u (M-(Matrix.trace M/(d:ℂ)) • 1) = M-(Matrix.trace M/(d:ℂ)) • 1
      rw [map_sub,map_smul,formAdjoint_one,show formAdjoint u M = M from
        rootAverageMat_formAdjoint_fixed ρ b₀ X u hB]
    have hUpper := (psl_actual_root_component_flag_bound ρ hρ W A (by omega) (by decide)
      (by omega) (by omega) hK hmem).2
    have hExp : (3:ℚ)^(m+2) = 3*a := by rw [show m+2=m+1+1 by omega,pow_succ]; ring
    norm_num at hUpper
    rw [hExp] at hUpper
    have hProd := mul_le_mul hD₂ (show 2*(a-1)-1 ≤ (d:ℚ)-1 by linarith)
      (show (0:ℚ) ≤ 2*(a-1)-1 by linarith) (show (0:ℚ) ≤ d by positivity)
    have hClash : (3*a-1)/2 * ((a-1)/2) < (d:ℚ)*((d:ℚ)-1)/2-1 := by
      nlinarith [mul_nonneg (show (0:ℚ) ≤ a-27 by linarith) (show (0:ℚ) ≤ a-1 by linarith)]
    exact (not_lt_of_ge (hMin.trans hUpper)) hClash
  · exfalso
    have hmem : (traceFree (slRowAverageMat ρ β)).val ∈ W.toSubmodule := by
      apply (mem_formFixedTraceless u _).mpr
      refine ⟨(traceFree _).property,?_⟩
      let M := slRowAverageMat ρ β
      change formAdjoint u (M-(Matrix.trace M/(d:ℂ)) • 1) = M-(Matrix.trace M/(d:ℂ)) • 1
      rw [map_sub,map_smul,formAdjoint_one,show formAdjoint u M = M from
        slRowAverageMat_formAdjoint_fixed ρ β u hB]
    obtain ⟨N,hN,hUpper⟩ := psl_original_component_bound_of_row_average ρ W A (by omega)
      hK hKcard e b hb (slRowAverage_not_scalar σ ⟨t,hσ⟩ hAvg) hmem
    have hgcd : Nat.gcd (m+2) (3^1-1) ≤ 2 :=
      Nat.le_of_dvd (by decide : 0 < (3:ℕ)^1-1) (Nat.gcd_dvd_right _ _)
    have hBnd : finrank ℂ W.toSubmodule ≤ 4*N :=
      hUpper.trans (Nat.mul_le_mul_right N (by omega))
    have hBndQ : (finrank ℂ W.toSubmodule:ℚ) ≤ 4*(N:ℚ) := by exact_mod_cast hBnd
    have hExp : (3:ℚ)^(m+2) = 3*a := by rw [show m+2=m+1+1 by omega,pow_succ]; ring
    norm_num at hN
    rw [hExp] at hN
    have hProd := mul_le_mul hlo (show a-2 ≤ (d:ℚ)-1 by linarith)
      (show (0:ℚ) ≤ a-2 by linarith) (show (0:ℚ) ≤ d by positivity)
    have hClash : 4*(N:ℚ) < (d:ℚ)*((d:ℚ)-1)/2-1 := by
      rw [hN]
      nlinarith [mul_nonneg (show (0:ℚ) ≤ a-27 by linarith) (show (0:ℚ) ≤ a-1 by linarith)]
    exact (not_lt_of_ge (hMin.trans hBndQ)) hClash

/-- The only possible three-field row degree is never a binary power
at the actual ranks, so the dyadic form case has no such socle. -/
theorem no_psl_three_field_of_dyadic_form
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 128 ≤ Fintype.card ι)
    {j : ℕ} (hDy : Fintype.card ι = 2^j)
    (B : Mat ι) (hB₀ : B ≠ 0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose = B)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (hn : 3 ≤ n) (hK : LieModel A.simpleSubgroup .PSL n 3 1) : False := by
  obtain ⟨hFive,hD⟩ := psl_three_field_form_degree_eq_row_minimum ρ hρ hd B hB₀ hB hmom A hn hK
  obtain ⟨r,hp,hr,hprim⟩ := CFSG.SL2MinimalFaithful.exists_primitive_prime_dvd_pow_sub_one
    (by decide : 3 ≤ (3:ℕ)) (by omega : 3 ≤ n-1)
  have hr₂ : r ≠ 2 := fun he => hprim 1 (by omega) (by omega) (he.symm ▸ (by decide : 2 ∣ 3^1-1))
  have hrD : r ∣ 2^j := by rwa [← hDy,hD]
  exact hr₂ (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two hrD)


/-- A symmetric form forces an additional primitive divisor of the
traceless fixed-constituent degree, impossible at the minimum row degree. -/
theorem no_psl_three_field_of_general_symmetric_form
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 128 ≤ Fintype.card ι) (B : MatUnit ι) (hSym : (B : Mat ι).transpose = B)
    (hPres : ∀ g, (ρ g).val*(B : Mat ι)*(ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (hn : 3 ≤ n) (hK : LieModel A.simpleSubgroup .PSL n 3 1) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hB₀ : (B : Mat ι) ≠ 0 := B.ne_zero
  obtain ⟨hFive,hD⟩ := psl_three_field_form_degree_eq_row_minimum
    ρ hρ hd B hB₀ hPres hm A hn hK
  let k := n-1
  have hk : 4 ≤ k := by omega
  obtain ⟨r,hp,hr,hprim⟩ := CFSG.SL2MinimalFaithful.exists_primitive_prime_dvd_pow_sub_one
    (by decide : 3 ≤ (3:ℕ)) (by omega : 3 ≤ 2*k)
  have hFac : (3:ℕ)^(2*k)-1 = (3^k-1)*(3^k+1) := by
    rw [Nat.mul_comm 2 k,pow_mul]
    have hA : 1 ≤ (3:ℕ)^k := Nat.one_le_pow _ _ (by decide)
    have hB : 1 ≤ ((3:ℕ)^k)^2 := Nat.one_le_pow _ _ hA
    zify [hA,hB]
    ring
  rw [hFac] at hr
  have hrPlus := (hp.dvd_mul.mp hr).resolve_left (hprim k (by omega) (by omega))
  have hr₂ : r ≠ 2 := fun he => hprim 1 (by omega) (by omega) (he.symm ▸ (by decide : 2 ∣ 3^1-1))
  have hr₃ : r ≠ 3 := by
    rintro rfl
    exact Nat.prime_three.not_dvd_one (by
      have hdiv := Nat.dvd_sub hrPlus (dvd_pow_self 3 (by omega : k ≠ 0))
      rwa [show (3:ℕ)^k+1-3^k=1 by omega] at hdiv)
  let d := Fintype.card ι
  let W := formFixedTraceless B
  have hSign : (B : Mat ι).transpose = (1:ℂ) • (B : Mat ι) := by simpa using hSym
  have hFin : 2*finrank ℂ W = (d-1)*(d+2) := by
    apply Nat.cast_injective (R := ℂ)
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
    change 2*(finrank ℂ (formFixedTraceless B):ℂ) = ((d:ℂ)-1)*((d:ℂ)+2)
    rw [finrank_formFixedTraceless B (by norm_num : (1:ℂ)^2=1) hSign]
    ring
  have hW := formFixedTraceless_degree_dvd_projective_order ρ (by omega) B
    (Or.inl rfl) hSign hPres hm
  have hdPlus : r ∣ d+2 := by
    change r ∣ Fintype.card ι+2
    rw [hD]
    change r ∣ 3^k-1+2
    have hA : 1 ≤ (3:ℕ)^k := Nat.one_le_pow _ _ (by decide)
    rw [show (3:ℕ)^k-1+2 = 3^k+1 by omega]
    exact hrPlus
  have hrQ : r ∣ Nat.card (G ⧸ Subgroup.center G) := by
    apply (hp.dvd_mul.mp _).resolve_left (fun h => hr₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    exact (dvd_mul_of_dvd_right hdPlus (d-1)).trans
      (hFin ▸ Nat.mul_dvd_mul_left 2 hW)
  let S := A.simpleSubgroup
  obtain ⟨hCard,_,_,_,hOut⟩ := linear_model_outer_two_part_bound S n 3 1
    (hK.statedClassicalModel_of_ne_zero (by omega))
  have hI : S.index ∣ 4 := by
    have h := (index_dvd_card_outer A).trans (hOut (by omega))
    exact h.trans (by simpa using Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_right n 2))
  have hrS : r ∣ Nat.card S := by
    rw [← S.card_mul_index] at hrQ
    exact (hp.dvd_mul.mp hrQ).resolve_right fun h => hr₂
      (Nat.prime_eq_prime_of_dvd_pow (m := 2) hp Nat.prime_two (h.trans hI))
  let X := ∏ i ∈ Finset.Icc 2 n, ((3:ℕ)^i-1)
  have hnum : r ∣ 3^(n*(n-1)/2)*X := by
    have hden : Nat.gcd n (3^1-1) ∣ X := by
      apply (Nat.gcd_dvd_right n (3^1-1)).trans
      have h : 3^1-1 ∣ (3:ℕ)^2-1 := by decide
      exact h.trans (Finset.dvd_prod_of_mem (fun i => (3:ℕ)^i-1)
        (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩))
    have hcard : Nat.card S * Nat.gcd n (3^1-1) = 3^(n*(n-1)/2)*X := by
      rw [hCard]
      simp only [pow_one]
      change (3^(n*(n-1)/2)*X) / Nat.gcd n (3^1-1) * Nat.gcd n (3^1-1) =
        3^(n*(n-1)/2)*X
      exact Nat.div_mul_cancel (dvd_mul_of_dvd_right hden _)
    exact hcard ▸ dvd_mul_of_dvd_left hrS _
  have hTail := (hp.dvd_mul.mp hnum).resolve_left (fun h =>
    hr₃ (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_three h))
  obtain ⟨i,hi,hiDiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hTail
  have hi' := Finset.mem_Icc.mp hi
  exact hprim i (by omega) (by omega) hiDiv

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
