import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalThreeArithmetic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalHeisWeights
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalHeisMoved

/-! The signed three-element-field case uses the central weights and
the fixed weights of the actual singular-plane radical. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Open CFSG.ClassicalInvolution
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Steinberg.CentralExt.SpinOddClosed
open CFSG.LieType.Universal.Spin
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis
open NativeFiniteFourthMomentOddOrthogonalHeis NativeCubicHeisenbergMovedWeights
open Matrix Module QuadraticMap

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

private theorem no_small_rank_odd_orthogonal_three
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 2^78 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a : ℕ} (ha : a ≤ 4)
    (hModel : LieModel A.simpleSubgroup .POmegaOdd a 3 1)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4) : False := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have ha₃ : 3 ≤ a := hModel.admissible.2.2.1
  have hCard := (card_statedClassicalModel_of_ne_two (by decide : (3:ℕ)≠2)
    (hModel.statedClassicalModel_of_ne_zero (by omega))).2.2.2.1 rfl
  have hOuter := oddOrthogonal_actual_outer_index_bound A hModel
  have hOrder : Nat.card (G ⧸ Subgroup.center G) ≤ (2:ℕ)^64 := by
    rw [← A.simpleSubgroup.card_mul_index,hCard]
    refine (Nat.mul_le_mul_left _ hOuter).trans ?_
    interval_cases a <;> decide
  have hBound := degree_pow_four_le_moment_mul_projective_order ρ hm
  have hdR : (2:ℝ)^78 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast hd
  have hOrderR : (Nat.card (G ⧸ Subgroup.center G):ℝ) ≤ (2:ℝ)^64 := by exact_mod_cast hOrder
  have h := (pow_le_pow_left₀ (by positivity) hdR 4).trans
    (hBound.trans ((mul_le_mul_of_nonneg_right hm.le (by positivity)).trans
      (mul_le_mul_of_nonneg_left hOrderR (by norm_num))))
  norm_num at h

private def orthogonalCommonPair {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {P L : HypPair Q} (J : HypPair Q)
    (hP : P.Orth J) (hL : L.Orth J) : HypPair (Q.restrict (tail P L)) :=
  J.restrict (Submodule.mem_inf.mpr ⟨HypPair.mem_perp.mpr ⟨hP.ee,hP.fe⟩,
    HypPair.mem_perp.mpr ⟨hL.ee,hL.fe⟩⟩)
    (Submodule.mem_inf.mpr ⟨HypPair.mem_perp.mpr ⟨hP.ef,hP.ff⟩,
      HypPair.mem_perp.mpr ⟨hL.ef,hL.ff⟩⟩)

private theorem orthogonalCommonPair_orth {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {P L J J' : HypPair Q}
    (hP : P.Orth J) (hL : L.Orth J) (hP' : P.Orth J') (hL' : L.Orth J')
    (h : J.Orth J') :
    (orthogonalCommonPair J hP hL).Orth (orthogonalCommonPair J' hP' hL') :=
  ⟨h.ee,h.ef,h.fe,h.ff⟩

private theorem odd_orthogonal_three_actual_signed_degree
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a : ℕ}
    (ha : 5 ≤ a) (hModel : LieModel A.simpleSubgroup .POmegaOdd a 3 1)
    (T : Mat ι) (hT : IsUnit T) (hPres : ∀ g, (ρ g).val*T*(ρ g).val.transpose=T) :
    86*3^(2*a-4) ≤ 9*Fintype.card ι := by
  obtain ⟨_,K,hKField,hFin,hK,⟨e⟩⟩ :=
    hModel.statedClassicalModel_of_ne_zero (by omega)
  letI : Field K := hKField
  letI : Finite K := hFin
  letI : Fintype K := Fintype.ofFinite K
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : CharP K 3 := charP_of_card_eq_prime_pow (f := 1) (by rw [← Nat.card_eq_fintype_card,hK])
  have hK' : Nat.card K = 3 := by simpa only [pow_one] using hK
  have h2 : (2:K) ≠ 0 := two_ne_zero_of_charP 3 (by decide)
  obtain ⟨_,⟨mult⟩⟩ := pomegaOdd_three_hopfMultiplier hK' (by omega : 4≤a)
  have hCop := odd_orthogonal_actual_kernel_coprime_of_multiplier_two A Nat.prime_three (by decide) e mult
  let Q := quadOdd a K
  let E := socleLift A
  let eM := e.trans (oddProjectiveEquivElementary h2 (by omega : 3≤a))
  let π := eM.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := eM.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker = (socleLiftProjection A).ker := by ext g; exact eM.map_eq_one_iff
  have hC : π.ker ≤ Subgroup.center E := hker.symm ▸ socleLiftProjection_ker_central A
  have hpC : Nat.Coprime 3 (Nat.card π.ker) := hker.symm ▸ hCop
  let σ := (MultiplicityBellForms.representation ρ).comp E.subtype
  have hσ : Function.Injective σ := by
    intro x y h
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective h
  let P (i : Fin a) := oddPair K i
  have hP (i j : Fin a) (h : i.val ≠ j.val) : (P i).Orth (P j) :=
    oddPair_orth (fun e => h (congrArg Fin.val e))
  let P₀ := P ⟨0,by omega⟩
  let P₁ := P ⟨1,by omega⟩
  let P₂ := P ⟨2,by omega⟩
  let P₃ := P ⟨3,by omega⟩
  let P₄ := P ⟨4,by omega⟩
  have h01 : P₀.Orth P₁ := hP _ _ (show (0 : ℕ) ≠ 1 by decide)
  let L₂ := orthogonalCommonPair P₂
    (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (show (0 : ℕ) ≠ 2 by decide))
    (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (show (1 : ℕ) ≠ 2 by decide))
  let L₃ := orthogonalCommonPair P₃
    (hP ⟨0,by omega⟩ ⟨3,by omega⟩ (show (0 : ℕ) ≠ 3 by decide))
    (hP ⟨1,by omega⟩ ⟨3,by omega⟩ (show (1 : ℕ) ≠ 3 by decide))
  let L₄ := orthogonalCommonPair P₄
    (hP ⟨0,by omega⟩ ⟨4,by omega⟩ (show (0 : ℕ) ≠ 4 by decide))
    (hP ⟨1,by omega⟩ ⟨4,by omega⟩ (show (1 : ℕ) ≠ 4 by decide))
  have h23 : L₂.Orth L₃ :=
    orthogonalCommonPair_orth _ _ _ _ (hP _ _ (show (2 : ℕ) ≠ 3 by decide))
  have h24 : L₂.Orth L₄ :=
    orthogonalCommonPair_orth _ _ _ _ (hP _ _ (show (2 : ℕ) ≠ 4 by decide))
  have h34 : L₃.Orth L₄ :=
    orthogonalCommonPair_orth _ _ _ _ (hP _ _ (show (3 : ℕ) ≠ 4 by decide))
  have hQ := nondegenerate_polarBilin_quadOdd a K h2
  obtain ⟨hTail,hRank⟩ := tail_nonDegenerate_and_finrank hQ P₀ P₁ h01
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_unit,
    Fintype.card_fin] at hRank
  have hRank' : finrank K (tail P₀ P₁) = 2*a-3 := by omega
  have hTC : Nat.card (tail P₀ P₁) = 3^(2*a-3) := by
    rw [Module.natCard_eq_pow_finrank (K := K),hK',hRank']
  have hDetect (x : E) (_ : x^3=1) (hx : σ x=1) : x=1 := hσ (hx.trans σ.map_one.symm)
  have hFixed := finrank_centerFixed_ge_of_three_tail_hypPairs P₀ P₁ h01 π hπ hC hpC σ
    hK' hQ h23 h24 h34 hDetect
  obtain ⟨B,hB,hB₀,hBs,hBe⟩ := exists_actual_form_antilinear_symmetry ρ T hT hPres
  have hMoved := orthogonal_heis_moved_finrank hQ P₀ P₁ h01 hTail π hπ hC hpC σ hDetect B hB hB₀ hBs
    (fun g v => hBe g.val v)
  rw [hRank',show 2*a-3-3=2*a-6 by omega] at hFixed
  rw [hTC,Module.finrank_fintype_fun_eq_card] at hMoved
  rw [show 2*a-3=2*a-6+3 by omega,pow_add] at hMoved
  rw [show 2*a-4=2*a-6+2 by omega,pow_add]
  norm_num at hMoved ⊢
  omega

/-- Field three is excluded in the form-preserving fourth-moment
case, as well as in the already separate ordinary case. -/
theorem no_odd_orthogonal_socle_of_general_moment_three
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a p f : ℕ}
    (hd : 2^78≤Fintype.card ι) (hModel : LieModel A.simpleSubgroup .POmegaOdd a p f)
    (T : Mat ι) (hT : T ≠ 0) (hPres : ∀ g, (ρ g).val*T*(ρ g).val.transpose = T)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) : False := by
  by_cases hq : 5≤p^f
  · exact no_odd_orthogonal_socle_of_fourthMoment_field_ge_five ρ hρ A hq (by omega) hModel
      (Or.inr ⟨T,hT,hPres,hm⟩)
  have ⟨hp,hf,ha,hp₂⟩ := hModel.admissible
  have hLarge : 3 ≤ p^f := (show 3≤p by have := hp.two_le; omega).trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hf)
  have hOdd : Odd (p^f) := (hp.odd_of_ne_two hp₂).pow
  have hq₃ : p^f=3 := by obtain ⟨j,hj⟩ := hOdd; omega
  have hp₃ : p=3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    (show p∣3 by rw [←hq₃]; exact dvd_pow_self _ (by omega))
  subst p
  have hf₁ : f=1 := Nat.pow_right_injective (by decide : 2≤(3:ℕ)) (hq₃.trans (pow_one _).symm)
  subst f
  by_cases hSmall : a ≤ 4
  · exact no_small_rank_odd_orthogonal_three ρ hd A hSmall hModel (by rw [hm]; norm_num)
  obtain ⟨hUnit,_⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) T hT hPres hm
  have hD := odd_orthogonal_three_actual_signed_degree ρ hρ A (by omega) hModel T hUnit hPres
  obtain ⟨N,_,_,hDN,_,hN⟩ := odd_orthogonal_semilinear_bounds_from_coprime_kernel ρ hρ A
    (by omega) hModel (by
      intro K _ _ hK _ e
      rw [pow_one] at hK
      obtain ⟨_,⟨m⟩⟩ := pomegaOdd_three_hopfMultiplier hK (by omega : 4≤a)
      exact odd_orthogonal_actual_kernel_coprime_of_multiplier_two A Nat.prime_three (by decide) e m)
    (Or.inr ⟨T,hT,hPres,hm⟩)
  exact odd_orthogonal_three_signed_arithmetic (by omega) (by omega) hD hDN
    (by norm_num [pow_one] at hN ⊢; exact hN)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
