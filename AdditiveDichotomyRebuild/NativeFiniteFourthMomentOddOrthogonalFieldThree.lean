import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalGeneral
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSL2Orders
import CFSG.LieType.Steinberg.CentralExt.SpinOddThree
import CFSG.ClassicalInvolution.Orders.Classical

/-! Over the three-element field the stronger two-patch degree
bound excludes the actual ordinary fourth-moment-two action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Open CFSG.ClassicalInvolution
open CFSG.LieType.Steinberg.CentralExt.SpinOddClosed
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

private theorem odd_orthogonal_three_ordinary_arithmetic {a d N : ℕ} (ha : 4≤a) (hd : 2≤d)
    (hD : 8*3^(2*a-4)≤d) (hUpper : d^2-1≤N)
    (hN : (N:ℚ)*16≤(3:ℚ)^(4*a-2)) : False := by
  have hN' : N*16 ≤ 3^(4*a-2) := by exact_mod_cast hN
  have hPow : 1≤(3:ℕ)^(4*a-8) := Nat.one_le_pow _ _ (by decide : 1≤(3:ℕ))
  have hL : 64*3^(4*a-8)≤d^2 := by
    calc
      _ = (8*3^(2*a-4))^2 := by
        rw [mul_pow,←pow_mul,show (2*a-4)*2=4*a-8 by omega]
        norm_num
      _ ≤ _ := Nat.pow_le_pow_left hD 2
  have hD₂ : d^2≤N+1 := by
    have hp : 1≤d^2 := Nat.one_le_pow _ _ (by omega : 1≤d)
    omega
  have h := Nat.mul_le_mul_right 16 (hL.trans hD₂)
  have hI : (64*3^(4*a-8))*16 ≤ 3^(4*a-2)+16 := by
    exact h.trans (by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_right hN' _)
  rw [show 4*a-2=4*a-8+6 by omega,pow_add] at hI
  have h₂ : (1024:ℕ)*3^(4*a-8)≤729*3^(4*a-8)+16 := by
    rw [show (3:ℕ)^6=729 by decide] at hI
    omega
  omega

/-- The rank-three exceptional multiplier field is handled by the
actual projective order in either fourth-moment branch. -/
theorem no_odd_orthogonal_rank_three_field_three_of_fourthMoment_lt_four
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 2^14≤Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (hModel : LieModel A.simpleSubgroup .POmegaOdd 3 3 1)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)<4) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hC := (card_statedClassicalModel_of_ne_two (by decide : (3:ℕ)≠2)
    (hModel.statedClassicalModel_of_ne_zero (by decide))).2.2.2.1 rfl
  have hI := oddOrthogonal_actual_outer_index_bound A hModel
  have hOrd : Nat.card (G ⧸ Subgroup.center G) ≤ (2:ℕ)^40 := by
    rw [←A.simpleSubgroup.card_mul_index,hC]
    exact (Nat.mul_le_mul_left _ hI).trans (by decide)
  have hM := degree_pow_four_le_moment_mul_projective_order ρ hm
  have hd' : (2:ℝ)^14≤(Fintype.card ι:ℝ) := by exact_mod_cast hd
  have hO : (Nat.card (G ⧸ Subgroup.center G):ℝ)≤(2:ℝ)^40 := by exact_mod_cast hOrd
  have h := (pow_le_pow_left₀ (by positivity) hd' 4).trans (hM.trans
    ((mul_le_mul_of_nonneg_right hm.le (by positivity)).trans
      (mul_le_mul_of_nonneg_left hO (by norm_num))))
  norm_num at h

/-- Every defining field is covered in the actual ordinary
fourth-moment-two branch at degree at least (2^{14}). -/
theorem no_odd_orthogonal_socle_of_general_moment_two
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a p f : ℕ}
    (hd : 2^14≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup .POmegaOdd a p f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2) : False := by
  have ⟨hp,hf,ha,hp₂⟩ := hModel.admissible
  by_cases hq : 5≤p^f
  · exact no_odd_orthogonal_socle_of_fourthMoment_field_ge_five ρ hρ A hq (by omega) hModel (Or.inl hm)
  have hLarge : 3≤p^f := by
    have hp₃ : 3≤p := by have := hp.two_le; omega
    have h := Nat.pow_le_pow_right hp.pos hf
    rw [pow_one] at h
    exact hp₃.trans h
  have hOdd : Odd (p^f) := (hp.odd_of_ne_two hp₂).pow
  have hq₃ : p^f=3 := by obtain ⟨j,hj⟩ := hOdd; omega
  have hp₃ : p=3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    (show p∣3 by rw [←hq₃]; exact dvd_pow_self _ (by omega))
  subst p
  have hf₁ : f=1 := Nat.pow_right_injective (by decide : 2≤(3:ℕ)) (hq₃.trans (pow_one _).symm)
  subst f
  by_cases ha₃ : a=3
  · subst a
    exact no_odd_orthogonal_rank_three_field_three_of_fourthMoment_lt_four ρ hd A hModel (by rw [hm]; norm_num)
  obtain ⟨N,_,hD,_,hU,hN⟩ := odd_orthogonal_semilinear_bounds_from_coprime_kernel
    ρ hρ A (by omega) hModel (by
      intro K _ _ hK h2 e
      rw [pow_one] at hK
      obtain ⟨_,⟨m⟩⟩ := pomegaOdd_three_hopfMultiplier hK (by omega : 4≤a)
      exact odd_orthogonal_actual_kernel_coprime_of_multiplier_two A Nat.prime_three (by decide) e m)
    (Or.inl hm)
  exact odd_orthogonal_three_ordinary_arithmetic (a:=a) (d:=Fintype.card ι) (N:=N)
    (by omega) (by omega)
    (by simpa only [pow_one,show (3-1)*(3+1)=8 by decide] using hD) (hU hm)
    (by norm_num [pow_one] at hN ⊢
        exact hN)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
