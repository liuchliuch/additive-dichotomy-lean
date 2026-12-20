import AdditiveDichotomyRebuild.NativeDihedralBinarySymplectic

/-! The actual binary symplectic socles are incompatible with
fourth moment two at dyadic degree at least sixteen. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open NativePauliMomentOrbits Module Representation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem odd_factor_not_dvd_two_pow {n : ℕ} (hOdd : Odd n) (hn : 1 < n)
    (k : ℕ) : ¬ n ∣ 2^k := by
  intro h
  have hc : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hOdd
  have he := Nat.eq_one_of_dvd_coprimes (hc.pow_right k) (dvd_refl _) h
  omega

private theorem no_binary_psp_point_trace_of_dyadic_degree {a j : ℕ} (ha : 4 ≤ a) (hj : 1 ≤ j) :
    let x := (2:ℂ)^a
    let N := x^2-1
    let D := ((2:ℂ)^j)^2-1
    ¬ (D=N-1 ∨ 2*D=N-1+x ∨ 2*D=N-1-x) := by
  dsimp only
  have ha₀ : 0 < a := by omega
  have hpJ : (2:ZMod 2)^j=0 :=
    pow_eq_zero_of_le hj (by decide : (2:ZMod 2)^1=0)
  have hpA : (2:ZMod 2)^a=0 :=
    pow_eq_zero_of_le (by omega : 1 ≤ a) (by decide : (2:ZMod 2)^1=0)
  have hpow : (2:ℕ) * ((2:ℕ)^j)^2 = (2:ℕ)^(j*2+1) := by
    calc
      2 * ((2:ℕ)^j)^2 = ((2:ℕ)^j)^2 * 2 := mul_comm _ _
      _ = (2:ℕ)^(j*2) * 2 := by rw [pow_mul]
      _ = (2:ℕ)^(j*2+1) := (pow_succ _ _).symm
  have ha4 : 4 ≤ (2:ℕ)^a :=
    (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rintro (h|h|h)
  · have hI : ((2:ℤ)^j)^2 = ((2:ℤ)^a)^2-1 := by
      exact_mod_cast (show ((2:ℂ)^j)^2 = ((2:ℂ)^a)^2-1 by linear_combination h)
    have hZ := congrArg (fun z : ℤ => (z:ZMod 2)) hI
    push_cast at hZ
    rw [hpJ,hpA] at hZ
    exact (by decide : (0:ZMod 2)^2 ≠ 0^2-1) hZ
  · have hN : (2:ℕ)*((2:ℕ)^j)^2=(2:ℕ)^a*((2:ℕ)^a+1) := by
      exact_mod_cast (show 2*((2:ℂ)^j)^2=(2:ℂ)^a*((2:ℂ)^a+1) by linear_combination h)
    rw [hpow] at hN
    exact odd_factor_not_dvd_two_pow
      ((Nat.even_pow.2 ⟨even_two,ha₀.ne'⟩).add_odd odd_one) (by omega) _
      (hN.symm ▸ dvd_mul_left _ _)
  · have hC : (2:ℂ)*((2:ℂ)^j)^2=(2:ℂ)^a*((2:ℂ)^a-1) := by linear_combination h
    have hN : (2:ℕ)*((2:ℕ)^j)^2=(2:ℕ)^a*((2:ℕ)^a-1) := by
      have he : ((2:ℕ)^a-1:ℕ) ≤ (2:ℕ)^a := Nat.sub_le _ _
      exact_mod_cast (show (2:ℂ)*((2:ℂ)^j)^2 =
          (2:ℂ)^a*(((2:ℕ)^a-1:ℕ):ℂ) by
        rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
        exact hC)
    rw [hpow] at hN
    exact odd_factor_not_dvd_two_pow
      (Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.2 ⟨even_two,ha₀.ne'⟩) odd_one)
      (by omega) _ (hN.symm ▸ dvd_mul_left _ _)

private theorem binary_psp_rank_three_no_dyadic_moment_two {G : Type} {ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι = 2^j)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (hK : LieModel A.simpleSubgroup .PSp 3 2 1) : False := by
  have hd₂ : 2 ≤ Fintype.card ι := by
    rw [hd]
    exact (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hQ := psp_binary_actual_projective_eq_socle A (MulEquiv.refl _) (by decide) hK
  have hOrder : Nat.card (G ⧸ Subgroup.center G)=1451520 := by
    rw [← Subgroup.card_top,← hQ]
    have ho := (symplectic_model_outer_two_part_bound A.simpleSubgroup 3 2 1
      (hK.statedClassicalModel_of_ne_zero (by decide))).1
    rw [ho]
    decide
  by_cases h₆ : 6 ≤ j
  · have h := degree_pow_four_le_moment_mul_projective_order ρ (by rw [hm]; norm_num)
    rw [hm,hOrder,hd,Nat.cast_pow,Nat.cast_ofNat] at h
    have hlo : (2:ℝ)^6 ≤ (2:ℝ)^j :=
      pow_le_pow_right₀ (by norm_num) h₆
    have hm := (pow_le_pow_left₀ (by positivity) hlo 4).trans h
    norm_num at hm
  · have h := degree_sq_sub_one_dvd_projective_order ρ hd₂ hm
    rw [hOrder,hd] at h
    interval_cases j <;> norm_num at h

/-- The complete actual binary symplectic exclusion at dyadic
fourth-moment-two degrees at least sixteen. -/
theorem no_psp_binary_socle_of_moment_two_dyadic {G : Type} {ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι=2^j)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a : ℕ} (hK : LieModel A.simpleSubgroup .PSp a 2 1) : False := by
  have ha : 3 ≤ a := by
    have he := hK.admissible.2.2.1
    by_contra! hh
    obtain rfl : a=2 := by omega
    exact hK.admissible.2.2.2 rfl
  by_cases h₃ : a=3
  · subst a
    exact binary_psp_rank_three_no_dyadic_moment_two ρ hj hd hm A hK
  have hd₂ : 2 ≤ Fintype.card ι := by
    rw [hd]
    exact (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have : IsIrreducible W.toRepresentation := traceZero_irreducible ρ hd₂ hm
  have hW : 1 < finrank ℂ W.toSubmodule := by
    change 1 < finrank ℂ (TraceZero ι)
    rw [finrank_traceZero]
    have h := Nat.pow_le_pow_left hd₂ 2
    omega
  have h := psp_binary_point_trace_cases_of_component ρ hρ W hW
    (fun β v => (traceFree (rootAverage ρ β v)).property) A (MulEquiv.refl _) (by omega) hK
  have hdim : (finrank ℂ W.toSubmodule:ℂ)=((2:ℂ)^j)^2-1 := by
    change (finrank ℂ (TraceZero ι):ℂ)=_
    rw [finrank_traceZero,Nat.cast_sub (by have := Nat.pow_le_pow_left hd₂ 2; omega),hd]
    push_cast
    rfl
  rw [hdim] at h
  exact no_binary_psp_point_trace_of_dyadic_degree (by omega : 4 ≤ a) (by omega : 1 ≤ j) h

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
