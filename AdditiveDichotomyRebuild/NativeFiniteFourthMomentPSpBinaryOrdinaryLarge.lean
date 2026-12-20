import AdditiveDichotomyRebuild.NativeDihedralBinarySymplectic
import Mathlib.Data.Nat.Factorization.Basic

/-! The actual binary symplectic fourth-moment-two exclusion at
arbitrary sufficiently large complex degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open NativePauliMomentOrbits Module Representation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem two_power_exponent_le_of_odd {a b x y : ℕ}
    (hy : Odd y) (h : 2^a*x=2^b*y) : a ≤ b := by
  by_contra! hb
  have ha : (2:ℕ)^a = 2^b*(2^(a-b-1)*2) := by
    conv_lhs => rw [show a=b+(a-b-1+1) by omega]
    rw [pow_add,pow_succ]
  rw [ha,mul_assoc] at h
  have he := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0<2) b) h
  have hEven : Even y := by
    refine ⟨2^(a-b-1)*x,?_⟩
    rw [←he]
    ring
  exact (Nat.not_even_iff_odd.mpr hy) hEven

private theorem binary_odd_square_factor {a d u : ℕ} (hd : d ≠ 0) (hu : Odd u)
    (h : 2*d^2=2^a*u) : ∃ m : ℕ, m^2=u := by
  obtain ⟨b,m,hm,hdm⟩ := Nat.exists_eq_two_pow_mul_odd hd
  have h' : (2:ℕ)^(2*b+1)*m^2=2^a*u := by
    rw [←h,hdm,pow_succ,show 2*b=b*2 by omega,pow_mul,mul_pow]
    ring
  have hodd : Odd (m^2) := hm.pow
  have heq := le_antisymm (two_power_exponent_le_of_odd hu h')
    (two_power_exponent_le_of_odd hodd h'.symm)
  rw [heq] at h'
  exact ⟨m,Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0<2) a) h'⟩

private theorem no_binary_plus_one_square {a m : ℕ} (ha : 4 ≤ a)
    (he : m^2=2^a+1) : False := by
  have h16 : 16 ≤ (2:ℕ)^a := (by decide : 16≤2^4).trans (Nat.pow_le_pow_right (by decide) ha)
  have hm : 4 ≤ m := by
    by_contra! h
    interval_cases m <;> norm_num at he <;> omega
  have hprod : (m-1)*(m+1)=2^a := by
    calc
      _ = m*(m+1)-(m+1) := by rw [Nat.sub_mul,one_mul]
      _ = m^2+m-(m+1) := by rw [Nat.mul_add,Nat.mul_one,←pow_two]
      _ = _ := by rw [he,add_assoc,add_comm 1 m,Nat.add_sub_cancel]
  have hl : m-1 ∣ 2^a := hprod ▸ dvd_mul_right (m-1) (m+1)
  have hr : m+1 ∣ 2^a := hprod ▸ dvd_mul_left (m+1) (m-1)
  obtain ⟨u,-,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hl
  obtain ⟨v,-,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hr
  have huv : u≤v := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (by omega)
  have hdiv : (2:ℕ)^u ∣ 2^v-2^u :=
    Nat.dvd_sub (pow_dvd_pow 2 huv) (dvd_refl _)
  have hdif : (2:ℕ)^v-2^u=2 := by omega
  rw [hdif] at hdiv
  have hh := Nat.le_of_dvd (by decide : 0<2) hdiv
  omega

/-- The literal binary point spectrum cannot meet an ordinary
matrix trace-zero degree at any complex degree in symplectic rank at least four. -/
theorem no_psp_binary_point_trace_of_ordinary_degree {a d : ℕ} (ha : 4 ≤ a) (hd : 2 ≤ d) :
    let x := (2:ℂ)^a
    let N := x^2-1
    let D := (d:ℂ)^2-1
    ¬ (D=N-1 ∨ 2*D=N-1+x ∨ 2*D=N-1-x) := by
  dsimp only
  have h16 : 16 ≤ (2:ℕ)^a := (by decide : 16≤2^4).trans (Nat.pow_le_pow_right (by decide) ha)
  have hEven : Even ((2:ℕ)^a) := Nat.even_pow.2 ⟨even_two,by omega⟩
  rintro (h|h|h)
  · have he : (d:ℤ)^2=((2:ℤ)^a)^2-1 := by
      exact_mod_cast (show (d:ℂ)^2=((2:ℂ)^a)^2-1 by linear_combination h)
    have hx : (16:ℤ)≤(2:ℤ)^a := by exact_mod_cast h16
    by_cases hd' : (d:ℤ)<(2:ℤ)^a
    · have he' := mul_self_le_mul_self (by omega : 0≤(d:ℤ)) (show (d:ℤ)≤(2:ℤ)^a-1 by omega)
      nlinarith [he']
    · have he' := mul_self_le_mul_self (by omega : 0≤(2:ℤ)^a) (le_of_not_gt hd')
      nlinarith [he']
  · have he : 2*d^2=2^a*(2^a+1) := by
      exact_mod_cast (show 2*(d:ℂ)^2=(2:ℂ)^a*((2:ℂ)^a+1) by linear_combination h)
    obtain ⟨m,hm⟩ := binary_odd_square_factor (by omega : d ≠ 0) (hEven.add_odd odd_one) he
    exact no_binary_plus_one_square ha hm
  · have he : 2*d^2=2^a*((2:ℕ)^a-1) := by
      exact_mod_cast (show 2*(d:ℂ)^2=(2:ℂ)^a*(((2:ℕ)^a-1:ℕ):ℂ) by
        rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
        linear_combination h)
    obtain ⟨m,hm⟩ := binary_odd_square_factor (by omega : d ≠ 0)
      (Nat.Even.sub_odd Nat.one_le_two_pow hEven odd_one) he
    have he' : (m:ℤ)^2=(2:ℤ)^a-1 := by
      have h := congrArg (fun n : ℕ => (n:ℤ)) hm
      simpa only [Nat.cast_sub (by omega : 1 ≤ (2:ℕ)^a),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using h
    have hei := congrArg (fun n : ℤ => (n:ZMod 8)) he'
    push_cast at hei
    have hz : (2:ZMod 8)^a=0 :=
      pow_eq_zero_of_le (by omega : 3 ≤ a) (by decide : (2:ZMod 8)^3=0)
    rw [hz] at hei
    exact (by decide : ∀ m : ZMod 8, m^2 ≠ 0-1) _ hei

/-- The represented binary simple socle is excluded regardless of
whether the actual ordinary complex degree is odd or dyadic. -/
theorem no_psp_binary_socle_of_moment_two_large
    {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^14 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a : ℕ} (hK : LieModel A.simpleSubgroup .PSp a 2 1) : False := by
  have ha : 3 ≤ a := by
    have he := hK.admissible.2.2.1
    by_contra! hh
    obtain rfl : a=2 := by omega
    exact hK.admissible.2.2.2 rfl
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_cases h₃ : a=3
  · subst a
    have hQ := psp_binary_actual_projective_eq_socle A (MulEquiv.refl _) (by decide) hK
    have hOrder : Nat.card (G ⧸ Subgroup.center G)=1451520 := by
      rw [←Subgroup.card_top,←hQ]
      have ho := (symplectic_model_outer_two_part_bound A.simpleSubgroup 3 2 1
        (hK.statedClassicalModel_of_ne_zero (by decide))).1
      rw [ho]
      decide
    have h := degree_pow_four_le_moment_mul_projective_order ρ (by rw [hm]; norm_num)
    rw [hOrder,hm,Nat.cast_ofNat] at h
    have hd' : (2:ℝ)^14≤(Fintype.card ι:ℝ) := by exact_mod_cast hd
    have hh := (pow_le_pow_left₀ (by positivity) hd' 4).trans h
    norm_num at hh
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have : IsIrreducible W.toRepresentation := traceZero_irreducible ρ (by omega) hm
  have hW : 1 < finrank ℂ W.toSubmodule := by
    change 1 < finrank ℂ (TraceZero ι)
    rw [finrank_traceZero]
    have h := Nat.pow_le_pow_left (show 2≤Fintype.card ι by omega) 2
    omega
  have hspec := psp_binary_point_trace_cases_of_component ρ hρ W hW
    (fun β v => (traceFree (rootAverage ρ β v)).property) A (MulEquiv.refl _) (by omega) hK
  have hdim : (finrank ℂ W.toSubmodule:ℂ)=(Fintype.card ι:ℂ)^2-1 := by
    change (finrank ℂ (TraceZero ι):ℂ)=_
    rw [finrank_traceZero,Nat.cast_sub (by have := Nat.pow_le_pow_left (show 2≤Fintype.card ι by omega) 2; omega)]
    norm_num
  rw [hdim] at hspec
  exact no_psp_binary_point_trace_of_ordinary_degree (by omega : 4 ≤ a) (by omega) hspec

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
