import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherActualSpectrum

/-! The two form-adjoint spectra select the Weil-shaped degree at field order three. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

/-- Once the negative adjoint constituent has the signed line spectrum,
the existing positive adjoint equation forces the actual form sign and degree. -/
theorem field_three_weil_degree_of_signed_spectrum {a d N D e s : ℤ}
    (ha : 27 ≤ a) (he : e=1 ∨ e = -1) (hs : s=1 ∨ s = -1)
    (hN : 8*N=27*a^2+6*e*a-1)
    (hd : 4*d=9*a-3*e-2*s) (hD : 2*D=d*(d-s))
    (hsp : D=N ∨ 4*D=N ∨ 4*D=3*N) :
    s = -e ∧ 4*d=9*a-e := by
  have hDs : 32*D=(9*a-3*e-2*s)*(9*a-3*e-6*s) := by
    have hsub : 4*(d-s)=9*a-3*e-6*s := by linarith
    rw [← hd,← hsub]
    linear_combination 16*hD
  have hGap : 0 ≤ (a-27)*a := mul_nonneg (by linarith) (by linarith)
  rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;>
    rcases hsp with hh | hh | hh <;> constructor <;> norm_num at * <;> nlinarith

private theorem consecutive_even_factors_not_power_two {x k : ℕ}
    (hx : 4 ≤ x) (h : (x-1)*(x+1)=2^k) : False := by
  have ha : x-1 ∣ 2^k := h ▸ dvd_mul_right _ _
  have hb : x+1 ∣ 2^k := h ▸ dvd_mul_left _ _
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
  have hu2 : 2 ≤ u := by
    by_contra! hu'
    interval_cases u <;> simp_all <;> omega
  have hv2 : 2 ≤ v := by
    by_contra! hv'
    interval_cases v <;> simp_all <;> omega
  have h₁ : 4 ∣ x-1 := by rw [hu]; exact pow_dvd_pow 2 hu2
  have h₂ : 4 ∣ x+1 := by rw [hv]; exact pow_dvd_pow 2 hv2
  have hh : 4 ∣ 2 := by
    have he := Nat.dvd_sub h₂ h₁
    rwa [show x+1-(x-1)=2 by omega] at he
  norm_num at hh

/-- The field-three Weil degree cannot be dyadic for natural dimension at least five. -/
theorem field_three_weil_degree_not_dyadic {n j : ℕ} (hn : 5 ≤ n) (hj : 1 ≤ j)
    (hd : (4:ℤ)*(2:ℤ)^j=3^n-(-1)^n) : False := by
  rcases Nat.even_or_odd n with hne | hno
  · rw [hne.neg_one_pow] at hd
    obtain ⟨r,hr⟩ := hne
    have hr' : 2 ≤ r := by omega
    let x := 3^r
    have hx : 4 ≤ x := (by decide : 4 ≤ (3:ℕ)^2).trans
      (Nat.pow_le_pow_right (by decide) hr')
    apply consecutive_even_factors_not_power_two hx (k := j+2)
    rw [show n=r*2 by omega,pow_mul] at hd
    have hcast : (((x-1 : ℕ):ℤ)*((x+1 : ℕ):ℤ)) = ((2:ℤ)^(j+2)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ x)]
      push_cast
      dsimp [x]
      rw [pow_add]
      norm_num
      nlinarith [hd]
    exact_mod_cast hcast
  · have hsym : (4:ℤ)*((2^j : ℕ):ℤ)=3^n-3*(-1)^n-2 := by
      rw [hno.neg_one_pow] at hd ⊢
      push_cast
      linarith
    have ho := field_three_symmetric_degree_odd hsym
    have he : Even (2^j : ℕ) :=
      even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    exact (Nat.not_odd_iff_even.mpr he) ho

/-- Both literal dihedral degree residues miss the field-three symmetric
Weil degree. The minus residue gives two squares differing by seven. -/
theorem field_three_weil_degree_not_dihedral {n k d : ℕ}
    (hn : 5 ≤ n) (hOdd : Odd n) (hd : 4*d=3^n+1)
    (hsector : 3*d=2^k+1 ∨ 3*d+1=2^k) : False := by
  rcases hsector with h | h
  · exact field_three_weil_shaped_degree_not_odd_unary hn hOdd hd h
  have hkEven : Even k := by
    rcases Nat.even_or_odd k with hEven | hOdd
    · exact hEven
    · exfalso
      have he := congrArg (Nat.cast : ℕ → ZMod 3) h
      push_cast at he
      norm_num at he
      rw [show (2 : ZMod 3) = -1 by decide,hOdd.neg_one_pow] at he
      have he' : (1 : ZMod 3) = -1 := by
        simpa only [show (3 : ZMod 3) = 0 by decide,zero_mul,zero_add] using he
      exact (by decide : (1 : ZMod 3) ≠ -1) he'
  obtain ⟨r,hr⟩ := hkEven
  obtain ⟨t,ht⟩ := hOdd
  let X : ℕ := 3^(t+1)
  let Y : ℕ := 2^(r+1)
  have hX : 27≤X := (by decide : (27:ℕ)≤3^3).trans
    (Nat.pow_le_pow_right (by decide) (by omega : 3≤t+1))
  have hxpow : X^2 = 3^n*3 := by
    dsimp [X]
    rw [← pow_mul,show (t+1)*2=n+1 by omega,pow_succ]
  have hypow : Y^2 = 2^k*4 := by
    dsimp [Y]
    rw [← pow_mul,show (r+1)*2=k+2 by omega,pow_add]
    norm_num
  have he : Y^2=X^2+7 := by rw [hxpow,hypow]; omega
  have hle : X≤Y := by
    by_contra! hc
    have := Nat.pow_le_pow_left hc.le 2
    omega
  have hproduct : (Y-X)*(Y+X)=7 := by
    zify [hle] at he ⊢
    nlinarith only [he]
  have hD : Y+X ∣ 7 := hproduct ▸ dvd_mul_left _ _
  exact (by omega : ¬ Y+X≤7) (Nat.le_of_dvd (by decide) hD)

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
