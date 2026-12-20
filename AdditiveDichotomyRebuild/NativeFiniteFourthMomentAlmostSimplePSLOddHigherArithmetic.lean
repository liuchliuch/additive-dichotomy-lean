import Mathlib.Tactic

/-! The degree supplied by the odd line radical outgrows the projective
line index multiplied by the full outer-order bound. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

private theorem four_mul_add_one_le_three_pow {f : ℕ} (hf : 2 ≤ f) :
    4*f+1 ≤ 3^f := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

private theorem psl_odd_power_gap {n p f : ℕ}
    (hn : 3 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f)
    (hsmall : p^f = 3 → 4 ≤ n) :
    4*f*(p^f)+3 < (p^f)^(n-1) := by
  let q := p^f
  change 4*f*q+3 < q^(n-1)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h3q : 3^f ≤ q := Nat.pow_le_pow_left hp3 _
  have h3f : 3 ≤ 3^f := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 3) hf)
  have hq3 : 3 ≤ q := h3f.trans h3q
  have hqpos : 0 < q := by omega
  by_cases h5 : 5 ≤ q
  · have hfq : 4*f+1 ≤ q := by
      by_cases h1 : f = 1
      · simpa only [h1] using h5
      · exact (four_mul_add_one_le_three_pow (by omega)).trans h3q
    have hq2 : q^2 ≤ q^(n-1) := Nat.pow_le_pow_right hqpos (by omega)
    have he := Nat.mul_le_mul_right q hfq
    nlinarith only [he,hq2,h5]
  · have ho : Odd q := (hp.odd_of_ne_two hp2).pow
    obtain ⟨r,hr⟩ := ho
    have hqeq : q = 3 := by omega
    have hn4 : 4 ≤ n := hsmall hqeq
    have hf1 : f=1 := by
      by_contra h
      have he := (Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ f by omega)).trans h3q
      rw [hqeq] at he
      norm_num at he
    have he : q^3 ≤ q^(n-1) := Nat.pow_le_pow_right hqpos (by omega)
    simp only [hqeq,hf1] at he ⊢
    exact (by decide : 4*1*3+3 < 3^3).trans_le he

/-- The line stabilizer index and outer divisor are too small even for
the smaller of the two nontrivial form constituents. -/
theorem psl_odd_higher_line_index_clash {n p f d D N : ℕ}
    (hn : 3 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f)
    (hsmall : p^f = 3 → 4 ≤ n)
    (hd : (p^f)^(n-1)-1 ≤ d)
    (hD : D ≤ (2*f*Nat.gcd n (p^f-1))*N)
    (hN : (N : ℚ) = (((p^f : ℕ) : ℚ)^n-1)/(((p^f : ℕ) : ℚ)-1))
    (hmin : (d : ℚ)*((d : ℚ)-1)/2-1 ≤ D) : False := by
  let q := p^f
  let k := q^(n-1)
  have hgap : 4*f*q+3 < k := psl_odd_power_gap hn hp hp2 hf hsmall
  have hq : 3 ≤ q := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact hp3.trans (by simpa only [q,pow_one] using Nat.pow_le_pow_right hp.pos hf)
  have hkpos : 1 ≤ k := by omega
  have hqpos : 1 ≤ q := by omega
  have hgapQ : 4*(f : ℚ)*(q : ℚ)+3 < k := by exact_mod_cast hgap
  have hqQ : (3 : ℚ) ≤ q := by exact_mod_cast hq
  have hkQ : (0 : ℚ) < k := by
    exact_mod_cast (show 0 < k by omega)
  have hk3Q : (3 : ℚ) < k := by
    have h : 0 ≤ 4*(f : ℚ)*(q : ℚ) := by positivity
    linarith only [hgapQ,h]
  have hdQ : (k : ℚ)-1 ≤ d := by
    change k-1 ≤ d at hd
    have h : ((k-1 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    rwa [Nat.cast_sub hkpos,Nat.cast_one] at h
  have hprod : ((k : ℚ)-1)*((k : ℚ)-2) ≤ (d : ℚ)*((d : ℚ)-1) :=
    mul_le_mul hdQ (by linarith only [hdQ]) (by linarith only [hk3Q]) (by positivity)
  have hLower : (k : ℚ)*((k : ℚ)-3)/2 ≤ D := by nlinarith only [hmin,hprod]
  have hGcd : Nat.gcd n (q-1) ≤ q-1 :=
    Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have hUpperNat : D ≤ (2*f*(q-1))*N :=
    hD.trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left (2*f) hGcd))
  have hUpper : (D : ℚ) ≤ 2*(f : ℚ)*((q : ℚ)-1)*(N : ℚ) := by
    have he : (D : ℚ) ≤ (((2*f*(q-1))*N : ℕ) : ℚ) := by exact_mod_cast hUpperNat
    push_cast [Nat.cast_sub hqpos] at he
    exact he
  have hN' : ((q : ℚ)-1)*(N : ℚ) = (q : ℚ)*(k : ℚ)-1 := by
    change (N : ℚ) = ((q : ℚ)^n-1)/((q : ℚ)-1) at hN
    rw [hN,mul_comm ((q : ℚ)-1),div_mul_cancel₀ _ (by linarith only [hqQ])]
    have he : (q : ℚ)^n = (q : ℚ)*(k : ℚ) := by
      calc
        (q : ℚ)^n = (q : ℚ)^((n-1)+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
        _ = (q : ℚ)*(k : ℚ) := by simp [pow_succ,k,Nat.cast_pow,mul_comm]
    rw [he]
  have hUp' : (D : ℚ) ≤ 2*(f : ℚ)*((q : ℚ)*(k : ℚ)-1) := by
    rwa [mul_assoc,hN'] at hUpper
  have hMult := mul_lt_mul_of_pos_left
    (show 4*(f : ℚ)*(q : ℚ) < (k : ℚ)-3 by linarith only [hgapQ]) hkQ
  have hfQ : (0 : ℚ) ≤ f := by positivity
  nlinarith only [hLower,hUp',hMult,hfQ]

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
