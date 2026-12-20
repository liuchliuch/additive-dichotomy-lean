import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSpectrumArithmetic

/-! The rank-three projective-point trace formulas exclude the two form
dimensions at odd prime three when the original degree is dyadic. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeDyadicMomentDegrees

private theorem no_square_between_successive_integers {q b : ℤ}
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hl : b ^ 2 < q ^ 2) (hu : q ^ 2 < (b + 1) ^ 2) :
    False := by
  have h₁ := (pow_lt_pow_iff_left₀ hb hq (by decide : (2 : ℕ) ≠ 0)).mp hl
  have h₂ := (pow_lt_pow_iff_left₀ hq (by omega : 0 ≤ b + 1)
    (by decide : (2 : ℕ) ≠ 0)).mp hu
  omega

private theorem no_form_square_gap {d q : ℕ} (hd : 2 ≤ d) {s : ℤ}
    (hs : s = 1 ∨ s = -1)
    (h : (q : ℂ) ^ 2 = (d : ℂ) * ((d : ℂ) + (s : ℂ)) + 1) : False := by
  have hZ : (q : ℤ) ^ 2 = (d : ℤ) * ((d : ℤ) + s) + 1 := by exact_mod_cast h
  have hdZ : (2 : ℤ) ≤ d := by exact_mod_cast hd
  rcases hs with rfl | rfl
  · apply no_square_between_successive_integers (q := q) (b := d)
      (by omega) (by omega)
    · nlinarith only [hZ, hdZ]
    · nlinarith only [hZ, hdZ]
  · apply no_square_between_successive_integers (q := q) (b := (d : ℤ) - 1)
      (by omega) (by omega)
    · nlinarith only [hZ, hdZ]
    · nlinarith only [hZ, hdZ]

private theorem odd_factor_of_dyadic_square {x y m : ℕ} (hy : Odd y)
    (h : x ^ 2 = 2 ^ m * y) : ∃ r : ℕ, y = r ^ 2 := by
  have hc : y.Coprime (2 ^ m) := hy.coprime_two_right.pow_right _
  have hu : IsUnit (gcd y (2 ^ m)) := by
    change IsUnit (Nat.gcd y (2 ^ m))
    rw [hc.gcd_eq_one]
    exact isUnit_one
  exact exists_eq_pow_of_mul_eq_pow hu ((mul_comm _ _).trans h.symm)

private theorem no_square_dyadic_successor {j k : ℕ} (hj : 4 ≤ j)
    (h : k ^ 2 = 2 ^ j + 1) : False := by
  have hd : 16 ≤ (2 : ℕ) ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hk : 4 ≤ k := by
    by_contra! hn
    have hle : k ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hprod : (k - 1) * (k + 1) = 2 ^ j := by
    calc
      _ = k * (k + 1) - (k + 1) := by rw [Nat.sub_mul, one_mul]
      _ = (k ^ 2 + k) - (k + 1) := by rw [Nat.mul_add, Nat.mul_one, ← pow_two]
      _ = _ := by rw [h, add_assoc, add_comm 1 k, Nat.add_sub_cancel]
  have hl : k - 1 ∣ 2 ^ j := hprod ▸ dvd_mul_right (k - 1) (k + 1)
  have hr : k + 1 ∣ 2 ^ j := hprod ▸ dvd_mul_left (k + 1) (k - 1)
  obtain ⟨u, -, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hl
  obtain ⟨v, -, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hr
  have huv : u ≤ v := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hdvd : (2 : ℕ) ^ u ∣ 2 ^ v - 2 ^ u :=
    Nat.dvd_sub (pow_dvd_pow 2 huv) (dvd_refl _)
  rw [show (2 : ℕ) ^ v - 2 ^ u = 2 by omega] at hdvd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  omega

private theorem no_square_dyadic_predecessor {j k : ℕ} (hj : 4 ≤ j)
    (h : k ^ 2 = 2 ^ j - 1) : False := by
  have hd : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
  have hz : (2 : ZMod 8) ^ j = 0 :=
    pow_eq_zero_of_le (by omega : 3 ≤ j) (by decide : (2 : ZMod 8) ^ 3 = 0)
  have hz' := congrArg (fun x : ℕ => (x : ZMod 8)) h
  push_cast [Nat.cast_sub hd] at hz'
  rw [hz] at hz'
  exact (by decide : ¬ ∃ y : ZMod 8, y ^ 2 = 0 - 1) ⟨(k : ZMod 8), hz'⟩

private theorem no_root_degree_square {a j : ℕ} (ha : 3 ≤ a) (hj : 4 ≤ j)
    {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h : ((3 : ℂ) ^ a + (t : ℂ)) ^ 2 =
      2 * (2 : ℂ) ^ j * ((2 : ℂ) ^ j + (s : ℂ))) : False := by
  have h₃ : (27 : ℤ) ≤ (3 : ℤ) ^ a := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 3) ha :
      (3 : ℕ) ^ 3 ≤ 3 ^ a)
  let x := ((3 : ℤ) ^ a + t).toNat
  have hx : (x : ℂ) = (3 : ℂ) ^ a + (t : ℂ) := by
    have hnonneg : 0 ≤ (3 : ℤ) ^ a + t := by rcases ht with rfl | rfl <;> omega
    exact_mod_cast (Int.toNat_of_nonneg hnonneg)
  have he : Even ((2 : ℕ) ^ j) := even_two.pow_of_ne_zero (by omega)
  rw [← hx, ← pow_succ'] at h
  rcases hs with rfl | rfl
  · have hC : (x : ℂ) ^ 2 = 2 ^ (j + 1) * (2 ^ j + 1) := by
      simpa only [Int.cast_one] using h
    have hNat : x ^ 2 = 2 ^ (j + 1) * (2 ^ j + 1) := by exact_mod_cast hC
    obtain ⟨k, hk⟩ := odd_factor_of_dyadic_square (he.add_odd odd_one) hNat
    exact no_square_dyadic_successor hj hk.symm
  · have hpos : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
    have hC : (↑(x ^ 2) : ℂ) = ↑(2 ^ (j + 1) * (2 ^ j - 1) : ℕ) := by
      push_cast [Nat.cast_sub hpos]
      simpa only [Int.cast_neg, Int.cast_one, sub_eq_add_neg] using h
    have hNat : x ^ 2 = 2 ^ (j + 1) * (2 ^ j - 1) := by exact_mod_cast hC
    have ho : Odd (2 ^ j - 1 : ℕ) := by
      rw [Nat.odd_iff]
      have hm := Nat.even_iff.mp he
      omega
    obtain ⟨k, hk⟩ := odd_factor_of_dyadic_square ho hNat
    exact no_square_dyadic_predecessor hj hk.symm

/-- Neither form sign permits a dyadic trace-zero fixed dimension in
the projective-point spectrum for the odd prime three. -/
theorem no_dyadic_psp_three_form_trace_cases {a j : ℕ} (ha : 3 ≤ a) (hj : 4 ≤ j)
    {s : ℂ} (hs : s = 1 ∨ s = -1) :
    let x := (3 : ℂ) ^ a
    let N := (x ^ 2 - 1) / 2
    let d := (2 : ℂ) ^ j
    let D := d * (d + s) / 2 - 1
    ¬ (D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x) := by
  dsimp only
  have hd : 2 ≤ (2 : ℕ) ^ j := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ j)
  rcases hs with rfl | rfl
  · rintro (h | h | h)
    · apply no_form_square_gap (q := 3 ^ a) hd (s := 1) (Or.inl rfl)
      push_cast
      linear_combination -2 * h
    · apply no_root_degree_square ha hj (s := 1) (t := 1) (Or.inl rfl) (Or.inl rfl)
      push_cast
      linear_combination -2 * h
    · apply no_root_degree_square ha hj (s := 1) (t := -1) (Or.inl rfl) (Or.inr rfl)
      push_cast
      linear_combination -2 * h
  · rintro (h | h | h)
    · apply no_form_square_gap (q := 3 ^ a) hd (s := -1) (Or.inr rfl)
      push_cast
      linear_combination -2 * h
    · apply no_root_degree_square ha hj (s := -1) (t := 1) (Or.inr rfl) (Or.inl rfl)
      push_cast
      linear_combination -2 * h
    · apply no_root_degree_square ha hj (s := -1) (t := -1) (Or.inr rfl) (Or.inr rfl)
      push_cast
      linear_combination -2 * h

private theorem five_mod_four (a : ℕ) : (5 ^ a : ℕ) % 4 = 1 := by
  simpa [Nat.ModEq] using (show 5 ≡ 1 [MOD 4] by decide).pow a

private theorem no_five_diagonal_trace {a j e : ℕ} (hj : 4 ≤ j)
    (he₁ : 2 ^ j - 1 ≤ e) (he₂ : e ≤ 2 ^ j + 1)
    (h : ((5 : ℕ) ^ a) ^ 2 = 2 * (2 : ℕ) ^ j * e + 1) : False := by
  let q := (5 : ℕ) ^ a
  let d := (2 : ℕ) ^ j
  have hd : 16 ≤ d := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hq : q % 4 = 1 := five_mod_four a
  change q ^ 2 = 2 * d * e + 1 at h
  change d - 1 ≤ e at he₁
  change e ≤ d + 1 at he₂
  have hprod : (q - 1) * (q + 1) = 2 * d * e := by
    calc
      _ = q * (q + 1) - (q + 1) := by rw [Nat.sub_mul, one_mul]
      _ = (q ^ 2 + q) - (q + 1) := by rw [Nat.mul_add, Nat.mul_one, ← pow_two]
      _ = _ := by rw [h, add_assoc, add_comm 1 q, Nat.add_sub_cancel]
  let k := (q + 1) / 2
  have hk : q + 1 = 2 * k := by dsimp only [k]; omega
  have hko : Odd k := by rw [Nat.odd_iff]; dsimp only [k]; omega
  have hcancel : (q - 1) * k = d * e := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    rw [hk] at hprod
    convert hprod using 1 <;> ring
  have hcop : d.Coprime k := (hko.coprime_two_right.pow_right j).symm
  have hdiv : d ∣ q - 1 := hcop.dvd_of_dvd_mul_right (hcancel ▸ dvd_mul_right d e)
  have hlarge : 2 * d < d ^ 2 := by
    have hm := Nat.mul_lt_mul_of_pos_left (by omega : 2 < d) (by omega : 0 < d)
    simpa only [mul_comm, pow_two] using hm
  have hld : d ^ 2 < q ^ 2 := by
    have hm := Nat.mul_le_mul_left (2 * d) he₁
    have hs : d - 1 + 1 = d := by omega
    have hm' : 2 * d * (d - 1) + 2 * d = 2 * d * d := by
      calc
        _ = 2 * d * (d - 1) + (2 * d) * 1 := by rw [Nat.mul_one]
        _ = _ := by rw [← Nat.mul_add, hs]
    nlinarith only [hm, hm', hlarge, h]
  have hud : q ^ 2 < (2 * d) ^ 2 := by
    have hm := Nat.mul_le_mul_left (2 * d) he₂
    nlinarith only [hm, hlarge, h]
  have hlo : d < q := by
    by_contra! hn
    exact (not_le_of_gt hld) (Nat.pow_le_pow_left hn 2)
  have hhi : q < 2 * d := by
    by_contra! hn
    exact (not_le_of_gt hud) (Nat.pow_le_pow_left hn 2)
  obtain ⟨u, hu⟩ := hdiv
  have hunit : u = 1 := by
    by_contra hn
    have hu₀ : u ≠ 0 := by rintro rfl; simp at hu; omega
    have hm := Nat.mul_le_mul_left d (by omega : 2 ≤ u)
    omega
  have hqd : q = d + 1 := by simp only [hunit, mul_one] at hu; omega
  have hmul : d * (d + 2) = d * (2 * e) := by
    rw [hqd] at h
    nlinarith only [h]
  have hh := Nat.mul_left_cancel (show 0 < d by omega) hmul
  omega

private theorem five_form_signed_root {a j : ℕ} (ha : 3 ≤ a) (hj : 4 ≤ j)
    {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 2 ∨ t = -2)
    (h : ((5 : ℂ) ^ a + (t : ℂ)) ^ 2 =
      (2 * (2 : ℂ) ^ j + (s : ℂ)) ^ 2) :
    2 * (2 : ℤ) ^ j = (5 : ℤ) ^ a + t - s := by
  have hZ : ((5 : ℤ) ^ a + t) ^ 2 = (2 * (2 : ℤ) ^ j + s) ^ 2 := by
    exact_mod_cast h
  have hfac : (((5 : ℤ) ^ a + t) - (2 * (2 : ℤ) ^ j + s)) *
      (((5 : ℤ) ^ a + t) + (2 * (2 : ℤ) ^ j + s)) = 0 := by linear_combination hZ
  rcases mul_eq_zero.mp hfac with h' | h'
  · omega
  · have h₅ : (125 : ℤ) ≤ (5 : ℤ) ^ a := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 5) ha :
        (5 : ℕ) ^ 3 ≤ 5 ^ a)
    have h₂ : (16 : ℤ) ≤ (2 : ℤ) ^ j := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hj :
        (2 : ℕ) ^ 4 ≤ 2 ^ j)
    rcases ht with rfl | rfl <;> rcases hs with rfl | rfl <;> omega

private theorem five_pow_mod_eight (a : ℕ) :
    (5 : ZMod 8) ^ a = 1 ∨ (5 : ZMod 8) ^ a = 5 := by
  induction a with
  | zero => exact Or.inl (by decide)
  | succ a ih =>
    rw [pow_succ]
    rcases ih with h | h
    · right
      rw [h]
      decide
    · left
      rw [h]
      decide

private theorem no_five_symmetric_shift {a j : ℕ} (hj : 4 ≤ j)
    {t : ℤ} (ht : t = 1 ∨ t = -3)
    (h : 2 * (2 : ℤ) ^ j = (5 : ℤ) ^ a + t) : False := by
  have hz : (2 : ZMod 8) ^ j = 0 :=
    pow_eq_zero_of_le (by omega : 3 ≤ j) (by decide : (2 : ZMod 8) ^ 3 = 0)
  have h' := congrArg (fun x : ℤ => (x : ZMod 8)) h
  push_cast at h'
  rw [hz, mul_zero] at h'
  rcases five_pow_mod_eight a with h₅ | h₅ <;> rw [h₅] at h'
  · rcases ht with rfl | rfl
    · exact (by decide : (0 : ZMod 8) ≠ 1 + 1) h'
    · exact (by decide : (0 : ZMod 8) ≠ 1 + (-3)) h'
  · rcases ht with rfl | rfl
    · exact (by decide : (0 : ZMod 8) ≠ 5 + 1) h'
    · exact (by decide : (0 : ZMod 8) ≠ 5 + (-3)) h'


/-- In defining prime five the form trace formulas force the alternating
sign and the single remaining degree equation. -/
theorem dyadic_psp_five_form_trace_cases_reduce {a j : ℕ} (ha : 3 ≤ a) (hj : 4 ≤ j)
    {s : ℂ} (hs : s = 1 ∨ s = -1) :
    let x := (5 : ℂ) ^ a
    let N := (x ^ 2 - 1) / 4
    let d := (2 : ℂ) ^ j
    let D := d * (d + s) / 2 - 1
    (D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x) →
      s = -1 ∧ 2 * (2 : ℤ) ^ j = (5 : ℤ) ^ a + 3 := by
  dsimp only
  have hd : 16 ≤ (2 : ℕ) ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  rcases hs with rfl | rfl
  · rintro (h | h | h)
    · exfalso
      apply no_five_diagonal_trace (a := a) (j := j) (e := 2 ^ j + 1) hj (by omega) le_rfl
      have hC : ((5 : ℂ) ^ a) ^ 2 = 2 * (2 : ℂ) ^ j * ((2 : ℂ) ^ j + 1) + 1 := by
        linear_combination -4 * h
      exact_mod_cast hC
    · exfalso
      apply no_five_symmetric_shift (a := a) hj (t := 1) (Or.inl rfl)
      have he := five_form_signed_root ha hj (s := 1) (t := 2) (Or.inl rfl) (Or.inl rfl)
        (by push_cast; linear_combination -4 * h)
      omega
    · exfalso
      apply no_five_symmetric_shift (a := a) hj (t := -3) (Or.inr rfl)
      have he := five_form_signed_root ha hj (s := 1) (t := -2) (Or.inl rfl) (Or.inr rfl)
        (by push_cast; linear_combination -4 * h)
      omega
  · rintro (h | h | h)
    · exfalso
      apply no_five_diagonal_trace (a := a) (j := j) (e := 2 ^ j - 1) hj le_rfl (by omega)
      have hC : ((5 : ℂ) ^ a) ^ 2 = 2 * (2 : ℂ) ^ j * ((2 : ℂ) ^ j - 1) + 1 := by
        linear_combination -4 * h
      have hpos : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
      have hNC : (↑(((5 : ℕ) ^ a) ^ 2) : ℂ) =
          ↑(2 * (2 : ℕ) ^ j * ((2 : ℕ) ^ j - 1) + 1) := by
        push_cast [Nat.cast_sub hpos]
        exact hC
      exact_mod_cast hNC
    · refine ⟨rfl, ?_⟩
      have he := five_form_signed_root ha hj (s := -1) (t := 2) (Or.inr rfl) (Or.inl rfl)
        (by push_cast; linear_combination -4 * h)
      omega
    · exfalso
      apply no_base_five_degree (a := a) hj (s := -1) (Or.inr rfl)
      have he := five_form_signed_root ha hj (s := -1) (t := -2) (Or.inr rfl) (Or.inr rfl)
        (by push_cast; linear_combination -4 * h)
      omega

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
