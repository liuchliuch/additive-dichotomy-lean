import AdditiveDichotomyRebuild.SparseDegreeArithmetic
import AdditiveDichotomyRebuild.WeilDegreeCongruences

/-! Exact numerical exclusions in the power-of-two Pauli corollary. -/
namespace AdditiveDichotomyRebuild.NativeDyadicMomentDegrees

open SparseDegreeArithmetic

private theorem pow_even_of_sq_eq_one {M : Type*} [Monoid M] {x : M}
    (hx : x^2 = 1) {a : ℕ} (ha : Even a) : x^a = 1 := by
  obtain ⟨b,hb⟩ := ha
  rw [show a = 2*b by omega, pow_mul, hx, one_pow]

private theorem pow_odd_of_sq_eq_one {M : Type*} [Monoid M] {x : M}
    (hx : x^2 = 1) {a : ℕ} (ha : Odd a) : x^a = x := by
  obtain ⟨b,hb⟩ := ha
  rw [show a = 2*b+1 by omega, pow_succ, pow_mul, hx, one_pow, one_mul]

private theorem two_pow_mod_eight {j : ℕ} (hj : 3 ≤ j) : (2 : ZMod 8)^j = 0 :=
  pow_eq_zero_of_le hj (by decide : (2 : ZMod 8)^3 = 0)

private theorem three_square_factor {b j : ℕ} (hb : 1 ≤ b)
    (h : (3:ℕ)^(b+b) = 2 * 2^j + 1) : b = 1 := by
  let x := (3:ℕ)^b
  have hx : 3 ≤ x := by
    simpa only [pow_one, x] using Nat.pow_le_pow_right (by decide : 0 < 3) hb
  have hsq : x*x = 2 * 2^j + 1 := by
    simpa only [pow_add, x] using h
  have hprod : (x-1)*(x+1) = 2^(j+1) := by
    rw [Nat.sub_mul, one_mul, mul_add, mul_one, pow_succ, hsq]
    omega
  have hleft : x-1 ∣ 2^(j+1) := hprod ▸ dvd_mul_right (x-1) (x+1)
  have hright : x+1 ∣ 2^(j+1) := hprod ▸ dvd_mul_left (x+1) (x-1)
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hleft
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hright
  have hrs : r < s :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hdiv : 2^r ∣ (2:ℕ)^s-2^r :=
    Nat.dvd_sub (pow_dvd_pow 2 hrs.le) (dvd_refl _)
  have hdiff : (2:ℕ)^s-2^r = 2 := by omega
  rw [hdiff] at hdiv
  have hupper : (2:ℕ)^r ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  have hx' : x = 3 := by omega
  have hpow : (3:ℕ)^b ≤ 3^1 := by simpa only [x, pow_one] using hx'.le
  exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hpow) hb

/-- Neither of the two `PSp(2a,3)` Weil degrees equals `2^j` for `j ≥ 4`. -/
theorem no_base_three_degree {a j : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j)
    {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hdegree : (2:ℤ)*(2:ℤ)^j = (3:ℤ)^a + s) : False := by
  have hmod := congrArg (fun x : ℤ => (x : ZMod 8)) hdegree
  push_cast at hmod
  rw [two_pow_mod_eight (by omega : 3 ≤ j), mul_zero] at hmod
  rcases Nat.even_or_odd a with he | ho
  · rw [pow_even_of_sq_eq_one (by decide : (3 : ZMod 8)^2 = 1) he] at hmod
    rcases hs with rfl | rfl
    · exact (by decide : (0 : ZMod 8) ≠ 1+1) hmod
    · have hN : (3:ℕ)^a = 2 * 2^j + 1 := by
        exact_mod_cast (show (3:ℤ)^a = 2*2^j+1 by linarith only [hdegree])
      obtain ⟨b,hb⟩ := he
      have hba : a = b+b := by omega
      rw [hba] at hN
      have hb1 := three_square_factor (show 1 ≤ b by omega) hN
      rw [hb1] at hN
      have hj16 : (16:ℕ) ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
      norm_num at hN
      omega
  · rw [pow_odd_of_sq_eq_one (by decide : (3 : ZMod 8)^2 = 1) ho] at hmod
    rcases hs with rfl | rfl
    · exact (by decide : (0 : ZMod 8) ≠ 3+1) hmod
    · exact (by decide : (0 : ZMod 8) ≠ 3 + (-1)) hmod

/-- Neither of the two `PSp(2a,5)` Weil degrees equals `2^j` for `j ≥ 4`. -/
theorem no_base_five_degree {a j : ℕ} (hj : 4 ≤ j)
    {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hdegree : (2:ℤ)*(2:ℤ)^j = (5:ℤ)^a + s) : False := by
  have hmod := congrArg (fun x : ℤ => (x : ZMod 8)) hdegree
  push_cast at hmod
  rw [two_pow_mod_eight (by omega : 3 ≤ j), mul_zero] at hmod
  rcases Nat.even_or_odd a with he | ho
  · rw [pow_even_of_sq_eq_one (by decide : (5 : ZMod 8)^2 = 1) he] at hmod
    rcases hs with rfl | rfl
    · exact (by decide : (0 : ZMod 8) ≠ 1+1) hmod
    · have h3 := congrArg (fun x : ℤ => (x : ZMod 3)) hdegree
      push_cast at h3
      rw [show (5 : ZMod 3) = 2 by decide,
        WeilDegreeCongruences.two_pow_mod_three_of_even he] at h3
      have hzero : (2:ZMod 3)*(2:ZMod 3)^j = 0 := by
        exact h3.trans (by decide)
      exact (mul_ne_zero (by decide) (pow_ne_zero j (by decide))) hzero
  · rw [pow_odd_of_sq_eq_one (by decide : (5 : ZMod 8)^2 = 1) ho] at hmod
    rcases hs with rfl | rfl
    · exact (by decide : (0 : ZMod 8) ≠ 5+1) hmod
    · exact (by decide : (0 : ZMod 8) ≠ 5 + (-1)) hmod

/-- The `PSU(a,2)` shifts, with either representation type, have
nonzero residue modulo four while the cleared degree is divisible by four. -/
theorem no_binary_weil_degree {a j : ℕ} (ha : 2 ≤ a) (hj : 2 ≤ j)
    {s : ℤ} (hs : s = 1 ∨ s = -1 ∨ s = 2 ∨ s = -2)
    (hdegree : (3:ℤ)*(2:ℤ)^j = (2:ℤ)^a + s) : False := by
  have hmod := congrArg (fun x : ℤ => (x : ZMod 4)) hdegree
  push_cast at hmod
  have hj0 := pow_eq_zero_of_le hj (by decide : (2 : ZMod 4)^2 = 0)
  have ha0 := pow_eq_zero_of_le ha (by decide : (2 : ZMod 4)^2 = 0)
  rw [hj0, ha0, mul_zero, zero_add] at hmod
  rcases hs with rfl | rfl | rfl | rfl
  · exact (by decide : (0 : ZMod 4) ≠ (1 : ℤ)) hmod
  · exact (by decide : (0 : ZMod 4) ≠ (-1 : ℤ)) hmod
  · exact (by decide : (0 : ZMod 4) ≠ (2 : ℤ)) hmod
  · exact (by decide : (0 : ZMod 4) ≠ (-2 : ℤ)) hmod

/-- The three exceptional degree lists in the fourth-moment theorem. -/
def exceptionalDegrees : NumericalRepresentationType → Finset ℕ
  | .unitary => {6,8,10,12,14,18,26,28,45,342,1333}
  | .orthogonal => {7,8,14,18,22,23,24,52,78,133,248}
  | .symplectic => {6,10,12}

theorem no_exceptional_degree (τ : NumericalRepresentationType) {j : ℕ} (hj : 4 ≤ j) :
    2^j ∉ exceptionalDegrees τ := by
  have hmax : ∀ k ∈ exceptionalDegrees τ, k ≤ 1333 := by
    cases τ <;> decide
  have hsmall : ∀ k ∈ Finset.Icc 4 10, (2:ℕ)^k ∉ exceptionalDegrees τ := by
    cases τ <;> decide
  intro h
  have hupper : j ≤ 10 := by
    by_contra hn
    have hv : (2:ℕ)^11 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    have := hmax _ h
    omega
  exact hsmall j (Finset.mem_Icc.mpr ⟨hj,hupper⟩) h

private theorem weilTypeRestriction_shifts (τ : NumericalRepresentationType)
    {a : ℕ} {s : ℤ} (h : WeilTypeRestriction τ a s) :
    s = 1 ∨ s = -1 ∨ s = 2 ∨ s = -2 := by
  cases τ with
  | unitary =>
    change s = -((-1:ℤ)^a) at h
    rcases Nat.even_or_odd a with he | ho
    · exact Or.inr (Or.inl (by rw [h, pow_even_of_sq_eq_one (by decide) he]))
    · exact Or.inl (by rw [h, pow_odd_of_sq_eq_one (by decide) ho]; decide)
  | orthogonal => exact Or.inr (Or.inr (Or.inl h.2))
  | symplectic => exact Or.inr (Or.inr (Or.inr h.2))

/-- The exact Lie-type degree conditions for odd-base socles in the
fourth-moment alternatives, with the displayed denominator cleared. -/
def OddBaseWeilDegree : NumericalRepresentationType → ℕ → Prop
  | .unitary, d => ∃ a ≥ 2, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 2*(d:ℤ) = 3^a+s
  | .orthogonal, d => ∃ a ≥ 2, (2:ℤ)*(d:ℤ) = 5^a+1
  | .symplectic, d => ∃ a ≥ 2, (2:ℤ)*(d:ℤ) = 5^a-1

/-- The exact binary Weil degree conditions, using the existing
representation-type restriction for each of the three ambient groups. -/
def BinaryWeilDegree (τ : NumericalRepresentationType) (d : ℕ) : Prop :=
  ∃ a ≥ (match τ with | .symplectic => 5 | _ => 4),
    ∃ s : ℤ, WeilTypeRestriction τ a s ∧ 3*(d:ℤ) = 2^a+s

/-- Every non-extraspecial degree alternative in the finite fourth-moment
theorem is excluded at width at least four. -/
theorem no_nonextraspecial_degree (τ : NumericalRepresentationType) {j : ℕ} (hj : 4 ≤ j) :
    ¬ (OddBaseWeilDegree τ (2^j) ∨ BinaryWeilDegree τ (2^j) ∨
      2^j ∈ exceptionalDegrees τ) := by
  rintro (h | ⟨a,ha,s,hs,he⟩ | h)
  · cases τ with
    | unitary =>
      obtain ⟨a,ha,s,hs,he⟩ := h
      push_cast at he
      exact no_base_three_degree ha hj hs he
    | orthogonal =>
      obtain ⟨a,_,he⟩ := h
      push_cast at he
      exact no_base_five_degree hj (Or.inl rfl) he
    | symplectic =>
      obtain ⟨a,_,he⟩ := h
      push_cast at he
      exact no_base_five_degree hj (Or.inr rfl) (by simpa only [sub_eq_add_neg] using he)
  · have ha' : 2 ≤ a := by cases τ <;> simp at ha <;> omega
    push_cast at he
    exact no_binary_weil_degree ha' (by omega) (weilTypeRestriction_shifts τ hs) he
  · exact no_exceptional_degree τ hj h

/-- In the surviving prime-power degree alternative the prime is two. -/
theorem prime_eq_two_of_degree {p a j : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (h : p^a = 2^j) : p = 2 := by
  apply Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two
  rw [← h]
  simpa only [pow_one] using pow_dvd_pow p ha

end AdditiveDichotomyRebuild.NativeDyadicMomentDegrees
