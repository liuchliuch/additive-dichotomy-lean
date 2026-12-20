import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! Arithmetic of the three possible traces in the binary unitary
polar-space adjacency algebra. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

/-- Clear the odd denominators of the three possible traces. -/
theorem unitary_line_spectral_trace_eqs {x : ℤ} {v t : ℕ}
    (hv : (v : ℂ) = (16*(x:ℂ)^2 + 4*(x:ℂ)-2)/6)
    (ht : (t:ℂ) = (v:ℂ)-1 ∨ 3*(t:ℂ) = (v:ℂ)-1+4*(x:ℂ) ∨
      3*(t:ℂ) = 2*((v:ℂ)-1)-4*(x:ℂ)) :
    3*(t:ℤ) = 8*x^2+2*x-4 ∨
      9*(t:ℤ) = 8*x^2+14*x-4 ∨
      9*(t:ℤ) = 16*x^2-8*x-8 := by
  rcases ht with ht | ht | ht
  · left
    exact_mod_cast (show 3*(t:ℂ) = 8*(x:ℂ)^2+2*(x:ℂ)-4 by linear_combination 3*ht+3*hv)
  · right; left
    exact_mod_cast (show 9*(t:ℂ) = 8*(x:ℂ)^2+14*(x:ℂ)-4 by linear_combination 3*ht+3*hv)
  · right; right
    exact_mod_cast (show 9*(t:ℂ) = 16*(x:ℂ)^2-8*(x:ℂ)-8 by linear_combination 3*ht+6*hv)

/-- All nonzero trace options are even. In particular they cannot have
the dimension of the form-fixed traceless summand at dyadic degree. -/
theorem unitary_line_trace_even {x : ℤ} {t : ℕ}
    (h : 3*(t:ℤ) = 8*x^2+2*x-4 ∨ 9*(t:ℤ) = 8*x^2+14*x-4 ∨
      9*(t:ℤ) = 16*x^2-8*x-8) : Even t := by
  rw [Nat.even_iff]
  rcases h with h | h | h <;> omega

private theorem four_dvd_unitary_parameter {n : ℕ} (hn : 4 ≤ n) :
    (4 : ℤ) ∣ (-2 : ℤ) ^ (n-2) := by
  refine ⟨(-2)^(n-4), ?_⟩
  rw [show n-2 = 2+(n-4) by omega, pow_add]
  norm_num

private theorem odd_unitary_square_obstructions {x d : ℤ} (hx : (4:ℤ) ∣ x) :
    (3*d^2 ≠ 8*x^2+2*x-1) ∧ (9*d^2 ≠ 8*x^2+14*x+5) := by
  obtain ⟨k,rfl⟩ := hx
  have h3 : ∀ a : ZMod 8, 3*a^2 ≠ -1 := by decide
  have h9 : ∀ a : ZMod 8, 9*a^2 ≠ 5 := by decide
  constructor <;> intro heq
  · apply h3 (d:ZMod 8)
    have h := congrArg (fun z : ℤ => (z : ZMod 8)) heq
    push_cast at h
    have h8 : (8 : ZMod 8) = 0 := by decide
    simpa only [mul_assoc, show (2:ZMod 8)*4 = 0 by decide, zero_mul, h8, zero_add, zero_sub] using
      (show 3*(d:ZMod 8)^2 = 8*(4*(k:ZMod 8))^2+(2*4)*(k:ZMod 8)-1 by
        simpa only [mul_assoc] using h)
  · apply h9 (d:ZMod 8)
    have h := congrArg (fun z : ℤ => (z : ZMod 8)) heq
    push_cast at h
    have h8 : (8 : ZMod 8) = 0 := by decide
    simpa only [show (14:ZMod 8)*4 = 0 by decide, zero_mul, h8, zero_add, zero_sub] using
      (show 9*(d:ZMod 8)^2 = 8*(4*(k:ZMod 8))^2+(14*4)*(k:ZMod 8)+5 by
        simpa only [mul_assoc] using h)

/-- At fourth moment two the retained rank-three trace forces the actual
natural unitary Weil degree, independently of the degree parity. -/
theorem unitary_line_moment_two_exact_degree {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d)
    (h : let x := (-2:ℤ)^(n-2)
      3*((d^2-1:ℕ):ℤ) = 8*x^2+2*x-4 ∨
        9*((d^2-1:ℕ):ℤ) = 8*x^2+14*x-4 ∨
        9*((d^2-1:ℕ):ℤ) = 16*x^2-8*x-8) :
    3*(d:ℤ) = (2:ℤ)^n-(-1)^n := by
  let x := (-2:ℤ)^(n-2)
  have hb : 1 ≤ d^2 := Nat.one_le_pow _ _ hd
  have hcast : ((d^2-1:ℕ):ℤ) = (d:ℤ)^2-1 := by rw [Nat.cast_sub hb]; push_cast; rfl
  change 3*((d^2-1:ℕ):ℤ) = _ ∨ 9*((d^2-1:ℕ):ℤ) = _ ∨ 9*((d^2-1:ℕ):ℤ) = _ at h
  rw [hcast] at h
  have hc := odd_unitary_square_obstructions (d := (d:ℤ)) (four_dvd_unitary_parameter hn)
  rcases h with h | h | h
  · exact (hc.1 (by linear_combination h)).elim
  · exact (hc.2 (by linear_combination h)).elim
  have hpow : 4*x = (-2:ℤ)^n := by
    conv_rhs => rw [show n = 2+(n-2) by omega, pow_add]
    norm_num [x]
  have hmul : (-2:ℤ)^n = (-1)^n*2^n := by rw [show (-2:ℤ)=(-1)*2 by norm_num, mul_pow]
  have hs : ((-1:ℤ)^n)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpos : 0 < (2:ℤ)^n - (-1)^n := by
    have h₂ : (2:ℤ) ≤ 2^n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (show 1 ≤ n by omega)
    nlinarith [hs]
  have hx : (4*x-1)*(-1)^n = (2:ℤ)^n-(-1)^n := by
    rw [hpow,hmul]
    linear_combination (2:ℤ)^n * hs
  have hD : (3*(d:ℤ))^2 = (4*x-1)^2 := by linear_combination h
  have hsame : (3*(d:ℤ))^2 = ((2:ℤ)^n-(-1)^n)^2 := by
    rw [← hx, mul_pow (4*x-1), hs, mul_one]
    exact hD
  nlinarith

/-- In dimension at least four the traces have a stronger divisibility
property, useful for testing the odd dihedral gauge dimensions. -/
theorem unitary_line_trace_four_dvd {n t : ℕ} (hn : 4 ≤ n)
    (h : let x := (-2:ℤ)^(n-2)
      3*(t:ℤ) = 8*x^2+2*x-4 ∨
      9*(t:ℤ) = 8*x^2+14*x-4 ∨
      9*(t:ℤ) = 16*x^2-8*x-8) : 4 ∣ t := by
  dsimp only at h
  obtain ⟨k,hk⟩ := four_dvd_unitary_parameter hn
  rw [hk] at h
  rw [Nat.dvd_iff_mod_eq_zero]
  rcases h with h | h | h <;> ring_nf at h <;> omega

/-- A degree divisible by four cannot have the form-fixed traceless
dimension of an actual unitary line quotient. -/
theorem unitary_line_no_four_divisible_form_degree {n d t : ℕ} {s : ℤ}
    (hn : 4 ≤ n) (hd : 4 ∣ d) (hform : 2*((t:ℤ)+1) = (d:ℤ)*((d:ℤ)+s))
    (h : let x := (-2:ℤ)^(n-2)
      3*(t:ℤ) = 8*x^2+2*x-4 ∨
      9*(t:ℤ) = 8*x^2+14*x-4 ∨
      9*(t:ℤ) = 16*x^2-8*x-8) : False := by
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := unitary_line_trace_four_dvd hn h
  rw [ha,hb] at hform
  push_cast at hform
  ring_nf at hform
  omega

/-- Neither actual dihedral degree can equal a symmetric form-fixed
degree coming from the unitary line action. -/
theorem unitary_line_no_dihedral_symmetric_trace {n w d t : ℕ}
    (hn : 4 ≤ n) (hw : 4 ≤ w)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (hform : 2*((t:ℤ)+1) = (d:ℤ)*((d:ℤ)+1))
    (h : let x := (-2:ℤ)^(n-2)
      3*(t:ℤ) = 8*x^2+2*x-4 ∨
      9*(t:ℤ) = 8*x^2+14*x-4 ∨
      9*(t:ℤ) = 16*x^2-8*x-8) : False := by
  have hpow (k : ℕ) (hk : 3 ≤ k) : (2:ZMod 8)^k = 0 := by
    conv_lhs => rw [show k=3+(k-3) by omega, pow_add]
    simp [show (2:ZMod 8)^3 = 0 by decide]
  have hbad : ∀ a : ZMod 8, (3*a = -1 ∨ 3*a = 1) → a*(a+1) ≠ 2 := by decide
  have hg : 3*(d:ZMod 8) = -1 ∨ 3*(d:ZMod 8) = 1 := by
    rcases hD with hd | hd
    · left
      have hz := congrArg (fun z:ℤ => (z:ZMod 8)) hd
      push_cast at hz
      simpa only [hpow w (by omega),zero_sub] using hz
    · right
      have hz := congrArg (fun z:ℤ => (z:ZMod 8)) hd
      push_cast at hz
      simpa only [hpow (w-1) (by omega),zero_add] using hz
  apply hbad (d:ZMod 8) hg
  obtain ⟨j,hj⟩ := unitary_line_trace_four_dvd hn h
  rw [hj] at hform
  have hz := congrArg (fun z:ℤ => (z:ZMod 8)) hform
  push_cast at hz
  rw [mul_add, ← mul_assoc, show (2:ZMod 8)*4 = 0 by decide,
    zero_mul, mul_one, zero_add] at hz
  exact hz.symm

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
