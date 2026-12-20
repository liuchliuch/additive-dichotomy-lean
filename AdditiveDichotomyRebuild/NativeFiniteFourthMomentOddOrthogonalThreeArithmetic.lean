import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalFieldThree

/-! The two cubic nontrivial central weights and the complete
rank-one orbit in the fixed sector clear the signed plane-index bound. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

theorem odd_orthogonal_three_signed_arithmetic {a d N : ℕ} (ha : 4 ≤ a)
    (hd : 2^14 ≤ d)
    (hD : 86*3^(2*a-4) ≤ 9*d)
    (hdN : d*(d-1)-2 ≤ 2*N)
    (hN : (N:ℚ)*16 ≤ (3:ℚ)^(4*a-2)) : False := by
  let t : ℚ := (3:ℚ)^(2*a-4)
  let x : ℚ := d
  have ht : 0 < t := by dsimp [t]; positivity
  have hx : (2:ℚ)^14 ≤ x := by
    dsimp only [x]
    exact_mod_cast hd
  have hx₀ : 0 ≤ x := by positivity
  have h₁ : (86:ℚ)*t ≤ 9*x := by
    dsimp only [t,x]
    exact_mod_cast hD
  have hsq : (86:ℚ)^2*t^2 ≤ 81*x^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 9*x+86*t by positivity)]
  have h2 : (2:ℕ) ≤ d*(d-1) :=
    (show 2 ≤ 2*1 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
  have h2N : x*(x-1)-2 ≤ 2*(N:ℚ) := by
    have he : ((d*(d-1)-2:ℕ):ℚ) ≤ ((2*N:ℕ):ℚ) := by exact_mod_cast hdN
    rw [Nat.cast_sub h2,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one,Nat.cast_mul] at he
    exact he
  have hApprox : (999/1000:ℚ)*x^2 ≤ x*(x-1)-2 := by
    have hx' : 0 ≤ x-2000 := by norm_num at hx; linarith
    nlinarith [mul_nonneg hx₀ hx',sq_nonneg (x-2000)]
  have hPow : (3:ℚ)^(4*a-2) = 729*t^2 := by
    dsimp only [t]
    rw [← pow_mul,show 4*a-2=(2*a-4)*2+6 by omega,pow_add]
    ring
  rw [hPow] at hN
  have hContr : 0 < ((999/1000:ℚ)*(86^2/81)-729/8)*t^2 :=
    mul_pos (by norm_num) (by positivity)
  nlinarith

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
