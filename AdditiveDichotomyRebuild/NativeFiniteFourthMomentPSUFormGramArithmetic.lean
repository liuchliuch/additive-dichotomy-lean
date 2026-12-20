import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUFormDegree

/-! The identity Weil rank selects one rank-three projection, whose two
entries give the ordinary pair traces directly. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- At the identity-charge degree, neither of the other rank-three
projection ranks can occur. -/
theorem psu_form_projection_coefficients {n d : ℕ} (hn : 8≤n)
    (hd : 3*(d:ℤ)=(2:ℤ)^n+2*(-1:ℤ)^n)
    (t α β : ℂ)
    (ht : t=(d:ℂ)*((d:ℂ)+(-1:ℂ)^n)/2-1)
    (hCases : let x := (-2:ℂ)^(n-2)
      let N := (16*x^2+4*x-2)/6
      (t=N-1 ∧ α=1 ∧ β=0) ∨
      (3*t=N-1+4*x ∧ α=1/3 ∧ 3*β*x=2) ∨
      (3*t=2*(N-1)-4*x ∧ α=2/3 ∧ 3*β*x= -2)) :
    α=1/3 ∧ β=2/(3*(-2:ℂ)^(n-2)) := by
  let a := (2:ℤ)^(n-2)
  let s := (-1:ℤ)^n
  let x := (-2:ℤ)^(n-2)
  have hs₂ : s^2=1 := by dsimp [s]; rw [←pow_mul,mul_comm n 2,pow_mul]; norm_num
  have hs : s=1 ∨ s= -1 := mul_self_eq_one_iff.mp (by simpa only [pow_two] using hs₂)
  have ha : 64≤a := by
    change (64:ℤ)≤(2:ℤ)^(n-2)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) (by omega : 6≤n-2)
  have hx : x=s*a := by
    dsimp only [x,s,a]
    rw [show (-2:ℤ)=(-1)*2 by norm_num,mul_pow]
    conv_rhs => rw [show n=2+(n-2) by omega,pow_add]
    norm_num
  have hpow : (2:ℤ)^n=4*a := by
    conv_lhs => rw [show n=2+(n-2) by omega,pow_add]
    norm_num [a]
  have hd' : 3*(d:ℂ)=4*(a:ℂ)+2*(s:ℂ) := by rw [hpow] at hd; exact_mod_cast hd
  have hxx : (x:ℂ)=(-2:ℂ)^(n-2) := by
    simp only [x,Int.cast_pow,Int.cast_neg,Int.cast_ofNat]
  have hTT : 3*t=(16*(x:ℂ)^2+4*(x:ℂ)-2)/6-1+4*(x:ℂ) := by
    have he : (d:ℂ)=(4*(a:ℂ)+2*(s:ℂ))/3 := by linear_combination hd'/3
    have hss : (s:ℂ)=(-1:ℂ)^n := by
      simp only [s,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [ht,←hss,he,hx]
    push_cast
    rcases hs with h | h <;> rw [h] <;> push_cast <;> ring
  dsimp only at hCases
  rw [←hxx] at hCases
  rcases hCases with ⟨hh,_,_⟩ | ⟨_,hα,hβ⟩ | ⟨hh,_,_⟩
  · exfalso
    have he : 16*x^2-8*x-8=0 := by
      exact_mod_cast (show 16*(x:ℂ)^2-8*(x:ℂ)-8=0 by linear_combination 3*hTT-9*hh)
    have hpos : 0≤a*(a-64) := mul_nonneg (by omega) (by omega)
    rw [hx] at he
    rcases hs with hs | hs <;> rw [hs] at he <;> nlinarith
  · refine ⟨hα,(eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))).mpr ?_⟩
    rw [←hxx]
    linear_combination hβ
  · exfalso
    have he : 16*x^2-44*x-8=0 := by
      exact_mod_cast (show 16*(x:ℂ)^2-44*(x:ℂ)-8=0 by linear_combination 6*hTT-6*hh)
    have hpos : 0≤a*(a-64) := mul_nonneg (by omega) (by omega)
    rw [hx] at he
    rcases hs with hs | hs <;> rw [hs] at he <;> nlinarith

/-- The nonorthogonal and orthogonal pair values from the selected
identity-charge projection, in the scaling used by its Gram matrix. -/
theorem psu_form_projection_pair_arithmetic {d a x s : ℂ}
    (hd : d≠0) (hx : x≠0) (hxs : x=s*a) (hs : s=1 ∨ s= -1) (hD : 3*d=4*a+2*s)
    (e : Bool) :
    let t := d*(d+s)/2-1
    let τ := d-2*a
    let N := (16*x^2+4*x-2)/6
    let k := 1+4*(x^2+x-2)/6
    let b := if e then (a+2*s)/3 else (a-4*s)/3
    (b-τ^2/d)*t=(d-τ^2/d)*(N*(if e then 2/(3*x) else 0)-1/3-(2/(3*x))*k) := by
  dsimp only
  have h : d=(4*a+2*s)/3 := by linear_combination hD/3
  cases e <;> simp <;> field_simp [hd,hx] <;> rw [h,hxs] <;>
    rcases hs with he | he <;> rw [he] <;> norm_num <;> ring

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
