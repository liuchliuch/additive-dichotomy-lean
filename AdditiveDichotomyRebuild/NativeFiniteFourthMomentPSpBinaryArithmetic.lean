import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormTraceArithmetic
import Mathlib.Tactic.FinCases

/-! Congruences at the two actual integral dihedral degrees exclude the
unsigned binary symplectic point spectrum. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

noncomputable section

private theorem odd_square_zmod_eight (z : ZMod 8) : (2*z + 1)^2 = 1 := by
  fin_cases z <;> decide

/-- For moment two the three binary point degrees are incompatible with
an odd degree. -/
theorem no_odd_psp_binary_point_trace {d a : ℕ} (hd : Odd d) (ha : 4 ≤ a) :
    let x := (2 : ℂ)^a
    let N := x^2-1
    let D := (d:ℂ)^2-1
    ¬ (D=N-1 ∨ 2*D=N-1+x ∨ 2*D=N-1-x) := by
  dsimp only
  have hx : (2 : ZMod 8)^a = 0 :=
    pow_eq_zero_of_le (by omega : 3 ≤ a) (by decide : (2 : ZMod 8)^3 = 0)
  have hD : (d : ZMod 8)^2 = 1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk]
    push_cast
    exact odd_square_zmod_eight (k : ZMod 8)
  rintro (h|h|h)
  · have he : (d:ℤ)^2 = ((2:ℤ)^a)^2-1 := by
      exact_mod_cast (show (d:ℂ)^2 = ((2:ℂ)^a)^2-1 by linear_combination h)
    have hh := congrArg (fun z : ℤ => (z : ZMod 8)) he
    push_cast at hh
    rw [hD,hx,zero_pow (by decide : 2 ≠ 0)] at hh
    exact (by decide : (1:ZMod 8) ≠ 0-1) hh
  · have he : 2*(d:ℤ)^2 = ((2:ℤ)^a)^2+(2:ℤ)^a := by
      exact_mod_cast (show 2*(d:ℂ)^2 = ((2:ℂ)^a)^2+(2:ℂ)^a by linear_combination h)
    have hh := congrArg (fun z : ℤ => (z : ZMod 8)) he
    push_cast at hh
    rw [hD,hx,zero_pow (by decide : 2 ≠ 0),mul_one,add_zero] at hh
    exact (by decide : (2:ZMod 8) ≠ 0) hh
  · have he : 2*(d:ℤ)^2 = ((2:ℤ)^a)^2-(2:ℤ)^a := by
      exact_mod_cast (show 2*(d:ℂ)^2 = ((2:ℂ)^a)^2-(2:ℂ)^a by linear_combination h)
    have hh := congrArg (fun z : ℤ => (z : ZMod 8)) he
    push_cast at hh
    rw [hD,hx,zero_pow (by decide : 2 ≠ 0),mul_one,sub_zero] at hh
    exact (by decide : (2:ZMod 8) ≠ 0) hh

private theorem d3_mod32 {d w : ℕ} (hw : 6 ≤ w)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1) :
    3*(d:ZMod 32) = -1 ∨ 3*(d:ZMod 32) = 1 := by
  have hp (k : ℕ) (hk : 5 ≤ k) : (2:ZMod 32)^k = 0 :=
    pow_eq_zero_of_le hk (by decide : (2:ZMod 32)^5 = 0)
  rcases hD with h | h
  · left
    have he := congrArg (fun z : ℤ => (z:ZMod 32)) h
    push_cast at he
    simpa only [hp w (by omega),zero_sub] using he
  · right
    have he := congrArg (fun z : ℤ => (z:ZMod 32)) h
    push_cast at he
    simpa only [hp (w-1) (by omega),zero_add] using he

/-- For moment three, no form-adjoint-fixed degree can occur at either
actual orthogonal dihedral degree. -/
theorem no_dihedral_psp_binary_form_trace {d a w : ℕ} (ha : 4 ≤ a) (hw : 6 ≤ w)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1) :
    let x := (2 : ℂ)^a
    let N := x^2-1
    let D := (d:ℂ)*((d:ℂ)+1)/2-1
    ¬ (D=N-1 ∨ 2*D=N-1+x ∨ 2*D=N-1-x) := by
  dsimp only
  have hd := d3_mod32 hw hD
  have hx : ((2 : ZMod 32)^a)^2 = 0 := by
    rw [←pow_mul]
    exact pow_eq_zero_of_le (by omega : 5 ≤ a*2) (by decide : (2:ZMod 32)^5=0)
  have hx16 : (2 : ZMod 32)^a = 0 ∨ (2 : ZMod 32)^a = 16 := by
    by_cases he : a=4
    · right
      rw [he]
      decide
    · left
      exact pow_eq_zero_of_le (by omega : 5 ≤ a) (by decide : (2:ZMod 32)^5=0)
  rintro (h|h|h)
  · have he : (d:ℤ)*((d:ℤ)+1) = 2*(((2:ℤ)^a)^2-1) := by
      exact_mod_cast (show (d:ℂ)*((d:ℂ)+1) = 2*(((2:ℂ)^a)^2-1) by linear_combination 2*h)
    have hh := congrArg (fun z : ℤ => (z:ZMod 32)) he
    push_cast at hh
    rw [hx] at hh
    exact (by decide : ∀ z : ZMod 32, (3*z = -1 ∨ 3*z = 1) →
      z*(z+1) ≠ 2*(0-1)) _ hd hh
  · have he : (d:ℤ)*((d:ℤ)+1) = ((2:ℤ)^a)^2+(2:ℤ)^a := by
      exact_mod_cast (show (d:ℂ)*((d:ℂ)+1) = ((2:ℂ)^a)^2+(2:ℂ)^a by linear_combination h)
    have hh := congrArg (fun z : ℤ => (z:ZMod 32)) he
    push_cast at hh
    rw [hx,zero_add] at hh
    exact (by decide : ∀ z y : ZMod 32, (3*z = -1 ∨ 3*z = 1) →
      (y=0 ∨ y=16) → z*(z+1) ≠ y) _ _ hd hx16 hh
  · have he : (d:ℤ)*((d:ℤ)+1) = ((2:ℤ)^a)^2-(2:ℤ)^a := by
      exact_mod_cast (show (d:ℂ)*((d:ℂ)+1) = ((2:ℂ)^a)^2-(2:ℂ)^a by linear_combination h)
    have hh := congrArg (fun z : ℤ => (z:ZMod 32)) he
    push_cast at hh
    rw [hx] at hh
    exact (by decide : ∀ z y : ZMod 32, (3*z = -1 ∨ 3*z = 1) →
      (y=0 ∨ y=16) → z*(z+1) ≠ 0-y) _ _ hd hx16 hh

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
