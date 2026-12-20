import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpBinaryDyadic

/-! At dyadic fourth-moment-three degrees the binary point spectrum
forces the degree exponent to be the actual symplectic rank. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

noncomputable section

private theorem two_power_le_exponent_of_odd_factor {a b : ℕ} {u v : ℤ}
    (hv : Odd v) (h : (2:ℤ)^a*u=(2:ℤ)^b*v) : a ≤ b := by
  by_contra! hb
  have ha : (2:ℤ)^a = (2:ℤ)^b*((2:ℤ)^(a-b-1)*2) := by
    conv_lhs => rw [show a=b+(a-b-1+1) by omega]
    rw [pow_add,pow_succ]
  rw [ha,mul_assoc] at h
  have h' := mul_left_cancel₀ (pow_ne_zero b (by decide : (2:ℤ) ≠ 0)) h
  have hEven : Even v := by
    refine ⟨(2:ℤ)^(a-b-1)*u,?_⟩
    rw [←h']
    ring
  exact (Int.not_even_iff_odd.mpr hv) hEven

private theorem signed_two_pow_add_one_odd {j : ℕ} (hj : 0 < j)
    {s : ℤ} (hs : s=1 ∨ s= -1) : Odd ((2:ℤ)^j+s) := by
  have he : Even ((2:ℤ)^j) := ⟨(2:ℤ)^(j-1),by
    conv_lhs => rw [show j=(j-1)+1 by omega]
    rw [pow_succ,mul_two]⟩
  have ho : Odd s := by rcases hs with rfl|rfl <;> decide
  exact he.add_odd ho

/-- A dyadic form-adjoint-fixed constituent can hit the binary point
spectrum only when the exponent equals the symplectic rank. -/
theorem binary_psp_signed_point_spectrum_eq_rank {a j : ℕ}
    (ha : 4 ≤ a) (hj : 3 ≤ j) {s : ℤ} (hs : s=1 ∨ s= -1) :
    let d := (2:ℂ)^j
    let x := (2:ℂ)^a
    let N := x^2-1
    let D := d*(d+(s:ℂ))/2-1
    (D=N-1 ∨ 2*D=N-1+x ∨ 2*D=N-1-x) → a=j := by
  dsimp only
  rintro (h|h|h)
  · exfalso
    have he : (2:ℤ)^j*((2:ℤ)^j+s)=2*(((2:ℤ)^a)^2-1) := by
      exact_mod_cast (show (2:ℂ)^j*((2:ℂ)^j+(s:ℂ))=2*(((2:ℂ)^a)^2-1) by
        linear_combination 2*h)
    have hZ := congrArg (fun n : ℤ => (n:ZMod 4)) he
    push_cast at hZ
    have hJ : (2:ZMod 4)^j=0 :=
      pow_eq_zero_of_le (by omega : 2 ≤ j) (by decide : (2:ZMod 4)^2=0)
    have hA : (2:ZMod 4)^a=0 :=
      pow_eq_zero_of_le (by omega : 2 ≤ a) (by decide : (2:ZMod 4)^2=0)
    rw [hJ,hA,zero_mul] at hZ
    exact (by decide : (0:ZMod 4) ≠ 2*(0^2-1)) hZ
  · have he : (2:ℤ)^j*((2:ℤ)^j+s)=(2:ℤ)^a*((2:ℤ)^a+1) := by
      exact_mod_cast (show (2:ℂ)^j*((2:ℂ)^j+(s:ℂ))=(2:ℂ)^a*((2:ℂ)^a+1) by
        linear_combination h)
    exact le_antisymm
      (two_power_le_exponent_of_odd_factor (signed_two_pow_add_one_odd (by omega) hs) he.symm)
      (two_power_le_exponent_of_odd_factor
        (signed_two_pow_add_one_odd (by omega) (Or.inl rfl)) he)
  · have he : (2:ℤ)^j*((2:ℤ)^j+s)=(2:ℤ)^a*((2:ℤ)^a+(-1:ℤ)) := by
      exact_mod_cast (show (2:ℂ)^j*((2:ℂ)^j+(s:ℂ))=(2:ℂ)^a*((2:ℂ)^a+(-1:ℂ)) by
        linear_combination h)
    exact le_antisymm
      (two_power_le_exponent_of_odd_factor (signed_two_pow_add_one_odd (by omega) hs) he.symm)
      (two_power_le_exponent_of_odd_factor
        (signed_two_pow_add_one_odd (by omega) (Or.inr rfl)) he)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
