import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpBinaryArithmetic

/-! The actual D3 degrees fail each unsigned symplectic point spectrum
over an even extension field in rank at least three. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

noncomputable section
set_option maxHeartbeats 2800000

private theorem zmod64_two_pow (k : ℕ) (hk : 6 ≤ k) : (2 : ZMod 64)^k = 0 :=
  pow_eq_zero_of_le hk (by decide : (2 : ZMod 64)^6 = 0)

private theorem dihedral_degree_mod64 {d w : ℕ} (hw : 7 ≤ w)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1) :
    3*(d:ZMod 64) = -1 ∨ 3*(d:ZMod 64) = 1 := by
  rcases hD with h | h
  · left
    have he := congrArg (fun z : ℤ => (z:ZMod 64)) h
    push_cast at he
    simpa only [zmod64_two_pow w (by omega),zero_sub] using he
  · right
    have he := congrArg (fun z : ℤ => (z:ZMod 64)) h
    push_cast at he
    simpa only [zmod64_two_pow (w-1) (by omega),zero_add] using he

private theorem even_field_size_mod64 {f : ℕ} (hf : 2 ≤ f) :
    let q := (2:ZMod 64)^f
    q=4 ∨ q=8 ∨ q=16 ∨ q=32 ∨ q=0 := by
  dsimp only
  by_cases h : f < 6
  · interval_cases f <;> decide
  · exact Or.inr (Or.inr (Or.inr (Or.inr (zmod64_two_pow f (by omega)))))

private theorem even_field_power_mod64 {f a : ℕ} (hf : 2 ≤ f) (ha : 3 ≤ a) :
    ((2:ZMod 64)^f)^a = 0 := by
  rw [←pow_mul]
  exact zmod64_two_pow _ ((by decide : 6 ≤ 2*3).trans (Nat.mul_le_mul hf ha))

private theorem even_field_size_complex_sub_ne_zero {f : ℕ} (hf : 2 ≤ f) :
    (2:ℂ)^f - 1 ≠ 0 := by
  have he : (1:ℕ) < 2^f :=
    (by decide : 1 < 2^2).trans_le (Nat.pow_le_pow_right (by decide) hf)
  exact sub_ne_zero.mpr (by exact_mod_cast he.ne')

theorem dihedral_residues_mod64 {d : ZMod 64}
    (hd : 3*d = -1 ∨ 3*d = 1) : d = 21 ∨ d = 43 := by
  have hInv : (43 : ZMod 64)*3 = 1 := by decide
  rcases hd with hd | hd
  · left
    calc
      d = (43*3)*d := by rw [hInv,one_mul]
      _ = 43*(3*d) := mul_assoc _ _ _
      _ = 21 := by rw [hd]; decide
  · right
    calc
      d = (43*3)*d := by rw [hInv,one_mul]
      _ = 43*(3*d) := mul_assoc _ _ _
      _ = 43 := by rw [hd,mul_one]

private theorem dihedral_mod64_exclusions (q d : ZMod 64)
    (hq : q=4 ∨ q=8 ∨ q=16 ∨ q=32 ∨ q=0)
    (hd : 3*d = -1 ∨ 3*d = 1) :
    (q-1)*d^2 ≠ 0-1 ∧
      2*(q-1)*d^2 ≠ q-2 ∧
      (q-1)*(d*(d+1)) ≠ 2*(0-1) ∧
      (q-1)*(d*(d+1)-2) ≠ -q := by
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    rcases dihedral_residues_mod64 hd with rfl | rfl <;> decide

/-- The trace-zero dimension of either original D3 degree is excluded
from the unsigned point spectrum over every even extension field. -/
theorem no_dihedral_psp_even_extension_point_trace {d a f w : ℕ}
    (ha : 3 ≤ a) (hf : 2 ≤ f) (hw : 7 ≤ w)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1) :
    let q := (2:ℂ)^f
    let x := q^a
    let N := (x^2-1)/(q-1)
    let D := (d:ℂ)^2-1
    ¬ (D=N-1 ∨ 2*D=N-1+x ∨ 2*D=N-1-x) := by
  dsimp only
  let q := (2:ℂ)^f
  let x := q^a
  change ¬ ((d:ℂ)^2-1=(x^2-1)/(q-1)-1 ∨
    2*((d:ℂ)^2-1)=(x^2-1)/(q-1)-1+x ∨
    2*((d:ℂ)^2-1)=(x^2-1)/(q-1)-1-x)
  have hq : q-1 ≠ 0 := even_field_size_complex_sub_ne_zero hf
  have hzD := dihedral_degree_mod64 hw hD
  have hzQ := even_field_size_mod64 hf
  have hzX := even_field_power_mod64 hf ha
  have hMod := dihedral_mod64_exclusions _ _ hzQ hzD
  rintro (h|h|h)
  · have h' : (d:ℂ)^2 = (x^2-1)/(q-1) := by linear_combination h
    have he := (eq_div_iff hq).mp h'
    have hInt : ((2:ℤ)^f-1)*(d:ℤ)^2=(((2:ℤ)^f)^a)^2-1 := by
      apply Int.cast_injective (α := ℂ)
      push_cast
      change (q-1)*(d:ℂ)^2=x^2-1
      linear_combination he
    have hh := congrArg (fun z : ℤ => (z:ZMod 64)) hInt
    push_cast at hh
    rw [hzX,zero_pow (by decide : 2≠0)] at hh
    exact hMod.1 hh
  · have h' : 2*(d:ℂ)^2-1-x=(x^2-1)/(q-1) := by linear_combination h
    have he := (eq_div_iff hq).mp h'
    have hInt : 2*((2:ℤ)^f-1)*(d:ℤ)^2=(((2:ℤ)^f)^a)^2+(2:ℤ)^f-2+
        ((2:ℤ)^f-1)*((2:ℤ)^f)^a := by
      apply Int.cast_injective (α := ℂ)
      push_cast
      change 2*(q-1)*(d:ℂ)^2=x^2+q-2+(q-1)*x
      linear_combination he
    have hh := congrArg (fun z : ℤ => (z:ZMod 64)) hInt
    push_cast at hh
    rw [hzX,zero_pow (by decide : 2≠0),zero_add,mul_zero,add_zero] at hh
    exact hMod.2.1 hh
  · have h' : 2*(d:ℂ)^2-1+x=(x^2-1)/(q-1) := by linear_combination h
    have he := (eq_div_iff hq).mp h'
    have hInt : 2*((2:ℤ)^f-1)*(d:ℤ)^2=(((2:ℤ)^f)^a)^2+(2:ℤ)^f-2-
        ((2:ℤ)^f-1)*((2:ℤ)^f)^a := by
      apply Int.cast_injective (α := ℂ)
      push_cast
      change 2*(q-1)*(d:ℂ)^2=x^2+q-2-(q-1)*x
      linear_combination he
    have hh := congrArg (fun z : ℤ => (z:ZMod 64)) hInt
    push_cast at hh
    rw [hzX,zero_pow (by decide : 2≠0),zero_add,mul_zero,sub_zero] at hh
    exact hMod.2.1 hh

/-- The symmetric traceless dimension of either original D3 degree is
excluded from the same point spectrum. -/
theorem no_dihedral_psp_even_extension_form_trace {d a f w : ℕ}
    (ha : 3 ≤ a) (hf : 2 ≤ f) (hw : 7 ≤ w)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1) :
    let q := (2:ℂ)^f
    let x := q^a
    let N := (x^2-1)/(q-1)
    let D := (d:ℂ)*((d:ℂ)+1)/2-1
    ¬ (D=N-1 ∨ 2*D=N-1+x ∨ 2*D=N-1-x) := by
  dsimp only
  let q := (2:ℂ)^f
  let x := q^a
  change ¬ ((d:ℂ)*((d:ℂ)+1)/2-1=(x^2-1)/(q-1)-1 ∨
    2*((d:ℂ)*((d:ℂ)+1)/2-1)=(x^2-1)/(q-1)-1+x ∨
    2*((d:ℂ)*((d:ℂ)+1)/2-1)=(x^2-1)/(q-1)-1-x)
  have hq : q-1 ≠ 0 := even_field_size_complex_sub_ne_zero hf
  have hzD := dihedral_degree_mod64 hw hD
  have hzQ := even_field_size_mod64 hf
  have hzX := even_field_power_mod64 hf ha
  have hMod := dihedral_mod64_exclusions _ _ hzQ hzD
  rintro (h|h|h)
  · have h' : (d:ℂ)*((d:ℂ)+1)/2=(x^2-1)/(q-1) := by linear_combination h
    have he := (eq_div_iff hq).mp h'
    have hInt : ((2:ℤ)^f-1)*((d:ℤ)*((d:ℤ)+1))=2*((((2:ℤ)^f)^a)^2-1) := by
      apply Int.cast_injective (α := ℂ)
      push_cast
      change (q-1)*((d:ℂ)*((d:ℂ)+1))=2*(x^2-1)
      linear_combination 2*he
    have hh := congrArg (fun z : ℤ => (z:ZMod 64)) hInt
    push_cast at hh
    rw [hzX,zero_pow (by decide : 2≠0)] at hh
    exact hMod.2.2.1 hh
  · have h' : (d:ℂ)*((d:ℂ)+1)-1-x=(x^2-1)/(q-1) := by linear_combination h
    have he := (eq_div_iff hq).mp h'
    have hInt : ((2:ℤ)^f-1)*((d:ℤ)*((d:ℤ)+1)-2)=
        (((2:ℤ)^f)^a)^2-(2:ℤ)^f+((2:ℤ)^f-1)*((2:ℤ)^f)^a := by
      apply Int.cast_injective (α := ℂ)
      push_cast
      change (q-1)*((d:ℂ)*((d:ℂ)+1)-2)=x^2-q+(q-1)*x
      linear_combination he
    have hh := congrArg (fun z : ℤ => (z:ZMod 64)) hInt
    push_cast at hh
    rw [hzX,zero_pow (by decide : 2≠0),zero_sub,mul_zero,add_zero] at hh
    exact hMod.2.2.2 hh
  · have h' : (d:ℂ)*((d:ℂ)+1)-1+x=(x^2-1)/(q-1) := by linear_combination h
    have he := (eq_div_iff hq).mp h'
    have hInt : ((2:ℤ)^f-1)*((d:ℤ)*((d:ℤ)+1)-2)=
        (((2:ℤ)^f)^a)^2-(2:ℤ)^f-((2:ℤ)^f-1)*((2:ℤ)^f)^a := by
      apply Int.cast_injective (α := ℂ)
      push_cast
      change (q-1)*((d:ℂ)*((d:ℂ)+1)-2)=x^2-q-(q-1)*x
      linear_combination he
    have hh := congrArg (fun z : ℤ => (z:ZMod 64)) hInt
    push_cast at hh
    rw [hzX,zero_pow (by decide : 2≠0),zero_sub,mul_zero,sub_zero] at hh
    exact hMod.2.2.2 hh

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
