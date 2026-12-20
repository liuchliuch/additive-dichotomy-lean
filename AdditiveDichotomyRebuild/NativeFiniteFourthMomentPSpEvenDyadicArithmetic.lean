import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenArithmetic

/-! The symplectic point degrees over an even extension field cannot
equal the dyadic trace-zero or form-adjoint-fixed constituent degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

noncomputable section

/-- Every scaled unsigned point spectrum over an even extension field
misses a constituent degree congruent to minus one modulo four. -/
theorem no_even_psp_scaled_point_trace_at_minus_one
    {a f : ℕ} (ha : 1 ≤ a) (hf : 2 ≤ f)
    (D : ℤ) (hD : ∃ k : ℤ, D=4*k-1) (b : ℕ) :
    let q := (2:ℂ)^f
    let x := q^a
    let N := (x^2-1)/(q-1)
    ¬ ((D:ℂ)=(b:ℂ)*(N-1) ∨ 2*(D:ℂ)=(b:ℂ)*(N-1+x) ∨
      2*(D:ℂ)=(b:ℂ)*(N-1-x)) := by
  dsimp only
  let q := (2:ℂ)^f
  let x := q^a
  let N := (x^2-1)/(q-1)
  change ¬ ((D:ℂ)=(b:ℂ)*(N-1) ∨ 2*(D:ℂ)=(b:ℂ)*(N-1+x) ∨
    2*(D:ℂ)=(b:ℂ)*(N-1-x))
  have hq : q-1 ≠ 0 := by
    have he : (1:ℕ) < 2^f :=
      (by decide : 1 < 2^2).trans_le (Nat.pow_le_pow_right (by decide) hf)
    apply sub_ne_zero.mpr
    change (2:ℂ)^f ≠ 1
    exact_mod_cast he.ne'
  have hNx : (q-1)*N=x^2-1 := by
    dsimp only [N]
    field_simp
  have hqZ : (2:ZMod 4)^f=0 :=
    pow_eq_zero_of_le hf (by decide : (2:ZMod 4)^2=0)
  have hxZ : ((2:ZMod 4)^f)^a=0 := by rw [hqZ,zero_pow (by omega : a ≠ 0)]
  have hDZ : (D:ZMod 4) = -1 := by
    obtain ⟨k,hk⟩ := hD
    rw [hk]
    push_cast
    rw [show (4:ZMod 4)=0 by decide,zero_mul,zero_sub]
  rintro (he|he|he)
  · have hmul := congrArg (fun z : ℂ => (q-1)*z) he
    have hC : (q-1)*((D:ℂ)+(b:ℂ))=(b:ℂ)*(x^2-1) := by
      linear_combination hmul+(b:ℂ)*hNx
    dsimp only [q,x] at hC
    have hI : ((2:ℤ)^f-1)*(D+(b:ℤ))=(b:ℤ)*((((2:ℤ)^f)^a)^2-1) := by
      exact_mod_cast hC
    have hZ := congrArg (fun z : ℤ => (z:ZMod 4)) hI
    push_cast at hZ
    rw [hxZ,hqZ,hDZ] at hZ
    exact (by decide : (1:ZMod 4) ≠ 0) (by linear_combination hZ)
  · have hmul := congrArg (fun z : ℂ => (q-1)*z) he
    have hC : (q-1)*(2*(D:ℂ)+(b:ℂ))=(b:ℂ)*(x^2-1+(q-1)*x) := by
      linear_combination hmul+(b:ℂ)*hNx
    dsimp only [q,x] at hC
    have hI : ((2:ℤ)^f-1)*(2*D+(b:ℤ))=
        (b:ℤ)*((((2:ℤ)^f)^a)^2-1+((2:ℤ)^f-1)*((2:ℤ)^f)^a) := by
      exact_mod_cast hC
    have hZ := congrArg (fun z : ℤ => (z:ZMod 4)) hI
    push_cast at hZ
    rw [hxZ,hqZ,hDZ] at hZ
    exact (by decide : (2:ZMod 4) ≠ 0) (by linear_combination hZ)
  · have hmul := congrArg (fun z : ℂ => (q-1)*z) he
    have hC : (q-1)*(2*(D:ℂ)+(b:ℂ))=(b:ℂ)*(x^2-1-(q-1)*x) := by
      linear_combination hmul+(b:ℂ)*hNx
    dsimp only [q,x] at hC
    have hI : ((2:ℤ)^f-1)*(2*D+(b:ℤ))=
        (b:ℤ)*((((2:ℤ)^f)^a)^2-1-((2:ℤ)^f-1)*((2:ℤ)^f)^a) := by
      exact_mod_cast hC
    have hZ := congrArg (fun z : ℤ => (z:ZMod 4)) hI
    push_cast at hZ
    rw [hxZ,hqZ,hDZ] at hZ
    exact (by decide : (2:ZMod 4) ≠ 0) (by linear_combination hZ)

theorem no_even_psp_scaled_point_trace_of_dyadic_degree
    {a f j : ℕ} (ha : 1 ≤ a) (hf : 2 ≤ f) (hj : 1 ≤ j) (b : ℕ) :
    let q := (2:ℂ)^f
    let x := q^a
    let N := (x^2-1)/(q-1)
    let D := ((2:ℂ)^j)^2-1
    ¬ (D=(b:ℂ)*(N-1) ∨ 2*D=(b:ℂ)*(N-1+x) ∨ 2*D=(b:ℂ)*(N-1-x)) := by
  let D : ℤ := ((2:ℤ)^j)^2-1
  have hD : ∃ k : ℤ, D=4*k-1 := by
    refine ⟨((2:ℤ)^(j-1))^2,?_⟩
    dsimp only [D]
    rw [show j=(j-1)+1 by omega,pow_add]
    norm_num
    ring
  simpa only [D,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one] using
    no_even_psp_scaled_point_trace_at_minus_one ha hf D hD b

theorem no_even_psp_scaled_form_trace_of_dyadic_degree
    {a f j : ℕ} (ha : 1 ≤ a) (hf : 2 ≤ f) (hj : 3 ≤ j)
    {s : ℤ} (hs : s=1 ∨ s= -1) (b : ℕ) :
    let q := (2:ℂ)^f
    let x := q^a
    let N := (x^2-1)/(q-1)
    let D := (2:ℂ)^j * ((2:ℂ)^j + (s:ℂ))/2-1
    ¬ (D=(b:ℂ)*(N-1) ∨ 2*D=(b:ℂ)*(N-1+x) ∨ 2*D=(b:ℂ)*(N-1-x)) := by
  let D : ℤ := (2:ℤ)^(j-1)*((2:ℤ)^j+s)-1
  have hD : ∃ k : ℤ, D=4*k-1 := by
    refine ⟨(2:ℤ)^(j-3)*((2:ℤ)^j+s),?_⟩
    dsimp only [D]
    rw [show j-1=(j-3)+2 by omega,pow_add]
    norm_num
    ring
  have hD' : (D:ℂ)=(2:ℂ)^j*((2:ℂ)^j+(s:ℂ))/2-1 := by
    have htwo : (2:ℂ)^j=(2:ℂ)^(j-1)*2 := by
      conv_lhs => rw [show j=(j-1)+1 by omega]
      exact pow_succ _ _
    dsimp only [D]
    push_cast
    rw [htwo]
    ring
  have h := no_even_psp_scaled_point_trace_at_minus_one ha hf D hD b
  dsimp only at h ⊢
  rwa [hD'] at h

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
