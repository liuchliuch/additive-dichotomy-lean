import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherTrace

/-! Exact point projection coefficients in the field-three unitary cases. -/

namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open scoped Matrix BigOperators

set_option maxHeartbeats 2100000

/-- The unsigned point projection of the larger augmentation degree is the
projection corresponding to the incidence eigenvalue `-z/3`. -/
theorem field_three_unsigned_projection_coefficients
    {I : Type*} [Fintype I] [DecidableEq I] (O P : Matrix I I ℂ)
    {z k b u v w : ℂ}
    (hz : z ≠ 0)
    (hk : k = (Fintype.card I : ℂ) - 3*z^2)
    (hdiag : ∀ i, O i i = 1)
    (horth : ∃ i j, i ≠ j ∧ O i j = 1) (hnon : ∃ i j, i ≠ j ∧ O i j = 0)
    (hOJ : O * rankThreeAllOnes I = k • rankThreeAllOnes I)
    (hJO : rankThreeAllOnes I * O = k • rankThreeAllOnes I)
    (hOO : O*O = (z^2/3) • 1 + (2*z/3) • O + b • rankThreeAllOnes I)
    (hP : P = u • 1 + v • O + w • rankThreeAllOnes I)
    (hPP : P*P = P) (hPJ : P * rankThreeAllOnes I = 0)
    (htr : 4*P.trace = 3*((Fintype.card I : ℂ)-1)-9*z)
    (hplus : (Fintype.card I : ℂ)-1 ≠ 9*z)
    (hminus : (Fintype.card I : ℂ)-1 ≠ -9*z)
    (hzero : 3*((Fintype.card I : ℂ)-1) ≠ 9*z) :
    P = (3/4 : ℂ) • 1 + (-3/(4*z)) • O +
      (3*(k-z)/(4*z*(Fintype.card I : ℂ))) • rankThreeAllOnes I := by
  let J := rankThreeAllOnes I
  let N := (Fintype.card I : ℂ)
  change k = N-3*z^2 at hk
  change 4*P.trace = 3*(N-1)-9*z at htr
  change N-1 ≠ 9*z at hplus
  change N-1 ≠ -9*z at hminus
  change 3*(N-1) ≠ 9*z at hzero
  obtain ⟨i,j,hij,hij₀⟩ := hnon
  obtain ⟨i',j',hij',hij₁⟩ := horth
  letI : Nonempty I := ⟨i⟩
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hJJ : J*J = N • J := by
    ext i j
    simp [J, rankThreeAllOnes, Matrix.mul_apply, N]
  have hconst : u+v*k+w*N = 0 := by
    have hprod : P*J = (u+v*k+w*N) • J := by
      rw [hP]
      change (u • 1 + v • O + w • J) * J = _
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
        show O*J = k • J from hOJ, hJJ, smul_smul, add_smul]
    rw [show P*J = 0 from hPJ] at hprod
    simpa [J, rankThreeAllOnes] using
      congrArg (fun M : Matrix I I ℂ => M i i) hprod.symm
  have htrace : P.trace = u*(N-1)+v*(N-k) := by
    have hO : O.trace = N := by simp [Matrix.trace, hdiag, N]
    have hJ : J.trace = N := by simp [Matrix.trace, J, rankThreeAllOnes, N]
    have ht : P.trace = u*N+v*N+w*N := by
      rw [hP]
      change (u • 1 + v • O + w • J).trace = _
      simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hO, hJ, N]
    linear_combination ht + hconst
  let c := 2*u*w+v^2*b+2*v*w*k+w^2*N
  have hsq : P*P = (u^2+v^2*(z^2/3)) • (1 : Matrix I I ℂ) +
      (2*u*v+v^2*(2*z/3)) • O + c • J := by
    rw [hP]
    change (u • 1 + v • O + w • J) * (u • 1 + v • O + w • J) = _
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, show O*J = k • J from hOJ, show J*O = k • J from hJO,
      show O*O = (z^2/3) • 1 + (2*z/3) • O + b • J from hOO, hJJ, smul_smul, smul_add]
    dsimp only [c]
    module
  have hcoef : (u^2+v^2*(z^2/3)-u) • (1 : Matrix I I ℂ) +
      (2*u*v+v^2*(2*z/3)-v) • O + (c-w) • J = 0 := by
    have hh := hPP
    rw [hsq, hP] at hh
    linear_combination (norm := module) hh
  have hw₀ : c-w = 0 := by
    simpa [J, rankThreeAllOnes, Matrix.one_apply, hij, hij₀] using
      congrArg (fun M : Matrix I I ℂ => M i j) hcoef
  have hv₀ : 2*u*v+v^2*(2*z/3)-v = 0 := by
    simpa [hw₀, J, rankThreeAllOnes, Matrix.one_apply, hij', hij₁] using
      congrArg (fun M : Matrix I I ℂ => M i' j') hcoef
  have hu₀ : u^2+v^2*(z^2/3)-u = 0 := by
    simpa [hv₀, hw₀, J, rankThreeAllOnes, hdiag] using
      congrArg (fun M : Matrix I I ℂ => M i i) hcoef
  have h₁ : u+v*z = 0 ∨ u+v*z = 1 := by
    apply (mul_eq_zero.mp (show (u+v*z)*((u+v*z)-1) = 0 by
      linear_combination hu₀ + z*hv₀)).imp id sub_eq_zero.mp
  have h₂ : u-v*z/3 = 0 ∨ u-v*z/3 = 1 := by
    apply (mul_eq_zero.mp (show (u-v*z/3)*((u-v*z/3)-1) = 0 by
      linear_combination hu₀ - z/3*hv₀)).imp id sub_eq_zero.mp
  have hcoords {x y : ℂ} (hx : u+v*z = x) (hy : u-v*z/3 = y) :
      u = (x+3*y)/4 ∧ v*z = 3*(x-y)/4 := by
    constructor
    · linear_combination (1/4 : ℂ)*hx + (3/4 : ℂ)*hy
    · linear_combination (3/4 : ℂ)*hx - (3/4 : ℂ)*hy
  have htrace' {x y : ℂ} (hx : u+v*z = x) (hy : u-v*z/3 = y) :
      4*P.trace = (x+3*y)*(N-1)+9*(x-y)*z := by
    obtain ⟨hu,hv⟩ := hcoords hx hy
    linear_combination 4*htrace + 4*(N-1)*hu - 4*v*hk + 12*z*hv
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · have ht := htrace' h₁ h₂
    exact False.elim (hzero (by linear_combination ht - htr))
  · obtain ⟨hu,hvz⟩ := hcoords h₁ h₂
    have hu' : u = (3/4 : ℂ) := by linear_combination hu
    have hv : v = -3/(4*z) := by
      apply (eq_div_iff (mul_ne_zero (by norm_num) hz)).2
      linear_combination 4*hvz
    have hw : w = 3*(k-z)/(4*z*N) := by
      apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hz) hN)).2
      linear_combination 4*z*hconst - 4*z*hu' - 4*k*hvz
    rw [hP, hu', hv, hw]
  · have ht := htrace' h₁ h₂
    exact False.elim (hplus (by linear_combination (1/2 : ℂ)*ht - (1/2 : ℂ)*htr))
  · have ht := htrace' h₁ h₂
    exact False.elim (hminus (by linear_combination htr - ht))

/-- The signed point projection with trace three quarters of the point count
has incidence eigenvalue `-z` on its range. -/
theorem field_three_signed_projection_coefficients
    {I : Type*} [Fintype I] [DecidableEq I] (A P : Matrix I I ℂ)
    {z u v : ℂ} (hz : z ≠ 0)
    (hdiag : ∀ i, A i i = 0) (hoff : ∃ i j, A i j ≠ 0)
    (hAA : A*A = (3*z^2) • 1 + (2*z) • A)
    (hP : P = u • 1 + v • A) (hPP : P*P = P)
    (htr : 4*P.trace = 3*(Fintype.card I : ℂ)) :
    P = (3/4 : ℂ) • 1 + (-1/(4*z)) • A := by
  let N := (Fintype.card I : ℂ)
  change 4*P.trace = 3*N at htr
  obtain ⟨i,j,hij⟩ := hoff
  letI : Nonempty I := ⟨i⟩
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hne : i ≠ j := fun h => hij (h ▸ hdiag i)
  have htrace : P.trace = u*N := by
    have ht : A.trace = 0 := by simp [Matrix.trace, hdiag]
    rw [hP, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, ht,
      smul_zero, add_zero, smul_eq_mul]
  have hu : u = (3/4 : ℂ) := by
    apply mul_right_cancel₀ hN
    linear_combination (1/4 : ℂ)*htr - htrace
  have hsq : P*P = (u^2+3*v^2*z^2) • (1 : Matrix I I ℂ) +
      (2*u*v+2*v^2*z) • A := by
    rw [hP]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hAA, smul_smul, smul_add]
    module
  have hcoef : (u^2+3*v^2*z^2-u) • (1 : Matrix I I ℂ) +
      (2*u*v+2*v^2*z-v) • A = 0 := by
    rw [hsq, hP] at hPP
    linear_combination (norm := module) hPP
  have hdiag₀ : u^2+3*v^2*z^2-u = 0 := by
    simpa [hdiag] using congrArg (fun M : Matrix I I ℂ => M i i) hcoef
  have hoff₀ : 2*u*v+2*v^2*z-v = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hij
    simpa [Matrix.one_apply, hne] using congrArg (fun M : Matrix I I ℂ => M i j) hcoef
  have hv₀ : v ≠ 0 := by
    intro hv
    rw [hu, hv] at hdiag₀
    norm_num at hdiag₀
  have hv : v = -1/(4*z) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hz)).2
    have h := (mul_eq_zero.mp (show v*(4*z*v+1) = 0 by
      linear_combination 2*hoff₀ - 4*v*hu)).resolve_left hv₀
    linear_combination h
  rw [hP, hu, hv]

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
