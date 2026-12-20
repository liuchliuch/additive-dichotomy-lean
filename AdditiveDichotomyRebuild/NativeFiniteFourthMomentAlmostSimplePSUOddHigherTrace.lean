import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPointProjection

/-! Trace of a rank-three idempotent for the two unequal polar eigenvalues. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2100000

/-- The polar point matrix has two distinct eigenvalues on the augmentation
space. An equivariant projection annihilating constants has one of their
two multiplicities or their sum. -/
theorem polar_point_projection_trace_cases {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A P : Matrix I I ℂ) {r s k c u v w : ℂ}
    (hdiag : ∀ i, A i i = 1)
    (horth : ∃ i j, i ≠ j ∧ A i j = 1) (hnon : ∃ i j, i ≠ j ∧ A i j = 0)
    (hAJ : A * rankThreeAllOnes I = k • rankThreeAllOnes I)
    (hJA : rankThreeAllOnes I * A = k • rankThreeAllOnes I)
    (hAA : A*A = (-r*s) • 1 + (r+s) • A + c • rankThreeAllOnes I) (hrs : r ≠ s)
    (hP : P = u • 1 + v • A + w • rankThreeAllOnes I)
    (hPP : P*P=P) (hP1 : P * rankThreeAllOnes I=0) (htr : P.trace ≠ 0) :
    let N := (Fintype.card I : ℂ)
    P.trace=N-1 ∨ (r-s)*P.trace=(N-k)-s*(N-1) ∨ (r-s)*P.trace=r*(N-1)-(N-k) := by
  let J := rankThreeAllOnes I
  let N := (Fintype.card I : ℂ)
  let e := 2*u*w + v^2*c + 2*v*w*k + w^2*N
  have hJJ : J*J=N • J := by ext i j; simp [J,rankThreeAllOnes,Matrix.mul_apply,N]
  have hPJ : P*J=(u+v*k+w*N) • J := by
    rw [hP]
    simp only [show rankThreeAllOnes I = J from rfl,Matrix.add_mul,Matrix.smul_mul,
      Matrix.one_mul,show A*J=k • J from hAJ,hJJ,smul_smul,add_smul]
  have hconst : u+v*k+w*N=0 := by
    rw [show P*J=0 from hP1] at hPJ
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    simpa [J,rankThreeAllOnes] using congrArg (fun M : Matrix I I ℂ => M i i) hPJ.symm
  have htrace : P.trace=u*(N-1)+v*(N-k) := by
    have ha : A.trace=N := by simp [Matrix.trace,hdiag,N]
    have hj : J.trace=N := by simp [Matrix.trace,J,rankThreeAllOnes,N]
    have ht : P.trace=u*N+v*N+w*N := by
      rw [hP]
      simp [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,ha,
        show (rankThreeAllOnes I).trace=N from hj,N]
    linear_combination ht+hconst
  have hs : P*P = (u^2-v^2*r*s) • (1 : Matrix I I ℂ) +
      (2*u*v+v^2*(r+s)) • A + e • J := by
    rw [hP]
    change (u • 1+v • A+w • J)*(u • 1+v • A+w • J)=_
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,show A*J=k • J from hAJ,show J*A=k • J from hJA,
      show A*A=(-r*s) • 1+(r+s) • A+c • J from hAA,hJJ,smul_smul,smul_add]
    dsimp only [e]
    module
  have hcoef : (u^2-v^2*r*s-u) • (1 : Matrix I I ℂ) +
      (2*u*v+v^2*(r+s)-v) • A + (e-w) • J = 0 := by
    have h := hPP
    rw [hs,hP] at h
    linear_combination (norm := module) h
  obtain ⟨i,j,hij,hij₀⟩ := hnon
  have he : e-w=0 := by
    simpa [J,rankThreeAllOnes,Matrix.one_apply,hij,hij₀] using
      congrArg (fun M : Matrix I I ℂ => M i j) hcoef
  obtain ⟨i',j',hij',hij₁⟩ := horth
  have hb : 2*u*v+v^2*(r+s)-v=0 := by
    simpa [he,J,rankThreeAllOnes,Matrix.one_apply,hij',hij₁] using
      congrArg (fun M : Matrix I I ℂ => M i' j') hcoef
  have ha : u^2-v^2*r*s-u=0 := by
    simpa [hb,he,J,rankThreeAllOnes,hdiag] using
      congrArg (fun M : Matrix I I ℂ => M i i) hcoef
  have hval (x : ℂ) (hx : x=r ∨ x=s) : u+v*x=0 ∨ u+v*x=1 := by
    apply (mul_eq_zero.mp (show (u+v*x)*((u+v*x)-1)=0 by
      rcases hx with rfl | rfl
      · linear_combination ha + x*hb
      · linear_combination ha + x*hb)).imp id sub_eq_zero.mp
  rcases hval r (Or.inl rfl) with h₀ | h₁ <;> rcases hval s (Or.inr rfl) with h₂ | h₃
  · have hv : v=0 := (mul_eq_zero.mp (show v*(r-s)=0 by linear_combination h₀-h₂)).resolve_right
      (sub_ne_zero.mpr hrs)
    have hu : u=0 := by simpa [hv] using h₀
    exact False.elim (htr (by simp [htrace,hu,hv]))
  · right
    right
    linear_combination (r-s)*htrace + ((N-k)-(N-1)*s)*h₀ +
      ((N-1)*r-(N-k))*h₃
  · right
    left
    linear_combination (r-s)*htrace + ((N-1)*r-(N-k))*h₂ + ((N-k)-(N-1)*s)*h₁
  · have hv : v=0 := (mul_eq_zero.mp (show v*(r-s)=0 by linear_combination h₁-h₃)).resolve_right
      (sub_ne_zero.mpr hrs)
    have hu : u=1 := by simpa [hv] using h₁
    left
    simpa [hu,hv] using htrace

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
