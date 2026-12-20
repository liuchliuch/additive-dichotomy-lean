import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSignedProjection

/-! Trace constraints for the field-three signed point action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open scoped Matrix
noncomputable section
set_option maxHeartbeats 1700000

theorem field_three_signed_projection_trace_cases {I : Type*} [Fintype I] [DecidableEq I]
    (A P : Matrix I I ℂ) {z u v : ℂ}
    (hdiag : ∀ i, A i i=0) (hoff : ∃ i j, A i j≠0)
    (hAA : A*A=(3*z^2) • 1+(2*z) • A)
    (hP : P=u • 1+v • A) (hPP : P*P=P) (htr₀ : P.trace≠0) :
    let N := (Fintype.card I : ℂ)
    P.trace=N ∨ 4*P.trace=N ∨ 4*P.trace=3*N := by
  let N := (Fintype.card I : ℂ)
  have htrace : P.trace=u*N := by
    have ht : A.trace=0 := by simp [Matrix.trace,hdiag]
    rw [hP,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,ht,
      smul_zero,add_zero,smul_eq_mul]
  have hsq : P*P=(u^2+3*v^2*z^2) • (1 : Matrix I I ℂ)+(2*u*v+2*v^2*z) • A := by
    rw [hP]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,hAA,smul_smul,smul_add]
    module
  have hc : (u^2+3*v^2*z^2-u) • (1 : Matrix I I ℂ)+(2*u*v+2*v^2*z-v) • A=0 := by
    have hh := hPP
    rw [hsq,hP] at hh
    linear_combination (norm := module) hh
  obtain ⟨i,j,hij⟩ := hoff
  have hne : i≠j := fun h => hij (h ▸ hdiag i)
  have hu : u^2+3*v^2*z^2-u=0 := by
    simpa [hdiag] using congrArg (fun M : Matrix I I ℂ => M i i) hc
  have hv : 2*u*v+2*v^2*z-v=0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hij
    simpa [Matrix.one_apply,hne] using congrArg (fun M : Matrix I I ℂ => M i j) hc
  have h₁ : u+3*v*z=0 ∨ u+3*v*z=1 := by
    apply (mul_eq_zero.mp (show (u+3*v*z)*((u+3*v*z)-1)=0 by
      linear_combination hu+3*z*hv)).imp id sub_eq_zero.mp
  have h₂ : u-v*z=0 ∨ u-v*z=1 := by
    apply (mul_eq_zero.mp (show (u-v*z)*((u-v*z)-1)=0 by
      linear_combination hu-z*hv)).imp id sub_eq_zero.mp
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact False.elim (htr₀ (by linear_combination htrace+N/4*h₁+3*N/4*h₂))
  · right; right
    linear_combination 4*htrace+N*h₁+3*N*h₂
  · right; left
    linear_combination 4*htrace+N*h₁+3*N*h₂
  · left
    linear_combination htrace+N/4*h₁+3*N/4*h₂

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
