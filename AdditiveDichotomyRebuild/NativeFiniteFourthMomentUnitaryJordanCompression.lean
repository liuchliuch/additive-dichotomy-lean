import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUPairTrace

/-! The positive corner of a unitary transvection annihilates the span
of its opposite roots under the trace pairing. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Jordan relation of a nonorthogonal pair fixes the compression
of one root to the other's positive eigenspace. -/
theorem nonorthogonal_positive_corner (T U : Matrix ι ι ℂ)
    (hTU : T*U+U*T = -(1:Matrix ι ι ℂ)-T-U-T*U*T) :
    let P := (1/2:ℂ) • (1+T)
    P*U*P = (-1/2:ℂ) • P := by
  have h : (1+T)*U*(1+T) = -(1+T) := by
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
    linear_combination (norm := abel) hTU
  dsimp only
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,smul_neg]
  module

/-- The trace pairing of a traceless positive-corner operator with an
opposite transvection vanishes. -/
theorem nonorthogonal_positive_corner_trace_zero (T U N : Matrix ι ι ℂ)
    (hTU : T*U+U*T = -(1:Matrix ι ι ℂ)-T-U-T*U*T)
    (hnT : N*T=N) (hTn : T*N=N) (hn : N.trace=0) : (N*U).trace=0 := by
  have h₁ : (N*(T*U)).trace = (N*U).trace := by rw [←Matrix.mul_assoc,hnT]
  have h₂ : (N*(U*T)).trace = (N*U).trace := by
    rw [←Matrix.mul_assoc,Matrix.trace_mul_comm (N*U) T,←Matrix.mul_assoc,hTn]
  have h₃ : (N*(T*U*T)).trace = (N*U).trace := by
    rw [Matrix.mul_assoc T U T,←Matrix.mul_assoc N T (U*T),hnT]
    exact h₂
  have he := congrArg (fun A : Matrix ι ι ℂ => (N*A).trace) hTU
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_neg,Matrix.mul_one,Matrix.trace_add,
    Matrix.trace_sub,Matrix.trace_neg,h₁,h₂,h₃,hnT,hn] at he
  linear_combination he/4

omit [DecidableEq ι] in
/-- Jordan multiplication by an involution acts as the identity on its
positive corner. -/
theorem unitary_jordan_positive_corner_identity (T N : Matrix ι ι ℂ)
    (hnT : N*T=N) (hTn : T*N=N) : (1/2:ℂ) • (T*N+N*T)=N := by
  rw [hnT,hTn]
  module

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
