import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPointProjection

/-! Trace of an idempotent annihilating the constants in the rank-three
unitary line algebra. The incidence matrix here includes its diagonal. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000

theorem unitary_line_projection_trace_coefficient_cases {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (A P : Matrix X X ℂ) (x k c α β γ : ℂ)
    (diag : ∀ t, A t t = 1)
    (orth : ∃ u v, u ≠ v ∧ A u v = 1) (nonorth : ∃ u v, u ≠ v ∧ A u v = 0)
    (hAJ : A * rankThreeAllOnes X = k • rankThreeAllOnes X)
    (hJA : rankThreeAllOnes X * A = k • rankThreeAllOnes X)
    (hAA : A * A = (x ^ 2 / 2) • (1 : Matrix X X ℂ) +
      (x / 2) • A + c • rankThreeAllOnes X)
    (hsub : (Fintype.card X : ℂ) - k = 2*x^2)
    (hP : P = α • 1 + β • A + γ • rankThreeAllOnes X)
    (hPP : P * P = P) (hP1 : P * rankThreeAllOnes X = 0) (htr0 : P.trace ≠ 0) :
    let N := (Fintype.card X : ℂ)
    α+β*k+γ*N=0 ∧
      ((P.trace=N-1 ∧ α=1 ∧ β=0) ∨
       (3*P.trace=N-1+4*x ∧ α=1/3 ∧ 3*β*x=2) ∨
       (3*P.trace=2*(N-1)-4*x ∧ α=2/3 ∧ 3*β*x= -2)) := by
  let N := (Fintype.card X : ℂ)
  let J := rankThreeAllOnes X
  have hJJ : J * J = N • J := by
    ext i j
    simp [J, N, rankThreeAllOnes, Matrix.mul_apply]
  have hPJ : P * J = (α + β*k + γ*N) • J := by
    rw [hP]
    change (α • 1 + β • A + γ • J) * J = _
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, show A*J = k • J from hAJ,
      hJJ, smul_smul, add_smul]
  have hconst : α+β*k+γ*N = 0 := by
    rw [show P*J = 0 from hP1] at hPJ
    obtain ⟨i⟩ := (inferInstance : Nonempty X)
    simpa [J, rankThreeAllOnes] using congrArg (fun M : Matrix X X ℂ => M i i) hPJ.symm
  have htrace : P.trace = α*(N-1) + 2*β*x^2 := by
    have hA : A.trace = N := by simp [Matrix.trace, diag, N]
    have hJ : J.trace = N := by simp [Matrix.trace, J, rankThreeAllOnes, N]
    have ht : P.trace = α*N + β*N + γ*N := by
      rw [hP]
      change (α • 1 + β • A + γ • J).trace = _
      simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hA, hJ, N]
    exact (show P.trace = α*(N-1) + β*(N-k) by linear_combination ht + hconst).trans
      (by rw [show N-k = 2*x^2 from hsub]; ring)
  let θ := 2*α*γ + β^2*c + 2*β*γ*k + γ^2*N
  have hsquare : P*P = (α^2 + β^2*(x^2/2)) • (1 : Matrix X X ℂ) +
      (2*α*β + β^2*(x/2)) • A + θ • J := by
    rw [hP]
    change (α • 1 + β • A + γ • J) * (α • 1 + β • A + γ • J) = _
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, show A*J = k • J from hAJ, show J*A = k • J from hJA,
      show A*A = _ + c • J from hAA, hJJ, smul_smul, smul_add]
    dsimp only [θ]
    module
  have hcoef : (α^2 + β^2*(x^2/2)-α) • (1 : Matrix X X ℂ) +
      (2*α*β + β^2*(x/2)-β) • A + (θ-γ) • J = 0 := by
    rw [hsquare, hP] at hPP
    linear_combination (norm := module) hPP
  obtain ⟨i, j, hij, h0⟩ := nonorth
  have hγ : θ-γ = 0 := by
    simpa [J, rankThreeAllOnes, Matrix.one_apply, hij, h0] using
      congrArg (fun M : Matrix X X ℂ => M i j) hcoef
  obtain ⟨q, t, hqt, h1⟩ := orth
  have hβ : 2*α*β + β^2*(x/2)-β = 0 := by
    simpa [hγ, J, rankThreeAllOnes, Matrix.one_apply, hqt, h1] using
      congrArg (fun M : Matrix X X ℂ => M q t) hcoef
  have hα : α^2 + β^2*(x^2/2)-α = 0 := by
    simpa [hγ, hβ] using congrArg (fun M : Matrix X X ℂ => M i i) hcoef
  refine ⟨hconst,?_⟩
  by_cases hb0 : β = 0
  · have hprod : α*(α-1) = 0 := by rw [hb0] at hα; linear_combination hα
    rcases mul_eq_zero.mp hprod with h | h
    · exact (htr0 (by simp [htrace,hb0,h])).elim
    · have he := sub_eq_zero.mp h
      exact Or.inl ⟨by simpa [N,hb0,he] using htrace,he,hb0⟩
  have ht : 2*α + β*x/2 - 1 = 0 := by
    refine (mul_eq_zero.mp (show (2*α+β*x/2-1)*β = 0 by linear_combination hβ)).resolve_right hb0
  have hβsq : (3*β*x/2)^2 = 1 := by
    linear_combination 4*hα - ((4*α-2-β*x)/2)*ht
  rcases mul_self_eq_one_iff.mp (by simpa only [pow_two] using hβsq) with h | h
  · refine Or.inr (Or.inl ⟨?_,?_,?_⟩)
    · change 3 * P.trace = N-1+4*x
      linear_combination 3*htrace + (3/2)*(N-1)*ht - ((N-1)/2-4*x)*h
    · linear_combination ht/2-h/6
    · linear_combination 2*h
  · refine Or.inr (Or.inr ⟨?_,?_,?_⟩)
    · change 3 * P.trace = 2*(N-1)-4*x
      linear_combination 3*htrace + (3/2)*(N-1)*ht - ((N-1)/2-4*x)*h
    · linear_combination ht/2-h/6
    · linear_combination 2*h

/-- The dimensions of the three possible invariant projections. -/
theorem unitary_line_projection_trace_cases {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (A P : Matrix X X ℂ) (x k c α β γ : ℂ)
    (diag : ∀ t, A t t = 1)
    (orth : ∃ u v, u ≠ v ∧ A u v = 1) (nonorth : ∃ u v, u ≠ v ∧ A u v = 0)
    (hAJ : A * rankThreeAllOnes X = k • rankThreeAllOnes X)
    (hJA : rankThreeAllOnes X * A = k • rankThreeAllOnes X)
    (hAA : A * A = (x ^ 2 / 2) • (1 : Matrix X X ℂ) +
      (x / 2) • A + c • rankThreeAllOnes X)
    (hsub : (Fintype.card X : ℂ) - k = 2*x^2)
    (hP : P = α • 1 + β • A + γ • rankThreeAllOnes X)
    (hPP : P * P = P) (hP1 : P * rankThreeAllOnes X = 0) (htr0 : P.trace ≠ 0) :
    P.trace = (Fintype.card X : ℂ) - 1 ∨
      3 * P.trace = (Fintype.card X : ℂ) - 1 + 4*x ∨
      3 * P.trace = 2*((Fintype.card X : ℂ) - 1) - 4*x := by
  obtain ⟨_, h | h | h⟩ := unitary_line_projection_trace_coefficient_cases A P x k c α β γ
    diag orth nonorth hAJ hJA hAA hsub hP hPP hP1 htr0
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr h.1)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
