import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! A rank-three point action constrains the trace of an idempotent in
its matrix commutant when the idempotent annihilates constants. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open scoped Matrix BigOperators
noncomputable section

def rankThreeAllOnes (X : Type*) : Matrix X X ℂ := fun _ _ => 1

private theorem allOnes_sq (X : Type*) [Fintype X] :
    rankThreeAllOnes X * rankThreeAllOnes X = (Fintype.card X : ℂ) • rankThreeAllOnes X := by
  ext i j
  simp [rankThreeAllOnes, Matrix.mul_apply]

private theorem coeff_three_eq_zero {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {A : Matrix X X ℂ} (diag : ∀ x, A x x = 1)
    (orth : ∃ x y, x ≠ y ∧ A x y = 1) (nonorth : ∃ x y, x ≠ y ∧ A x y = 0)
    {α β γ : ℂ} (h : α • (1 : Matrix X X ℂ) + β • A + γ • rankThreeAllOnes X = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  obtain ⟨i,j,hij,h0⟩ := nonorth
  have hγ : γ = 0 := by
    simpa [rankThreeAllOnes, Matrix.one_apply, hij, h0] using
      congrArg (fun M : Matrix X X ℂ => M i j) h
  obtain ⟨i,j,hij,h1⟩ := orth
  have hβ : β = 0 := by
    simpa [hγ, rankThreeAllOnes, Matrix.one_apply, hij, h1] using
      congrArg (fun M : Matrix X X ℂ => M i j) h
  obtain ⟨i⟩ := (inferInstance : Nonempty X)
  have hα : α = 0 := by
    have hii := diag i
    simpa [hγ, hβ, rankThreeAllOnes, hii] using congrArg (fun M : Matrix X X ℂ => M i i) h
  exact ⟨hα,hβ,hγ⟩

/-- The three possible nonzero traces of the rank-three idempotent. -/
theorem point_projection_trace_cases {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (A P : Matrix X X ℂ) (b c s w α β γ : ℂ)
    (diag : ∀ x, A x x = 1)
    (orth : ∃ x y, x ≠ y ∧ A x y = 1) (nonorth : ∃ x y, x ≠ y ∧ A x y = 0)
    (hAJ : A * rankThreeAllOnes X = b • rankThreeAllOnes X)
    (hJA : rankThreeAllOnes X * A = b • rankThreeAllOnes X)
    (hAA : A * A = s ^ 2 • 1 + c • rankThreeAllOnes X)
    (hδ : (Fintype.card X : ℂ) - b = s * w)
    (hP : P = α • 1 + β • A + γ • rankThreeAllOnes X)
    (hPP : P * P = P) (hP1 : P * rankThreeAllOnes X = 0) (htr0 : P.trace ≠ 0) :
    P.trace = (Fintype.card X : ℂ) - 1 ∨
      2 * P.trace = (Fintype.card X : ℂ) - 1 + w ∨
      2 * P.trace = (Fintype.card X : ℂ) - 1 - w := by
  let N := (Fintype.card X : ℂ)
  let J := rankThreeAllOnes X
  have hJJ : J * J = N • J := allOnes_sq X
  have hPJ : P * J = (α + β * b + γ * N) • J := by
    rw [hP]
    change (α • 1 + β • A + γ • J) * J = _
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, show A * J = b • J from hAJ,
      hJJ, smul_smul, add_smul]
  have hconst : α + β * b + γ * N = 0 := by
    rw [show P * J = 0 from hP1] at hPJ
    obtain ⟨i⟩ := (inferInstance : Nonempty X)
    have he := congrArg (fun M : Matrix X X ℂ => M i i) hPJ.symm
    simpa [J, rankThreeAllOnes] using he
  have htrace : P.trace = α * (N - 1) + β * (N - b) := by
    have hA : A.trace = N := by simp [Matrix.trace, diag, N]
    have hJ : J.trace = N := by simp [Matrix.trace, J, rankThreeAllOnes, N]
    have ht : P.trace = α * N + β * N + γ * N := by
      rw [hP]
      change (α • 1 + β • A + γ • J).trace = _
      simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hA, hJ, N]
    linear_combination ht + hconst
  let θ := 2 * α * γ + β ^ 2 * c + 2 * β * γ * b + γ ^ 2 * N
  have hsquare : P * P = (α ^ 2 + β ^ 2 * s ^ 2) • (1 : Matrix X X ℂ) + (2 * α * β) • A + θ • J := by
    rw [hP]
    change (α • 1 + β • A + γ • J) * (α • 1 + β • A + γ • J) = _
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, show A * J = b • J from hAJ, show J * A = b • J from hJA,
      show A * A = s ^ 2 • (1 : Matrix X X ℂ) + c • J from hAA, hJJ, smul_smul, smul_add]
    dsimp only [θ]
    module
  have hcoef : (α ^ 2 + β ^ 2 * s ^ 2 - α) • (1 : Matrix X X ℂ) +
      (2 * α * β - β) • A + (θ - γ) • J = 0 := by
    have h := hPP
    rw [hsquare, hP] at h
    linear_combination (norm := module) h
  obtain ⟨hα,hβ,-⟩ := coeff_three_eq_zero diag orth nonorth hcoef
  by_cases hβ0 : β = 0
  · have eα : α * (α - 1) = 0 := by rw [hβ0] at hα; linear_combination hα
    rcases mul_eq_zero.mp eα with e0 | e1
    · exact False.elim (htr0 (by simp [htrace, hβ0, e0]))
    · left
      simpa [hβ0, sub_eq_zero.mp e1] using htrace
  · have h2α : 2 * α = 1 := by
      apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show (2 * α - 1) * β = 0 by linear_combination hβ)).resolve_right hβ0
    have hα' : α = 1 / (2 : ℂ) := by
      apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
      simpa only [mul_comm] using h2α
    have hm : (2 * β * s) * (2 * β * s) = 1 := by
      rw [hα'] at hα
      linear_combination 4 * hα
    rcases mul_self_eq_one_iff.mp hm with hplus | hminus
    · right; left
      rw [htrace, show N - b = s * w from hδ]
      linear_combination (N - 1) * h2α + w * hplus
    · right; right
      rw [htrace, show N - b = s * w from hδ]
      linear_combination (N - 1) * h2α + w * hminus

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
