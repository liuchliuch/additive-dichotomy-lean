import AdditiveDichotomyRebuild.Reconstruction.AlgebraicHorner

/-! Rational bisection for a polynomial with a supplied sign bracket. Each step
preserves the bracket and halves its width. Finding an initial isolating
interval and bounding the bit cost are separate tasks. -/
namespace AdditiveDichotomyReconstruction.AlgebraicBisection
open AdditiveDichotomyReconstruction.AlgebraicHorner

abbrev Interval := ℚ × ℚ

def midpoint (I : Interval) : ℚ := (I.1 + I.2) / 2

/-- The branch decision is exact rational Horner evaluation. -/
def step (p : List ℚ) (I : Interval) : Interval :=
  if evalQ p (midpoint I) ≤ 0 then (midpoint I, I.2)
  else (I.1, midpoint I)

def bracket (p : List ℚ) (I : Interval) : Prop :=
  I.1 ≤ I.2 ∧ evalQ p I.1 ≤ 0 ∧ 0 ≤ evalQ p I.2

theorem step_bracket (p : List ℚ) (I : Interval)
    (h : bracket p I) : bracket p (step p I) := by
  rcases h with ⟨horder, hlo, hhi⟩
  unfold step
  split_ifs with hm
  · exact ⟨by dsimp [midpoint]; linarith, hm, hhi⟩
  · exact ⟨by dsimp [midpoint]; linarith, hlo, le_of_lt (lt_of_not_ge hm)⟩

theorem step_nested (p : List ℚ) (I : Interval) (h : I.1 ≤ I.2) :
    I.1 ≤ (step p I).1 ∧ (step p I).2 ≤ I.2 := by
  unfold step
  split_ifs <;> dsimp [midpoint] <;> constructor <;> linarith

theorem step_width (p : List ℚ) (I : Interval) :
    (step p I).2 - (step p I).1 = (I.2 - I.1) / 2 := by
  unfold step
  split_ifs <;> dsimp [midpoint] <;> ring

def refine (p : List ℚ) (I : Interval) : ℕ → Interval
  | 0 => I
  | n + 1 => step p (refine p I n)

theorem refine_bracket (p : List ℚ) (I : Interval)
    (h : bracket p I) (n : ℕ) : bracket p (refine p I n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_bracket p _ ih

theorem refine_width (p : List ℚ) (I : Interval) (n : ℕ) :
    (refine p I n).2 - (refine p I n).1 = (I.2 - I.1) / 2 ^ n := by
  induction n with
  | zero => simp [refine]
  | succ n ih =>
      rw [refine, step_width, ih, pow_succ]
      ring

/-- All endpoints have their intended real polynomial signs. -/
theorem refine_real_signs (p : List ℚ) (I : Interval)
    (h : bracket p I) (n : ℕ) :
    (polynomial p).eval ((refine p I n).1 : ℝ) ≤ 0 ∧
    0 ≤ (polynomial p).eval ((refine p I n).2 : ℝ) := by
  obtain ⟨_, hlo, hhi⟩ := refine_bracket p I h n
  constructor
  · exact (sign_test p _).mp hlo
  · rw [eval_polynomial, ← cast_evalQ]
    exact_mod_cast hhi

end AdditiveDichotomyReconstruction.AlgebraicBisection
