import AdditiveDichotomyRebuild.Reconstruction.AlgebraicBracketRoot

/-! Bisection for a designated real root. If a sign bracket contains the
designated root and no other root, every refinement contains the same root.
Strict monotonicity on the interval suffices to establish uniqueness. -/
namespace AdditiveDichotomyReconstruction.AlgebraicIsolatedRoot
open AdditiveDichotomyReconstruction.AlgebraicHorner
open AdditiveDichotomyReconstruction.AlgebraicBisection
open AdditiveDichotomyReconstruction.AlgebraicBracketRoot

def isolates (p : List ℚ) (I : Interval) (x : ℝ) : Prop :=
  (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ) ∧ (polynomial p).eval x = 0 ∧
  ∀ y : ℝ, (I.1 : ℝ) ≤ y → y ≤ (I.2 : ℝ) →
    (polynomial p).eval y = 0 → y = x

theorem refine_nested (p : List ℚ) (I : Interval)
    (h : bracket p I) (n : ℕ) :
    I.1 ≤ (refine p I n).1 ∧ (refine p I n).2 ≤ I.2 := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
      have hs := step_nested p (refine p I n) (refine_bracket p I h n).1
      exact ⟨ih.1.trans hs.1, hs.2.trans ih.2⟩

theorem refined_contains_designated (p : List ℚ) (I : Interval)
    (h : bracket p I) (x : ℝ) (hx : isolates p I x) (n : ℕ) :
    ((refine p I n).1 : ℝ) ≤ x ∧ x ≤ ((refine p I n).2 : ℝ) := by
  obtain ⟨y, hylo, hyhi, hyroot⟩ :=
    bracket_contains_root p (refine p I n) (refine_bracket p I h n)
  obtain ⟨hnlo, hnhi⟩ := refine_nested p I h n
  have hnloR : (I.1 : ℝ) ≤ ((refine p I n).1 : ℝ) := by exact_mod_cast hnlo
  have hnhiR : ((refine p I n).2 : ℝ) ≤ (I.2 : ℝ) := by exact_mod_cast hnhi
  have he := hx.2.2.2 y (hnloR.trans hylo) (hyhi.trans hnhiR) hyroot
  simpa [he] using And.intro hylo hyhi

theorem designated_midpoint_error (p : List ℚ) (I : Interval)
    (h : bracket p I) (x : ℝ) (hx : isolates p I x) (n : ℕ) :
    |(AlgebraicBisection.midpoint (refine p I n) : ℝ) - x| ≤
      ((I.2 : ℝ) - (I.1 : ℝ)) / (2 * (2 : ℝ) ^ n) := by
  obtain ⟨hlo, hhi⟩ := refined_contains_designated p I h x hx n
  have hw : ((refine p I n).2 : ℝ) - ((refine p I n).1 : ℝ) =
      ((I.2 : ℝ) - (I.1 : ℝ)) / (2 : ℝ) ^ n := by
    exact_mod_cast refine_width p I n
  have hm : (AlgebraicBisection.midpoint (refine p I n) : ℝ) =
      (((refine p I n).1 : ℝ) + ((refine p I n).2 : ℝ)) / 2 := by
    simp [AlgebraicBisection.midpoint]
  rw [hm]
  have hb : |(((refine p I n).1 : ℝ) + ((refine p I n).2 : ℝ)) / 2 - x| ≤
      (((refine p I n).2 : ℝ) - ((refine p I n).1 : ℝ)) / 2 := by
    apply abs_le.mpr
    constructor <;> linarith
  rw [hw] at hb
  convert hb using 1 <;> ring

theorem isolates_of_strictMonoOn (p : List ℚ) (I : Interval)
    (h : bracket p I)
    (hm : StrictMonoOn (fun x : ℝ => (polynomial p).eval x)
      (Set.Icc (I.1 : ℝ) (I.2 : ℝ))) :
    ∃ x : ℝ, isolates p I x := by
  obtain ⟨x, hlo, hhi, hr⟩ := bracket_contains_root p I h
  refine ⟨x, hlo, hhi, hr, ?_⟩
  intro y hylo hyhi hyr
  exact hm.injOn ⟨hylo, hyhi⟩ ⟨hlo, hhi⟩ (hyr.trans hr.symm)

end AdditiveDichotomyReconstruction.AlgebraicIsolatedRoot
