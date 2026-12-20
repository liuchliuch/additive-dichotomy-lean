import AdditiveDichotomyRebuild.Reconstruction.AlgebraicBisection
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial

/-! A rational sign bracket contains a real root. At each precision the
midpoint of the refined bracket approximates some root, with error at most half
the refined width. Identifying a prescribed root requires an isolation
hypothesis. -/
namespace AdditiveDichotomyReconstruction.AlgebraicBracketRoot
open AdditiveDichotomyReconstruction.AlgebraicHorner
open AdditiveDichotomyReconstruction.AlgebraicBisection

 theorem bracket_contains_root (p : List ℚ) (I : Interval)
    (h : bracket p I) :
    ∃ x : ℝ, (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ) ∧
      (polynomial p).eval x = 0 := by
  obtain ⟨hab, hlo, hhi⟩ := h
  have habR : (I.1 : ℝ) ≤ (I.2 : ℝ) := by exact_mod_cast hab
  have hloR : (polynomial p).eval (I.1 : ℝ) ≤ 0 :=
    (sign_test p I.1).mp hlo
  have hhiR : 0 ≤ (polynomial p).eval (I.2 : ℝ) := by
    rw [eval_polynomial, ← cast_evalQ]
    exact_mod_cast hhi
  have hc : Continuous (fun x : ℝ => (polynomial p).eval x) :=
    (polynomial p).continuous
  obtain ⟨x, hx, he⟩ :=
    intermediate_value_Icc habR hc.continuousOn ⟨hloR, hhiR⟩
  exact ⟨x, hx.1, hx.2, he⟩

 theorem refined_root_midpoint_error (p : List ℚ) (I : Interval)
    (h : bracket p I) (n : ℕ) :
    ∃ x : ℝ, (polynomial p).eval x = 0 ∧
      |(AlgebraicBisection.midpoint (refine p I n) : ℝ) - x| ≤
        ((I.2 : ℝ) - (I.1 : ℝ)) / (2 * (2 : ℝ) ^ n) := by
  obtain ⟨x, hlo, hhi, hx⟩ :=
    bracket_contains_root p (refine p I n) (refine_bracket p I h n)
  refine ⟨x, hx, ?_⟩
  have hw : ((refine p I n).2 : ℝ) - ((refine p I n).1 : ℝ) =
      ((I.2 : ℝ) - (I.1 : ℝ)) / (2 : ℝ) ^ n := by
    exact_mod_cast refine_width p I n
  have hm : (AlgebraicBisection.midpoint (refine p I n) : ℝ) =
      (((refine p I n).1 : ℝ) + ((refine p I n).2 : ℝ)) / 2 := by
    simp [AlgebraicBisection.midpoint]
  rw [hm]
  have herr : |(((refine p I n).1 : ℝ) +
      ((refine p I n).2 : ℝ)) / 2 - x| ≤
      (((refine p I n).2 : ℝ) - ((refine p I n).1 : ℝ)) / 2 := by
    apply abs_le.mpr
    constructor <;> linarith
  rw [hw] at herr
  convert herr using 1 <;> ring

end AdditiveDichotomyReconstruction.AlgebraicBracketRoot
