import AdditiveDichotomyRebuild.SparseWidthSeparation
import AdditiveDichotomyRebuild.SparseDensityLimits

/-!
# Sparse approximation by an irrational rotation

For any fixed finite range of positive gaps, irrationality gives a positive
lower bound on the distances of the corresponding multiples to the nearest
integer. As the error tolerances tend to zero, two exceptional indices
can no longer differ by a gap in this range. The exceptional set thus has
density zero, also along each arithmetic progression of positive step.

The indices are natural numbers. The condition `1 ≤ n` in `exceptionalSet`
leaves `δ 0` unrestricted. The preimage under `s ↦ r + h * s` includes
`s = 0` whenever `r` is exceptional.
-/

namespace AdditiveDichotomyRebuild
namespace IrrationalRotationSeparation

open Filter SparseWidthSeparation

/-- Distance to the nearest integer, with Mathlib's actual rounding function. -/
noncomputable def integerDistance (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

theorem integerDistance_nonneg (x : ℝ) : 0 ≤ integerDistance x :=
  abs_nonneg _

/-- Rounding attains the minimum among distances to every integer. -/
theorem integerDistance_le_abs_sub_int (x : ℝ) (k : ℤ) :
    integerDistance x ≤ |x - (k : ℝ)| :=
  round_le x k

/-- This is also precisely the quotient-circle norm on `ℝ / ℤ`. -/
theorem integerDistance_eq_circle_norm (x : ℝ) :
    integerDistance x = ‖(x : AddCircle (1 : ℝ))‖ := by
  exact UnitAddCircle.norm_eq.symm

/-- No infimum or approximation oracle is hidden in the distance predicate. -/
theorem integerDistance_le_iff (x ε : ℝ) :
    integerDistance x ≤ ε ↔ ∃ k : ℤ, |x - (k : ℝ)| ≤ ε := by
  constructor
  · intro hx
    exact ⟨round x, hx⟩
  · rintro ⟨k, hk⟩
    exact (integerDistance_le_abs_sub_int x k).trans hk

/-- The circle triangle inequality, proved using actual nearest integers. -/
theorem integerDistance_sub_le (x y : ℝ) :
    integerDistance (x - y) ≤ integerDistance x + integerDistance y := by
  calc
    integerDistance (x - y)
        ≤ |(x - y) - ((round x - round y : ℤ) : ℝ)| :=
      integerDistance_le_abs_sub_int (x - y) (round x - round y)
    _ = |(x - (round x : ℝ)) - (y - (round y : ℝ))| := by
      congr 1
      push_cast
      ring
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_sub _ _
    _ = integerDistance x + integerDistance y := rfl

theorem integerDistance_pos_of_irrational {x : ℝ} (hx : Irrational x) :
    0 < integerDistance x := by
  exact abs_pos.mpr (sub_ne_zero.mpr (hx.ne_int (round x)))

/-- Every positive integer multiple has strictly positive circle distance. -/
theorem integerDistance_nat_mul_pos {θ : ℝ} (hθ : Irrational θ)
    {j : ℕ} (hj : 0 < j) :
    0 < integerDistance ((j : ℝ) * θ) := by
  exact integerDistance_pos_of_irrational (hθ.natCast_mul (Nat.ne_of_gt hj))

/-- Construct a positive common lower bound for all gaps `1,...,L`.

The successor step takes `min` of the already constructed bound and the
next actual circle distance. The empty family starts with `1`, so no
nonempty-minimum convention or separation hypothesis is needed.
-/
theorem exists_positive_separation_margin {θ : ℝ} (hθ : Irrational θ) (L : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ε ≤ integerDistance ((j : ℝ) * θ) := by
  induction L with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intro j hj hjL
    omega
  | succ L ih =>
    obtain ⟨ε, hε, hbound⟩ := ih
    have hnext : 0 < integerDistance (((L + 1 : ℕ) : ℝ) * θ) :=
      integerDistance_nat_mul_pos hθ (by omega)
    refine ⟨min ε (integerDistance (((L + 1 : ℕ) : ℝ) * θ)),
      lt_min_iff.mpr ⟨hε, hnext⟩, ?_⟩
    intro j hj hjL
    by_cases hjold : j ≤ L
    · exact (min_le_left _ _).trans (hbound j hj hjold)
    · have hjeq : j = L + 1 := by omega
      subst j
      exact min_le_right _ _

/-- The exact exceptional set from the source, excluding the index `0`. -/
def exceptionalSet (θ β : ℝ) (δ : ℕ → ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ integerDistance ((n : ℝ) * θ + β) ≤ δ n}

@[simp] theorem mem_exceptionalSet {θ β : ℝ} {δ : ℕ → ℝ} {n : ℕ} :
    n ∈ exceptionalSet θ β δ ↔
      1 ≤ n ∧ integerDistance ((n : ℝ) * θ + β) ≤ δ n := Iff.rfl

@[simp] theorem zero_not_mem_exceptionalSet (θ β : ℝ) (δ : ℕ → ℝ) :
    0 ∉ exceptionalSet θ β δ := by
  simp [exceptionalSet]

/-- Irrationality and shrinking errors imply every prescribed tail spacing.

Nonnegativity of `δ` is not needed for this stronger intermediate result:
negative errors simply exclude that index from the actual exceptional set.
-/
theorem separatedAfter_exceptionalSet {θ β : ℝ} {δ : ℕ → ℝ}
    (hθ : Irrational θ) (hδ : Tendsto δ atTop (nhds 0))
    (d : ℕ) (hd : 0 < d) :
    ∃ T, SeparatedAfter (exceptionalSet θ β δ) d T := by
  obtain ⟨ε, hε, hmargin⟩ := exists_positive_separation_margin hθ (d - 1)
  have hsmall : ∀ᶠ n : ℕ in atTop, δ n < ε / 2 :=
    hδ.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨T, ?_⟩
  intro x y hx hy hxT hyT hxy
  by_contra hgap
  have hjpos : 0 < y - x := by omega
  have hjbound : y - x ≤ d - 1 := by omega
  have hlower := hmargin (y - x) hjpos hjbound
  have hphase : (((y - x : ℕ) : ℝ) * θ) =
      ((y : ℝ) * θ + β) - ((x : ℝ) * θ + β) := by
    rw [Nat.cast_sub (Nat.le_of_lt hxy)]
    ring
  have hupper : integerDistance (((y - x : ℕ) : ℝ) * θ) ≤ δ y + δ x := by
    rw [hphase]
    exact (integerDistance_sub_le _ _).trans (add_le_add hy.2 hx.2)
  have hxsmall := hT x hxT
  have hysmall := hT y hyT
  linarith

/-- Complete natural-density conclusion, composed with the real-limit proof. -/
theorem hasNaturalDensityZero_exceptionalSet {θ β : ℝ} {δ : ℕ → ℝ}
    (hθ : Irrational θ) (hδ : Tendsto δ atTop (nhds 0)) :
    HasNaturalDensityZero (exceptionalSet θ β δ) := by
  apply SparseDensityLimits.hasNaturalDensityZero_of_separatedAfter
  exact separatedAfter_exceptionalSet hθ hδ

/-- Relative exceptional indices on the actual progression `r + h*s`.

In particular, `s = 0` is retained if `r` itself is a positive exceptional
integer. This set is not incorrectly identified with a set requiring `s ≥ 1`.
-/
def progressionExceptionalSet (θ β : ℝ) (δ : ℕ → ℝ) (r h : ℕ) : Set ℕ :=
  (fun s : ℕ => r + h * s) ⁻¹' exceptionalSet θ β δ

/-- A positive-step progression tends to infinity fast enough to reindex `δ`. -/
theorem tendsto_errors_on_progression {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (nhds 0)) (r : ℕ) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun s : ℕ => δ (r + h * s)) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hδ ε hε
  refine ⟨T, ?_⟩
  intro s hs
  apply hT
  have hmul := Nat.mul_le_mul_right s (show 1 ≤ h by omega)
  simp only [one_mul] at hmul
  omega

/-- The source's progression argument really uses the irrational frequency `h*θ`. -/
theorem irrational_progression_frequency {θ : ℝ} (hθ : Irrational θ)
    {h : ℕ} (hh : 0 < h) : Irrational ((h : ℝ) * θ) :=
  hθ.natCast_mul (Nat.ne_of_gt hh)

theorem progression_phase (θ β : ℝ) (r h s : ℕ) :
    ((r + h * s : ℕ) : ℝ) * θ + β =
      (s : ℝ) * ((h : ℝ) * θ) + ((r : ℝ) * θ + β) := by
  push_cast
  ring

/-- Beyond `s = 0`, the reindexed set is exactly the transformed rotation set. -/
theorem mem_progressionExceptionalSet_iff {θ β : ℝ} {δ : ℕ → ℝ}
    {r h s : ℕ} (hh : 0 < h) (hs : 1 ≤ s) :
    s ∈ progressionExceptionalSet θ β δ r h ↔
      s ∈ exceptionalSet ((h : ℝ) * θ) ((r : ℝ) * θ + β)
        (fun k => δ (r + h * k)) := by
  have hn : 1 ≤ r + h * s := by
    have hmul := Nat.mul_le_mul_right s (show 1 ≤ h by omega)
    simp only [one_mul] at hmul
    omega
  change (1 ≤ r + h * s ∧
      integerDistance (((r + h * s : ℕ) : ℝ) * θ + β) ≤ δ (r + h * s)) ↔
    (1 ≤ s ∧ integerDistance
      ((s : ℝ) * ((h : ℝ) * θ) + ((r : ℝ) * θ + β)) ≤ δ (r + h * s))
  rw [progression_phase]
  simp only [hn, hs, true_and]

/-- Tail separation on a progression, including the exact finite-origin correction. -/
theorem separatedAfter_progressionExceptionalSet {θ β : ℝ} {δ : ℕ → ℝ}
    (hθ : Irrational θ) (hδ : Tendsto δ atTop (nhds 0))
    (r : ℕ) {h : ℕ} (hh : 0 < h) (d : ℕ) (hd : 0 < d) :
    ∃ T, SeparatedAfter (progressionExceptionalSet θ β δ r h) d T := by
  have hfreq := irrational_progression_frequency hθ hh
  have herr := tendsto_errors_on_progression hδ r hh
  obtain ⟨T, hsep⟩ := separatedAfter_exceptionalSet
    (β := (r : ℝ) * θ + β) hfreq herr d hd
  refine ⟨max T 1, ?_⟩
  intro x y hx hy hxT hyT hxy
  have hxone : 1 ≤ x := (le_max_right T 1).trans hxT
  have hyone : 1 ≤ y := (le_max_right T 1).trans hyT
  apply hsep
  · exact (mem_progressionExceptionalSet_iff hh hxone).mp hx
  · exact (mem_progressionExceptionalSet_iff hh hyone).mp hy
  · exact (le_max_left T 1).trans hxT
  · exact (le_max_left T 1).trans hyT
  · exact hxy

/-- Relative density zero means the actual count of bad progression indices divided by `N`. -/
theorem hasNaturalDensityZero_progressionExceptionalSet {θ β : ℝ} {δ : ℕ → ℝ}
    (hθ : Irrational θ) (hδ : Tendsto δ atTop (nhds 0))
    (r : ℕ) {h : ℕ} (hh : 0 < h) :
    HasNaturalDensityZero (progressionExceptionalSet θ β δ r h) := by
  apply SparseDensityLimits.hasNaturalDensityZero_of_separatedAfter
  exact separatedAfter_progressionExceptionalSet hθ hδ r hh

/-- Source-facing sparse-rotation statement, with nonnegative errors for `n ≥ 1`.

The proof establishes the stronger result without needing nonnegativity, so
the source assumption is retained here without imposing any condition at `0`.
There is no conclusion of cofinite avoidance.
-/
theorem sparse_rotation {θ β : ℝ} {δ : ℕ → ℝ}
    (hθ : Irrational θ) (_hδnonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ δ n)
    (hδ : Tendsto δ atTop (nhds 0)) :
    HasNaturalDensityZero (exceptionalSet θ β δ) ∧
      ∀ r h : ℕ, 0 < h →
        HasNaturalDensityZero (progressionExceptionalSet θ β δ r h) := by
  refine ⟨hasNaturalDensityZero_exceptionalSet hθ hδ, ?_⟩
  intro r h hh
  exact hasNaturalDensityZero_progressionExceptionalSet hθ hδ r hh

end IrrationalRotationSeparation
end AdditiveDichotomyRebuild
