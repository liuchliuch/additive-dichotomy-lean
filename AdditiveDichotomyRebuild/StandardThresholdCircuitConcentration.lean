import AdditiveDichotomyRebuild.StandardThresholdCircuit
import AdditiveDichotomyRebuild.MixtureConcentration
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Concentration for the exact comparison performed by the reversible
threshold circuit. The count comparison uses the exact ceiling of the
midpoint times the trial count, so there is no threshold-rounding error. -/
namespace AdditiveDichotomyRebuild.StandardThresholdCircuit
open GateSemantics MeasureTheory ProbabilityTheory
open MixtureConcentration
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem prefixCount_full {m : ℕ} (fs : Fin m → Bit) :
    prefixCount fs m = ∑ i : Fin m, (if fs i = 1 then 1 else 0) := by
  unfold prefixCount
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]

def trials (L : ℕ) : ℕ := 64 * (L+1)^4
theorem trials_pos (L : ℕ) : 0 < trials L := by unfold trials; positivity

def gapLowerBound (L : ℕ) : ℝ := 1 / ((L:ℝ)+1)^2
def trialTolerance (L : ℕ) : ℝ := gapLowerBound L / 8
def tailRadius (L : ℕ) : ℝ := gapLowerBound L / 4

def countCut (L : ℕ) (a b : ℝ) : ℕ := ⌈(trials L : ℝ) * ((a+b)/2)⌉₊

theorem countCut_le_trials (L : ℕ) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    countCut L a b ≤ trials L := by
  apply Nat.ceil_le.mpr
  exact mul_le_of_le_one_right (by positivity) (by linarith)

private theorem exponentialBudget (L : ℕ) :
    2 * Real.exp (-(trials L : ℝ) * (tailRadius L)^2 / 2) ≤ 1/3 := by
  have he : -(trials L : ℝ) * tailRadius L ^ 2 / 2 = -2 := by
    unfold trials tailRadius gapLowerBound
    push_cast
    field_simp
    ring
  rw [he, Real.exp_neg]
  have h1 : (5/2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 := mul_self_le_mul_self (show (0:ℝ) ≤ 5/2 by norm_num) h1
  have h3 : (6:ℝ) ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    linarith
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 2)]
  linarith

def indicator {Ω : Type*} (f : Ω → Bit) (z : Ω) : ℝ := if f z = 1 then 1 else 0
theorem abs_indicator_le_one {Ω : Type*} (f : Ω → Bit) (z : Ω) : |indicator f z| ≤ 1 := by
  unfold indicator
  split_ifs <;> norm_num

def estimatedCount {Ω : Type*} {N : ℕ} (f : Ω → Bit) (xs : Fin N → Ω) : ℕ :=
  prefixCount (fun i => f (xs i)) N

theorem realCenteredMean_indicator {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (f : Ω → Bit) {N : ℕ} (hN : 0 < N) (xs : Fin N → Ω) :
    realCenteredMean p (indicator f) N xs =
      (estimatedCount f xs : ℝ) / (N:ℝ) - ∫ z, indicator f z ∂p.toMeasure := by
  have hn : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  unfold realCenteredMean estimatedCount
  rw [Finset.sum_sub_distrib, prefixCount_full]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, indicator]
  field_simp

/-- The law of the comparison on truly independent observations. Only the
two possible promises on the trial mean appear as hypotheses to each part. -/
theorem midpoint_probability_gap {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (f : Ω → Bit) (L : ℕ) (a b : ℝ) (hgap : gapLowerBound L ≤ b-a) :
    let q := ∫ z, indicator f z ∂p.toMeasure
    let μ := iidLaw p (trials L)
    let E := {xs | countCut L a b ≤ estimatedCount f xs}
    (q ≤ a + trialTolerance L → μ.real E ≤ 1/3) ∧
      (b - trialTolerance L ≤ q → 2/3 ≤ μ.real E) := by
  let q := ∫ z, indicator f z ∂p.toMeasure
  let N := trials L
  let μ := iidLaw p N
  let E : Set (Fin N → Ω) := {xs | countCut L a b ≤ estimatedCount f xs}
  let T : Set (Fin N → Ω) := {xs | tailRadius L ≤ |realCenteredMean p (indicator f) N xs|}
  have hN : 0 < N := trials_pos L
  have hn : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have ht0 : 0 ≤ tailRadius L := by unfold tailRadius gapLowerBound; positivity
  have hg0 : 0 ≤ gapLowerBound L := by unfold gapLowerBound; positivity
  have ht : μ.real T ≤ 1/3 :=
    (realCenteredMean_abs_tail p (indicator f) (abs_indicator_le_one f) N hN (tailRadius L) ht0).trans
      (exponentialBudget L)
  have hcut (xs : Fin N → Ω) : xs ∈ E ↔ (a+b)/2 ≤ (estimatedCount f xs : ℝ) / (N:ℝ) := by
    change ⌈(N:ℝ) * ((a+b)/2)⌉₊ ≤ estimatedCount f xs ↔ _
    rw [Nat.ceil_le, le_div_iff₀ hn, mul_comm (N:ℝ)]
  have hcenter (xs : Fin N → Ω) :
      realCenteredMean p (indicator f) N xs = (estimatedCount f xs : ℝ)/(N:ℝ) - q :=
    realCenteredMean_indicator p f hN xs
  change (q ≤ a + trialTolerance L → μ.real E ≤ 1/3) ∧
    (b - trialTolerance L ≤ q → 2/3 ≤ μ.real E)
  constructor
  · intro hno
    have hsubset : E ⊆ T := by
      intro xs hx
      have hcmp := (hcut xs).mp hx
      change tailRadius L ≤ |realCenteredMean p (indicator f) N xs|
      rw [hcenter]
      apply le_trans _ (le_abs_self _)
      unfold tailRadius trialTolerance at *
      linarith
    exact (measureReal_mono hsubset).trans ht
  · intro hyes
    have hsubset : Eᶜ ⊆ T := by
      intro xs hx
      have hcmp := lt_of_not_ge (fun he => hx ((hcut xs).mpr he))
      change tailRadius L ≤ |realCenteredMean p (indicator f) N xs|
      rw [hcenter]
      apply le_trans _ (neg_le_abs _)
      unfold tailRadius trialTolerance at *
      linarith
    have hc := (measureReal_mono hsubset).trans ht
    have hE : MeasurableSet E := (Set.toFinite E).countable.measurableSet
    have hsum := measureReal_add_measureReal_compl (μ := μ) hE
    have hfull : μ.real Set.univ = 1 := by simp [measureReal_def]
    rw [hfull] at hsum
    linarith

end
end AdditiveDichotomyRebuild.StandardThresholdCircuit
