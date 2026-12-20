import AdditiveDichotomyRebuild.AdmissibleLieClosure

/-!
# Explicit mathematical repetition and word budgets for clean Lie closure

The input hypothesis supplies only elementary A and B flows, at either sign
of time, with an integer inverse-accuracy budget. The conclusions construct
sum/bracket words, their complete endpoints, and explicit output lengths.
There is no input assumption of Lie closure, a local Taylor oracle, or an
encoded polynomial-time compiler. The last theorems prove actual polynomial
word-count formulas, not classical bit-runtime or computability of choices.
-/
namespace AdditiveDichotomyRebuild.AdmissibleLieClosureBudgets

open WeakCompressionBounds GroupCommutatorBounds AdmissibleLieClosure
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Primitive-flow simulation is the only synthesis premise. Both the
number of actual matrix letters and ancillary qubit capacity are bounded.
`Q` is a complete finite computational basis; all labels are selected. -/
def HasCleanFlow (A : Operator D) (gateBudget auxBudget : ℝ → ℕ → ℕ) : Prop :=
  ∀ (t : ℝ) (k : ℕ), 0 < k → ∃ u : CleanWord D,
    u.Approximates (NormedSpace.exp (t • A)) (1 / (k : ℝ)) ∧
    u.length ≤ gateBudget t k ∧ Fintype.card u.Q ≤ 2 ^ auxBudget t k

/-- Allocate half the total accuracy to the two elementary implementations. -/
theorem sum_implementation_budget (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    (r : ℝ) * (1 / (4 * r * k : ℕ) + 1 / (4 * r * k : ℕ)) =
      (1 / (k : ℝ)) / 2 := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  push_cast
  field_simp
  ring

/-- Four independent signed-time calls share half the total error budget. -/
theorem bracket_implementation_budget (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    4 * (r : ℝ) * (1 / (8 * r * k : ℕ)) = (1 / (k : ℝ)) / 2 := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  push_cast
  field_simp
  ring

/-- A concrete sufficient repetition threshold for the sum analytic error. -/
theorem sum_analytic_budget (C : ℝ) (_hC : 0 ≤ C) (r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hlarge : 2 * (k : ℝ) * C ≤ (r : ℝ)) : C / r ≤ (1 / (k : ℝ)) / 2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply (div_le_iff₀ hr').2
  have hh : 2 * C ≤ (r : ℝ) / k := (le_div_iff₀ hk').2 (by nlinarith)
  calc
    C ≤ ((r : ℝ) / k) / 2 := by linarith
    _ = _ := by ring

/-- Squaring the cubic-error coefficient gives a sufficient bracket budget. -/
theorem bracket_analytic_budget (C : ℝ) (hC : 0 ≤ C) (r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hlarge : (2 * (k : ℝ) * C) ^ 2 ≤ (r : ℝ)) :
    C / Real.sqrt r ≤ (1 / (k : ℝ)) / 2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 2 * (k : ℝ) * C ≤ Real.sqrt r := by
    exact (Real.le_sqrt (by positivity) hr'.le).2 hlarge
  apply (div_le_iff₀ (Real.sqrt_pos.2 hr')).2
  have hh : 2 * C ≤ Real.sqrt r / k := (le_div_iff₀ hk').2 (by nlinarith)
  nlinarith [show (1 / (k : ℝ)) * Real.sqrt r = Real.sqrt r / k by ring]

/-- A natural explicit choice meets every finite list of real thresholds. -/
def repetitions (x y : ℝ) : ℕ := ⌈max 1 (max x y)⌉₊ + 1

theorem repetitions_pos (x y : ℝ) : 0 < repetitions x y := by unfold repetitions; omega

theorem le_repetitions_left (x y : ℝ) : x ≤ (repetitions x y : ℝ) := by
  have h := (le_max_left x y).trans (le_max_right (1 : ℝ) (max x y))
  have hc := Nat.le_ceil (max 1 (max x y))
  dsimp [repetitions]
  push_cast
  linarith

theorem le_repetitions_right (x y : ℝ) : y ≤ (repetitions x y : ℝ) := by
  have h := (le_max_right x y).trans (le_max_right (1 : ℝ) (max x y))
  have hc := Nat.le_ceil (max 1 (max x y))
  dsimp [repetitions]
  push_cast
  linarith

/-- Explicit sum schedule, linear in integer target inverse accuracy. -/
def sumRepetitions (A B : Operator D) (t : ℝ) (k : ℕ) : ℕ :=
  repetitions (|t| * (‖A‖ + ‖B‖)) (6 * (k : ℝ) * t ^ 2 * (‖A‖ + ‖B‖) ^ 2)

/-- Explicit bracket schedule, quadratic in integer target inverse accuracy. -/
def bracketRepetitions (A B : Operator D) (t : ℝ) (k : ℕ) : ℕ :=
  repetitions (4 * |t| * (‖A‖ + ‖B‖) ^ 2)
    ((28 * (k : ℝ) * |t| * Real.sqrt |t| * (‖A‖ + ‖B‖) ^ 3) ^ 2)

/-- Clean sum closure with only primitive simulation hypotheses. The word
is constructed by fresh composition, and uses exactly two calls per step. -/
theorem exists_sum_word (A B : Operator D)
    (hA : A ∈ skewAdjoint (Operator D)) (hB : B ∈ skewAdjoint (Operator D))
    (gA aA gB aB : ℝ → ℕ → ℕ)
    (simA : HasCleanFlow A gA aA) (simB : HasCleanFlow B gB aB)
    (t : ℝ) (k r : ℕ) (hk : 0 < k) (hr : 0 < r)
    (hsmall : |t| * (‖A‖ + ‖B‖) ≤ (r : ℝ))
    (hlarge : 6 * (k : ℝ) * t ^ 2 * (‖A‖ + ‖B‖) ^ 2 ≤ (r : ℝ)) :
    ∃ u : CleanWord D,
      u.Approximates (NormedSpace.exp (t • (A + B))) (1 / (k : ℝ)) ∧
      u.length ≤ r * (gA (t / r) (4 * r * k) + gB (t / r) (4 * r * k)) ∧
      Fintype.card u.Q ≤ 2 ^ (r * (aA (t / r) (4 * r * k) + aB (t / r) (4 * r * k))) := by
  have hp : 0 < 4 * r * k := by positivity
  obtain ⟨u, hu, hlenU, hauxU⟩ := simA (t / r) (4 * r * k) hp
  obtain ⟨v, hv, hlenV, hauxV⟩ := simB (t / r) (4 * r * k) hp
  refine ⟨sumWord u v r, ?_, ?_, ?_⟩
  · have he := sumWord_error A B hA hB t r hr hsmall u v _ _ hu hv
    rw [sum_implementation_budget r k hr hk] at he
    apply he.mono
    have ha := sum_analytic_budget (3 * t ^ 2 * (‖A‖ + ‖B‖) ^ 2) (by positivity) r k hr hk
      (by nlinarith [hlarge])
    linarith
  · rw [sumWord_length]
    exact Nat.mul_le_mul_left r (Nat.add_le_add hlenU hlenV)
  · rw [sumWord_card]
    calc
      _ ≤ (2 ^ aA (t / r) (4 * r * k) * 2 ^ aB (t / r) (4 * r * k)) ^ r :=
        Nat.pow_le_pow_left (Nat.mul_le_mul hauxU hauxV) r
      _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; ring

/-- The explicitly rounded schedule requires no residual rate hypothesis. -/
theorem exists_sum_word_scheduled (A B : Operator D)
    (hA : A ∈ skewAdjoint (Operator D)) (hB : B ∈ skewAdjoint (Operator D))
    (gA aA gB aB : ℝ → ℕ → ℕ)
    (simA : HasCleanFlow A gA aA) (simB : HasCleanFlow B gB aB)
    (t : ℝ) (k : ℕ) (hk : 0 < k) :
    let r := sumRepetitions A B t k
    ∃ u : CleanWord D,
      u.Approximates (NormedSpace.exp (t • (A + B))) (1 / (k : ℝ)) ∧
      u.length ≤ r * (gA (t / r) (4 * r * k) + gB (t / r) (4 * r * k)) ∧
      Fintype.card u.Q ≤ 2 ^ (r * (aA (t / r) (4 * r * k) + aB (t / r) (4 * r * k))) := by
  exact exists_sum_word A B hA hB gA aA gB aB simA simB t k _ hk
    (repetitions_pos _ _) (le_repetitions_left _ _) (le_repetitions_right _ _)

/-- Four calls and their resource budgets, in explicit source order. -/
def fourBudget (f g : ℝ → ℕ → ℕ) (s : ℝ) (m : ℕ) : ℕ :=
  f s m + g s m + f (-s) m + g (-s) m

/-- No width-dependent error factor occurs in the signed bracket theorem. -/
theorem exists_bracket_word (A B : Operator D)
    (hA : A ∈ skewAdjoint (Operator D)) (hB : B ∈ skewAdjoint (Operator D))
    (gA aA gB aB : ℝ → ℕ → ℕ)
    (simA : HasCleanFlow A gA aA) (simB : HasCleanFlow B gB aB)
    (t : ℝ) (k r : ℕ) (hk : 0 < k) (hr : 0 < r)
    (hsmall : 4 * |t| * (‖A‖ + ‖B‖) ^ 2 ≤ (r : ℝ))
    (hlarge : (28 * (k : ℝ) * |t| * Real.sqrt |t| * (‖A‖ + ‖B‖) ^ 3) ^ 2 ≤ (r : ℝ)) :
    ∃ u : CleanWord D,
      u.Approximates (NormedSpace.exp (t • bracket A B)) (1 / (k : ℝ)) ∧
      u.length ≤ r * fourBudget gA gB (Real.sqrt (|t| / r)) (8 * r * k) ∧
      Fintype.card u.Q ≤ 2 ^ (r * fourBudget aA aB (Real.sqrt (|t| / r)) (8 * r * k)) := by
  let s := Real.sqrt (|t| / r)
  let m := 8 * r * k
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨u, hu, hlu, hau⟩ := simA s m hm
  obtain ⟨v, hv, hlv, hav⟩ := simB s m hm
  obtain ⟨um, hum, hlum, haum⟩ := simA (-s) m hm
  obtain ⟨vm, hvm, hlvm, havm⟩ := simB (-s) m hm
  refine ⟨signedBracketWord u v um vm t r, ?_, ?_, ?_⟩
  · have he := signedBracketWord_error A B hA hB t r hr hsmall u v um vm (1 / (m : ℝ)) hu hv hum hvm
    change (signedBracketWord u v um vm t r).Approximates _
      (4 * (r : ℝ) * (1 / (8 * r * k : ℕ)) + _) at he
    rw [bracket_implementation_budget r k hr hk] at he
    apply he.mono
    have ha := bracket_analytic_budget
      (14 * |t| * Real.sqrt |t| * (‖A‖ + ‖B‖) ^ 3) (by positivity) r k hr hk
      (by convert hlarge using 1; ring)
    linarith
  · rw [signedBracketWord_length]
    exact Nat.mul_le_mul_left r (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hlu hlv) hlum) hlvm)
  · have hb1 : Fintype.card (commutatorWord u v um vm).Q ≤ 2 ^ fourBudget aA aB s m := by
      rw [commutatorWord_card]
      calc
        _ ≤ (2 ^ aA s m * 2 ^ aB s m) * 2 ^ aA (-s) m * 2 ^ aB (-s) m :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hau hav) haum) havm
        _ = _ := by simp only [fourBudget, pow_add]
    have hb2 : Fintype.card (commutatorWord v u vm um).Q ≤ 2 ^ fourBudget aA aB s m := by
      rw [commutatorWord_card]
      calc
        _ ≤ (2 ^ aB s m * 2 ^ aA s m) * 2 ^ aB (-s) m * 2 ^ aA (-s) m :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hav hau) havm) haum
        _ = _ := by simp only [fourBudget, pow_add]; ring
    unfold signedBracketWord
    split
    · rw [CleanWord.repeat_card]
      exact (Nat.pow_le_pow_left hb1 r).trans_eq (by rw [← pow_mul]; congr 1; ring)
    · rw [CleanWord.repeat_card]
      exact (Nat.pow_le_pow_left hb2 r).trans_eq (by rw [← pow_mul]; congr 1; ring)

/-- Both signs of time with explicit rounded r and no rate premise. -/
theorem exists_bracket_word_scheduled (A B : Operator D)
    (hA : A ∈ skewAdjoint (Operator D)) (hB : B ∈ skewAdjoint (Operator D))
    (gA aA gB aB : ℝ → ℕ → ℕ)
    (simA : HasCleanFlow A gA aA) (simB : HasCleanFlow B gB aB)
    (t : ℝ) (k : ℕ) (hk : 0 < k) :
    let r := bracketRepetitions A B t k
    ∃ u : CleanWord D,
      u.Approximates (NormedSpace.exp (t • bracket A B)) (1 / (k : ℝ)) ∧
      u.length ≤ r * fourBudget gA gB (Real.sqrt (|t| / r)) (8 * r * k) ∧
      Fintype.card u.Q ≤ 2 ^ (r * fourBudget aA aB (Real.sqrt (|t| / r)) (8 * r * k)) := by
  exact exists_bracket_word A B hA hB gA aA gB aB simA simB t k _ hk
    (repetitions_pos _ _) (le_repetitions_left _ _) (le_repetitions_right _ _)

/-- With r = ck, each elementary call needs inverse accuracy 4ck².
This is an exact polynomial gate-count identity for fixed source degree d. -/
theorem sum_polynomial_word_budget (c C d k : ℕ) :
    (c * k) * (C * (4 * (c * k) * k) ^ d + C * (4 * (c * k) * k) ^ d) =
      (2 * c * C * (4 * c) ^ d) * k ^ (2 * d + 1) := by
  have hm : 4 * (c * k) * k = (4 * c) * k ^ 2 := by ring
  rw [hm, mul_pow, ← pow_mul, pow_add]
  ring

/-- For `r = ck²` repetitions, each of the four calls per repetition needs
inverse accuracy `8ck³`. The word length has exponent `3d + 2`, so any
fixed number of nested brackets preserves polynomial word length. -/
theorem bracket_polynomial_word_budget (c C d k : ℕ) :
    (c * k ^ 2) * (4 * (C * (8 * (c * k ^ 2) * k) ^ d)) =
      (4 * c * C * (8 * c) ^ d) * k ^ (3 * d + 2) := by
  have hm : 8 * (c * k ^ 2) * k = (8 * c) * k ^ 3 := by ring
  rw [hm, mul_pow, ← pow_mul, pow_add]
  ring

/-- One fixed coefficient works for every target time in [-T,T]. -/
def sumCoefficient (L T : ℝ) : ℕ := repetitions (T * L) (6 * T ^ 2 * L ^ 2)

/-- The bracket coefficient depends on the time bound and generator norms,
not on requested accuracy, input word width, or simulator auxiliary count. -/
def bracketCoefficient (L T : ℝ) : ℕ :=
  repetitions (4 * T * L ^ 2) ((28 * T * Real.sqrt T * L ^ 3) ^ 2)

/-- Uniform linear repetition schedule r=ck for all bounded target times. -/
theorem sum_schedule_conditions (L T t : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T) (ht : |t| ≤ T)
    (k : ℕ) (hk : 0 < k) :
    0 < sumCoefficient L T * k ∧
    |t| * L ≤ ((sumCoefficient L T * k : ℕ) : ℝ) ∧
    6 * (k : ℝ) * t ^ 2 * L ^ 2 ≤ ((sumCoefficient L T * k : ℕ) : ℝ) := by
  let c := sumCoefficient L T
  have hc : 0 < c := repetitions_pos _ _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have ht2 : t ^ 2 ≤ T ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  refine ⟨Nat.mul_pos hc hk, ?_, ?_⟩
  · calc
      |t| * L ≤ T * L := mul_le_mul_of_nonneg_right ht hL
      _ ≤ (c : ℝ) := le_repetitions_left _ _
      _ ≤ (c : ℝ) * k := by nlinarith
      _ = _ := by push_cast; rfl
  · have hb : 6 * T ^ 2 * L ^ 2 ≤ (c : ℝ) := le_repetitions_right _ _
    calc
      6 * (k : ℝ) * t ^ 2 * L ^ 2 ≤ 6 * (k : ℝ) * T ^ 2 * L ^ 2 := by gcongr
      _ = (6 * T ^ 2 * L ^ 2) * (k : ℝ) := by ring
      _ ≤ (c : ℝ) * k := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg k)
      _ = _ := by push_cast; rfl

/-- Uniform quadratic repetition schedule r=ck² for both signs of time. -/
theorem bracket_schedule_conditions (L T t : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T) (ht : |t| ≤ T)
    (k : ℕ) (hk : 0 < k) :
    0 < bracketCoefficient L T * k ^ 2 ∧
    4 * |t| * L ^ 2 ≤ ((bracketCoefficient L T * k ^ 2 : ℕ) : ℝ) ∧
    (28 * (k : ℝ) * |t| * Real.sqrt |t| * L ^ 3) ^ 2 ≤
      ((bracketCoefficient L T * k ^ 2 : ℕ) : ℝ) := by
  let c := bracketCoefficient L T
  have hc : 0 < c := repetitions_pos _ _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  refine ⟨Nat.mul_pos hc (pow_pos hk _), ?_, ?_⟩
  · calc
      4 * |t| * L ^ 2 ≤ 4 * T * L ^ 2 := by gcongr
      _ ≤ (c : ℝ) := le_repetitions_left _ _
      _ ≤ (c : ℝ) * (k : ℝ) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
      _ = _ := by push_cast; rfl
  · have hb : (28 * T * Real.sqrt T * L ^ 3) ^ 2 ≤ (c : ℝ) := le_repetitions_right _ _
    have hbase : 28 * |t| * Real.sqrt |t| * L ^ 3 ≤ 28 * T * Real.sqrt T * L ^ 3 := by
      gcongr
    have hsq : (28 * |t| * Real.sqrt |t| * L ^ 3) ^ 2 ≤ (c : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hbase 2).trans hb
    calc
      (28 * (k : ℝ) * |t| * Real.sqrt |t| * L ^ 3) ^ 2 =
          (28 * |t| * Real.sqrt |t| * L ^ 3) ^ 2 * (k : ℝ) ^ 2 := by ring
      _ ≤ (c : ℝ) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = _ := by push_cast; rfl

/-- Source times in the sum formula stay in the original bounded interval. -/
theorem divided_time_bound (T t : ℝ) (hT : 0 ≤ T) (ht : |t| ≤ T) (r : ℕ) (hr : 0 < r) :
    |t / (r : ℝ)| ≤ max T 1 := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [abs_div, abs_of_pos hr']
  apply le_trans _ (le_max_left T 1)
  exact (div_le_iff₀ hr').2 (by nlinarith)

/-- Both signed source times in a bracket lie in [-max(T,1),max(T,1)]. -/
theorem sqrt_time_bound (T t : ℝ) (hT : 0 ≤ T) (ht : |t| ≤ T) (r : ℕ) (hr : 0 < r) :
    |Real.sqrt (|t| / (r : ℝ))| ≤ max T 1 := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_iff.2
  have hM1 : 1 ≤ max T 1 := le_max_right _ _
  have hTM : T ≤ max T 1 := le_max_left _ _
  refine ⟨by positivity, ?_⟩
  calc
    |t| / (r : ℝ) ≤ T := (div_le_iff₀ hr').2 (by nlinarith)
    _ ≤ (max T 1) ^ 2 := by nlinarith

end
end AdditiveDichotomyRebuild.AdmissibleLieClosureBudgets
