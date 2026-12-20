import AdditiveDichotomyRebuild.PolynomialExcitationRecurrence

/-!
# A uniform contracting excitation coefficient budget

This module derives the row budget in `normalForm_stepBound`. The fixed
coefficient family, word degree and vacuum are independent of the input width.
-/
namespace AdditiveDichotomyRebuild.PolynomialExcitationBudget
open CoherentExcitationDecay PolynomialExcitationRecurrence
open scoped BigOperators
noncomputable section
variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]

/-- Every falling-factorial factor is at least the smallest one. -/
theorem descFactorial_lower (a r : ℕ) (t : ℝ) (ht : 0 ≤ t) (hta : t ≤ a + 1) :
    t ^ r ≤ ((a + r).descFactorial r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ, show a + (r + 1) = (a + r) + 1 by omega,
        Nat.succ_descFactorial_succ, Nat.cast_mul]
      have hr : t ≤ ((a + r + 1 : ℕ) : ℝ) := by push_cast; linarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r]
      calc
        _ ≤ ((a + r).descFactorial r : ℝ) * ((a + r + 1 : ℕ) : ℝ) :=
          mul_le_mul ih hr ht (Nat.cast_nonneg _)
        _ = _ := mul_comm _ _

/-- A simple width-independent constant; no optimization is needed. -/
def degreeConstant (r : ℕ) : ℝ := (2 : ℝ) ^ r * (r + 1 : ℝ) ^ (r + 1)

theorem degreeConstant_pos (r : ℕ) : 0 < degreeConstant r := by unfold degreeConstant; positivity

/-- A small population raised to s≥2 gains one factor δ uniformly in s. -/
theorem small_power_bound (N L s : ℕ) (δ : ℝ) (hs : 2 ≤ s)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hLN : (L : ℝ) ≤ δ * N) :
    (L : ℝ) ^ s ≤ δ * (N : ℝ) ^ (s - 1) * L := by
  have hL : (L : ℝ) ≤ N := hLN.trans (by nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
  have he : s = (s - 2) + 1 + 1 := by omega
  calc
    _ = (L : ℝ) ^ (s - 2) * L * L := by conv_lhs => rw [he, pow_succ, pow_succ]
    _ ≤ (N : ℝ) ^ (s - 2) * (δ * N) * L := by
      gcongr
    _ = δ * (N : ℝ) ^ (s - 1) * L := by
      rw [show s - 1 = (s - 2) + 1 by omega, pow_succ]
      ring

/-- Quantitative word-to-leading-factor comparison at low excitation. -/
theorem wordWeight_le_leadingFactor (n r m : ℕ) (a₀ : α) (v : Fin (r + 1) → α)
    (hs : 2 ≤ excitationNumber a₀ v) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hwidth : 4 * (r + 1) ≤ n + r + 1)
    (hcap : (m + 1 : ℝ) ≤ δ * (n + r + 1 : ℕ)) :
    wordWeight (n + r + 1) (r + 1) m a₀ v ≤
      Real.sqrt (degreeConstant r * δ) * leadingFactor n r m := by
  let N := n + r + 1
  let s := excitationNumber a₀ v
  have hsR : s ≤ r + 1 := excitationNumber_le _ _ _
  have hNr : (0 : ℝ) < N := by dsimp [N]; positivity
  have hMr : (m + 1 : ℝ) ≤ (N : ℝ) / 4 := by
    dsimp [N]
    nlinarith [show (0 : ℝ) ≤ (n + r + 1 : ℕ) from Nat.cast_nonneg _]
  have hRr : (r + 1 : ℝ) ≤ (N : ℝ) / 4 := by
    have hh : (4 : ℝ) * (r + 1) ≤ N := by exact_mod_cast hwidth
    linarith
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := by dsimp [N] at hMr hRr; push_cast at hMr hRr; linarith
    exact_mod_cast this
  have hmin : (N : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hmn]
    dsimp [N] at hMr hRr ⊢
    push_cast at hMr hRr ⊢
    linarith
  have hfall := descFactorial_lower (n - m) r ((N : ℝ) / 2) (by positivity) hmin
  rw [show n - m + r = n + r - m by omega] at hfall
  have hden : (N : ℝ) ^ r ≤ (2 : ℝ) ^ r * ((n + r - m).descFactorial r : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hfall (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r)
    rw [div_pow] at hh
    have hnz : (2 : ℝ) ^ r ≠ 0 := by positivity
    field_simp at hh
    nlinarith
  have hms : ((m + s : ℕ) : ℝ) ≤ (r + 1 : ℝ) * (m + 1 : ℝ) := by
    have hsRr : (s : ℝ) ≤ r + 1 := by exact_mod_cast hsR
    push_cast
    nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m, show (0 : ℝ) ≤ r from Nat.cast_nonneg r]
  have hsmall := small_power_bound N (m + 1) s δ hs hδ (by linarith) (by simpa [N] using hcap)
  push_cast at hsmall
  have hRone : (1 : ℝ) ≤ r + 1 := by linarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r]
  have hRpow : (r + 1 : ℝ) ^ s ≤ (r + 1 : ℝ) ^ (r + 1) :=
    pow_le_pow_right₀ hRone hsR
  have hnum : (N : ℝ) ^ (r + 1 - s) * ((m + s : ℕ) : ℝ) ^ s ≤
      degreeConstant r * δ * (((n + r - m).descFactorial r : ℝ) * (m + 1 : ℝ)) := by
    calc
      _ ≤ (N : ℝ) ^ (r + 1 - s) * ((r + 1 : ℝ) * (m + 1 : ℝ)) ^ s := by gcongr
      _ = (r + 1 : ℝ) ^ s * ((N : ℝ) ^ (r + 1 - s) * (m + 1 : ℝ) ^ s) := by rw [mul_pow]; ring
      _ ≤ (r + 1 : ℝ) ^ (r + 1) *
          ((N : ℝ) ^ (r + 1 - s) * (δ * (N : ℝ) ^ (s - 1) * (m + 1 : ℝ))) := by
        gcongr
      _ = (r + 1 : ℝ) ^ (r + 1) * δ * (N : ℝ) ^ r * (m + 1 : ℝ) := by
        have he : r + 1 - s + (s - 1) = r := by omega
        rw [show (N : ℝ) ^ r = N ^ (r + 1 - s) * N ^ (s - 1) by rw [← pow_add, he]]
        ring
      _ ≤ (r + 1 : ℝ) ^ (r + 1) * δ *
          ((2 : ℝ) ^ r * ((n + r - m).descFactorial r : ℝ)) * (m + 1 : ℝ) := by gcongr
      _ = _ := by unfold degreeConstant; ring
  have h1 : wordWeight N (r + 1) m a₀ v ^ 2 =
      (N : ℝ) ^ (r + 1 - s) * ((m + s : ℕ) : ℝ) ^ s := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (degreeConstant r * δ) ^ 2 = degreeConstant r * δ :=
    Real.sq_sqrt (mul_nonneg (degreeConstant_pos r).le hδ)
  have h3 : leadingFactor n r m ^ 2 =
      ((n + r - m).descFactorial r : ℝ) * (m + 1 : ℝ) := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ Real.sqrt (degreeConstant r * δ) * leadingFactor n r m := by
    unfold leadingFactor; positivity
  have hw : 0 ≤ wordWeight N (r + 1) m a₀ v := Real.sqrt_nonneg _
  have hprod : (Real.sqrt (degreeConstant r * δ) * leadingFactor n r m) ^ 2 =
      degreeConstant r * δ * (((n + r - m).descFactorial r : ℝ) * (m + 1 : ℝ)) := by
    rw [mul_pow, h2, h3]
  change wordWeight N (r + 1) m a₀ v ≤ _
  nlinarith

/-- Fixed total coefficient mass, independent of tensor width. -/
def coefficientTotal (a₀ : α) (c : α → κ → ℂ) : ℝ :=
  ∑ j ∈ Finset.univ.erase a₀, ∑ k, ‖c j k‖

theorem coefficientTotal_nonneg (a₀ : α) (c : α → κ → ℂ) : 0 ≤ coefficientTotal a₀ c := by
  unfold coefficientTotal
  positivity

/-- One fixed cutoff fraction determined only by the defining coefficients. -/
def cutoffFraction (r : ℕ) (a₀ : α) (c : α → κ → ℂ) : ℝ :=
  min (1 / 4) (1 / (4 * degreeConstant r * (coefficientTotal a₀ c + 1) ^ 2))

theorem cutoffFraction_pos (r : ℕ) (a₀ : α) (c : α → κ → ℂ) :
    0 < cutoffFraction r a₀ c := by
  unfold cutoffFraction
  have hK := degreeConstant_pos r
  have hC := coefficientTotal_nonneg a₀ c
  positivity

theorem cutoffFraction_le_quarter (r : ℕ) (a₀ : α) (c : α → κ → ℂ) :
    cutoffFraction r a₀ c ≤ 1 / 4 := min_le_left _ _

theorem cutoffFraction_sqrt_budget (r : ℕ) (a₀ : α) (c : α → κ → ℂ) :
    Real.sqrt (degreeConstant r * cutoffFraction r a₀ c) * coefficientTotal a₀ c ≤ 1 / 2 := by
  have hK := degreeConstant_pos r
  have hC := coefficientTotal_nonneg a₀ c
  have hδ := cutoffFraction_pos r a₀ c
  have he : cutoffFraction r a₀ c ≤
      1 / (4 * degreeConstant r * (coefficientTotal a₀ c + 1) ^ 2) := min_le_right _ _
  have hden : 0 < 4 * degreeConstant r * (coefficientTotal a₀ c + 1) ^ 2 := by positivity
  have hb := (le_div_iff₀ hden).mp he
  have hsmall : degreeConstant r * cutoffFraction r a₀ c *
      (coefficientTotal a₀ c + 1) ^ 2 ≤ 1 / 4 := by nlinarith
  have hsq := Real.sq_sqrt (mul_nonneg hK.le hδ.le)
  have hp : 0 ≤ Real.sqrt (degreeConstant r * cutoffFraction r a₀ c) * coefficientTotal a₀ c := by positivity
  have hprod : (Real.sqrt (degreeConstant r * cutoffFraction r a₀ c) * coefficientTotal a₀ c) ^ 2 ≤ 1 / 4 := by
    rw [mul_pow, hsq]
    calc
      _ ≤ degreeConstant r * cutoffFraction r a₀ c * (coefficientTotal a₀ c + 1) ^ 2 := by gcongr; linarith
      _ ≤ _ := hsmall
  nlinarith

/-- The row sum is uniformly at most 1/2 at every sufficiently wide low
excitation sector. Neither δ nor the coefficients depend on n. -/
theorem uniform_half_row_budget (n r m : ℕ) (a₀ : α)
    (c : α → κ → ℂ) (v : α → κ → Fin (r + 1) → α)
    (hforward : ∀ j, j ≠ a₀ → ∀ k, 2 ≤ excitationNumber a₀ (v j k))
    (hwidth : 4 * (r + 1) ≤ n + r + 1)
    (hcap : (m + 1 : ℝ) ≤ cutoffFraction r a₀ c * (n + r + 1 : ℕ)) :
    (∑ j ∈ Finset.univ.erase a₀, ∑ k,
      ‖c j k‖ * wordWeight (n + r + 1) (r + 1) m a₀ (v j k) / leadingFactor n r m) ≤ 1 / 2 := by
  have hδ := cutoffFraction_pos r a₀ c
  have hδ4 := cutoffFraction_le_quarter r a₀ c
  have hmn : m ≤ n := by
    have hN : (0 : ℝ) ≤ (n + r + 1 : ℕ) := Nat.cast_nonneg _
    have hW : (4 : ℝ) * (r + 1) ≤ n + r + 1 := by exact_mod_cast hwidth
    have hc : (m + 1 : ℝ) ≤ (n + r + 1 : ℝ) / 4 := by
      push_cast at hcap hN
      nlinarith
    have hmnR : (m : ℝ) ≤ n := by linarith
    exact_mod_cast hmnR
  have hf := leadingFactor_pos n r m hmn
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase a₀, ∑ k,
        ‖c j k‖ * Real.sqrt (degreeConstant r * cutoffFraction r a₀ c) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      have hw := wordWeight_le_leadingFactor n r m a₀ (v j k)
        (hforward j (Finset.ne_of_mem_erase hj) k) (cutoffFraction r a₀ c) hδ.le hδ4 hwidth hcap
      apply (div_le_iff₀ hf).mpr
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hw (norm_nonneg (c j k))
    _ = Real.sqrt (degreeConstant r * cutoffFraction r a₀ c) * coefficientTotal a₀ c := by
      unfold coefficientTotal
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ _ := cutoffFraction_sqrt_budget r a₀ c

/-- The coefficient bound yields a contracting recurrence with fixed
δ and contraction factor q = 1/2. -/
theorem uniform_half_stepBound (n r : ℕ) (a₀ : α)
    (c : α → κ → ℂ) (v : α → κ → Fin (r + 1) → α)
    (hforward : ∀ j, j ≠ a₀ → ∀ k, 2 ≤ excitationNumber a₀ (v j k))
    (hwidth : 4 * (r + 1) ≤ n + r + 1)
    (x : TensorHilbert (n + r + 1) α) (hs : IsSymmetric x)
    (hkernel : ∀ j, j ≠ a₀ → normalFormOperator n r a₀ j (c j) (v j) x = 0) :
    StepBound (sectorAmplitude (excitationNumber a₀) x)
      ⌊cutoffFraction r a₀ c * (n + r + 1 : ℕ)⌋₊ r (1 / 2) := by
  have hδ := cutoffFraction_pos r a₀ c
  have hδ4 := cutoffFraction_le_quarter r a₀ c
  have hfloor : (⌊cutoffFraction r a₀ c * (n + r + 1 : ℕ)⌋₊ : ℝ) ≤
      cutoffFraction r a₀ c * (n + r + 1 : ℕ) := Nat.floor_le (by positivity)
  refine normalForm_stepBound n r _ a₀ c v x hs ?_ hkernel hforward (1 / 2) ?_
  · have hW : (4 : ℝ) * (r + 1) ≤ n + r + 1 := by exact_mod_cast hwidth
    have hN : (0 : ℝ) ≤ (n + r + 1 : ℕ) := Nat.cast_nonneg _
    have htarget : (⌊cutoffFraction r a₀ c * (n + r + 1 : ℕ)⌋₊ : ℝ) ≤ (n + 1 : ℕ) := by
      push_cast at hN hfloor ⊢
      nlinarith
    exact_mod_cast htarget
  · intro m hm
    apply uniform_half_row_budget n r m a₀ c v hforward hwidth
    have hmr : (m + 1 : ℝ) ≤ ⌊cutoffFraction r a₀ c * (n + r + 1 : ℕ)⌋₊ := by exact_mod_cast hm
    exact hmr.trans hfloor

end
end AdditiveDichotomyRebuild.PolynomialExcitationBudget
