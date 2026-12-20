import AdditiveDichotomyRebuild.LieProductFormulaBounds

/-!
# Quantitative group-commutator formula

The local error is derived from the actual Banach exponential series, and
powers are controlled in the genuine Hilbert operator norm. Mathematical
unitary flows here are not a verified native or polynomial-time simulator.
-/
namespace AdditiveDichotomyRebuild.GroupCommutatorBounds

open WeakCompressionBounds LieProductFormulaBounds
noncomputable section

section Banach
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The algebra commutator, with its order fixed explicitly. -/
def bracket (X Y : R) : R := X * Y - Y * X

theorem norm_bracket_le (X Y : R) : ‖bracket X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  calc
    _ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

/-- Quadratic exponential remainders suffice: scalar and linear terms
cancel identically from the algebra commutator. -/
theorem exp_bracket_error (X Y : R) (hsmall : ‖X‖ + ‖Y‖ ≤ 1) :
    ‖bracket (NormedSpace.exp X) (NormedSpace.exp Y) - bracket X Y‖ ≤
      6 * (‖X‖ + ‖Y‖) ^ 3 := by
  let RX := NormedSpace.exp X - 1 - X
  let RY := NormedSpace.exp Y - 1 - Y
  let d := ‖X‖ + ‖Y‖
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hx : ‖X‖ ≤ d := by dsimp [d]; linarith [norm_nonneg Y]
  have hy : ‖Y‖ ≤ d := by dsimp [d]; linarith [norm_nonneg X]
  have hd1 : d ≤ 1 := hsmall
  have hrx : ‖RX‖ ≤ d ^ 2 :=
    (norm_exp_sub_one_sub_le_sq X (hx.trans hd1)).trans (by gcongr)
  have hry : ‖RY‖ ≤ d ^ 2 :=
    (norm_exp_sub_one_sub_le_sq Y (hy.trans hd1)).trans (by gcongr)
  have hid : bracket (NormedSpace.exp X) (NormedSpace.exp Y) - bracket X Y =
      bracket X RY + bracket RX Y + bracket RX RY := by
    dsimp [bracket, RX, RY]
    noncomm_ring
  rw [hid]
  calc
    _ ≤ (‖bracket X RY‖ + ‖bracket RX Y‖) + ‖bracket RX RY‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2 * d * d ^ 2 + 2 * d ^ 2 * d) + 2 * d ^ 2 * d ^ 2 := by
      apply add_le_add
      · apply add_le_add
        · exact (norm_bracket_le _ _).trans (by gcongr)
        · exact (norm_bracket_le _ _).trans (by gcongr)
      · exact (norm_bracket_le _ _).trans (by gcongr)
    _ ≤ 6 * d ^ 3 := by
      have hpow : d ^ 4 ≤ d ^ 3 := by
        calc
          d ^ 4 = d ^ 3 * d := by ring
          _ ≤ d ^ 3 * 1 := mul_le_mul_of_nonneg_left hd1 (by positivity)
          _ = d ^ 3 := mul_one _
      nlinarith

end Banach

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def groupCommutator (X Y : E →L[ℂ] E) : E →L[ℂ] E :=
  NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) * NormedSpace.exp (-Y)

/-- The algebra bracket of skew-adjoint operators is skew-adjoint. -/
theorem bracket_skewAdjoint (X Y : E →L[ℂ] E)
    (hX : X ∈ skewAdjoint (E →L[ℂ] E)) (hY : Y ∈ skewAdjoint (E →L[ℂ] E)) :
    bracket X Y ∈ skewAdjoint (E →L[ℂ] E) := by
  rw [skewAdjoint.mem_iff] at hX hY ⊢
  simp only [bracket, star_sub, star_mul, hX, hY, neg_mul_neg]
  abel

theorem groupCommutator_norm_le_one (X Y : E →L[ℂ] E)
    (hX : X ∈ skewAdjoint (E →L[ℂ] E)) (hY : Y ∈ skewAdjoint (E →L[ℂ] E)) :
    ‖groupCommutator X Y‖ ≤ 1 := by
  apply contraction_mul_norm
  · apply contraction_mul_norm
    · exact contraction_mul_norm _ _ (skew_exp_norm_le_one X hX) (skew_exp_norm_le_one Y hY)
    · exact skew_exp_norm_le_one _ ((skewAdjoint _).neg_mem hX)
  · exact skew_exp_norm_le_one _ ((skewAdjoint _).neg_mem hY)

/-- All four elementary factors are genuine unitaries, so is their product. -/
theorem groupCommutator_mem_unitary (X Y : E →L[ℂ] E)
    (hX : X ∈ skewAdjoint (E →L[ℂ] E)) (hY : Y ∈ skewAdjoint (E →L[ℂ] E)) :
    groupCommutator X Y ∈ unitary (E →L[ℂ] E) := by
  letI : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  exact (unitary _).mul_mem ((unitary _).mul_mem ((unitary _).mul_mem
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hX)
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hY))
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ((skewAdjoint _).neg_mem hX)))
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ((skewAdjoint _).neg_mem hY))

/-- Genuine cubic local group-commutator error. The constant is deliberately
non-sharp, and no Taylor or product-formula estimate is assumed. -/
theorem groupCommutator_error (X Y : E →L[ℂ] E)
    (hX : X ∈ skewAdjoint (E →L[ℂ] E)) (hY : Y ∈ skewAdjoint (E →L[ℂ] E))
    (hsmall : ‖X‖ + ‖Y‖ ≤ 1 / 2) :
    ‖groupCommutator X Y - NormedSpace.exp (bracket X Y)‖ ≤
      14 * (‖X‖ + ‖Y‖) ^ 3 := by
  letI : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let d := ‖X‖ + ‖Y‖
  let D := bracket X Y
  let V := NormedSpace.exp (-X) * NormedSpace.exp (-Y)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by dsimp [d]; linarith
  have hx : ‖X‖ ≤ 1 := by linarith [norm_nonneg Y]
  have hy : ‖Y‖ ≤ 1 := by linarith [norm_nonneg X]
  have hnx := skew_exp_norm_le_one _ ((skewAdjoint _).neg_mem hX)
  have hny := skew_exp_norm_le_one _ ((skewAdjoint _).neg_mem hY)
  have hv : ‖V‖ ≤ 1 := contraction_mul_norm _ _ hnx hny
  have hdD : ‖D‖ ≤ 2 * d ^ 2 := (norm_bracket_le X Y).trans (by
    have ha : ‖X‖ ≤ d := by dsimp [d]; linarith [norm_nonneg Y]
    have hb : ‖Y‖ ≤ d := by dsimp [d]; linarith [norm_nonneg X]
    calc
      2 * ‖X‖ * ‖Y‖ ≤ 2 * d * d := by gcongr
      _ = 2 * d ^ 2 := by ring)
  have hdD1 : ‖D‖ ≤ 1 := by
    have hh : d ≤ 1 / 2 := hsmall
    nlinarith
  have hv1 : ‖V - 1‖ ≤ 2 * d := by
    have hid : V - 1 = NormedSpace.exp (-X) * (NormedSpace.exp (-Y) - 1) +
        (NormedSpace.exp (-X) - 1) := by dsimp [V]; noncomm_ring
    rw [hid]
    calc
      _ ≤ ‖NormedSpace.exp (-X) * (NormedSpace.exp (-Y) - 1)‖ +
          ‖NormedSpace.exp (-X) - 1‖ := norm_add_le _ _
      _ ≤ 1 * (2 * ‖Y‖) + 2 * ‖X‖ := add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul hnx
          (by simpa using norm_exp_sub_one_le (-Y) (by simpa using hy)) (norm_nonneg _)
          zero_le_one))
        (by simpa using norm_exp_sub_one_le (-X) (by simpa using hx))
      _ = 2 * d := by dsimp [d]; ring
  have hXX : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hYY : NormedSpace.exp Y * NormedSpace.exp (-Y) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl Y).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hcancel : (NormedSpace.exp Y * NormedSpace.exp X) * V = 1 := by
    dsimp [V]
    calc
      _ = NormedSpace.exp Y * (NormedSpace.exp X * NormedSpace.exp (-X)) *
          NormedSpace.exp (-Y) := by noncomm_ring
      _ = 1 := by rw [hXX, mul_one, hYY]
  have hid : groupCommutator X Y - NormedSpace.exp D =
      (bracket (NormedSpace.exp X) (NormedSpace.exp Y) - D) * V +
      D * (V - 1) - (NormedSpace.exp D - 1 - D) := by
    have hword : groupCommutator X Y =
        (NormedSpace.exp X * NormedSpace.exp Y) * V := by dsimp [groupCommutator, V]; noncomm_ring
    rw [hword]
    dsimp only [bracket]
    have halg : (NormedSpace.exp X * NormedSpace.exp Y) * V - NormedSpace.exp D -
        ((NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp Y * NormedSpace.exp X - D) * V +
          D * (V - 1) - (NormedSpace.exp D - 1 - D)) =
        (NormedSpace.exp Y * NormedSpace.exp X) * V - 1 := by noncomm_ring
    rw [hcancel, sub_self] at halg
    exact sub_eq_zero.mp halg
  rw [hid]
  calc
    _ ≤ (‖(bracket (NormedSpace.exp X) (NormedSpace.exp Y) - D) * V‖ +
        ‖D * (V - 1)‖) + ‖NormedSpace.exp D - 1 - D‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (6 * d ^ 3 * 1 + (2 * d ^ 2) * (2 * d)) + (2 * d ^ 2) ^ 2 := by
      apply add_le_add
      · apply add_le_add
        · exact (norm_mul_le _ _).trans (mul_le_mul (exp_bracket_error X Y hd1) hv
            (norm_nonneg _) (by positivity))
        · exact (norm_mul_le _ _).trans (mul_le_mul hdD hv1 (norm_nonneg _) (by positivity))
      · exact (norm_exp_sub_one_sub_le_sq D hdD1).trans (by gcongr)
    _ ≤ 14 * d ^ 3 := by
      have hp : d ^ 4 ≤ d ^ 3 := by
        calc
          d ^ 4 = d ^ 3 * d := by ring
          _ ≤ d ^ 3 * 1 := mul_le_mul_of_nonneg_left hd1 (by positivity)
          _ = d ^ 3 := mul_one _
      nlinarith

@[simp] theorem bracket_smul (A B : E →L[ℂ] E) (s : ℝ) :
    bracket (s • A) (s • B) = (s ^ 2) • bracket A B := by
  simp only [bracket, smul_mul_smul_comm, ← smul_sub, pow_two]

@[simp] theorem bracket_swap (A B : E →L[ℂ] E) : bracket B A = -bracket A B := by
  dsimp [bracket]
  abel

/-- The actual four-flow word at a real step size. -/
def commutatorStep (A B : E →L[ℂ] E) (s : ℝ) : E →L[ℂ] E :=
  groupCommutator (s • A) (s • B)

theorem commutatorStep_error (A B : E →L[ℂ] E)
    (hA : A ∈ skewAdjoint (E →L[ℂ] E)) (hB : B ∈ skewAdjoint (E →L[ℂ] E))
    (s : ℝ) (hsmall : |s| * (‖A‖ + ‖B‖) ≤ 1 / 2) :
    ‖commutatorStep A B s - NormedSpace.exp ((s ^ 2) • bracket A B)‖ ≤
      14 * |s| ^ 3 * (‖A‖ + ‖B‖) ^ 3 := by
  have hn : ‖s • A‖ + ‖s • B‖ = |s| * (‖A‖ + ‖B‖) := by
    simp only [norm_smul, Real.norm_eq_abs]; ring
  have h := groupCommutator_error (s • A) (s • B)
    (real_smul_skewAdjoint A hA s) (real_smul_skewAdjoint B hB s) (by rw [hn]; exact hsmall)
  simpa only [bracket_smul, hn, mul_pow, mul_assoc, commutatorStep] using h

/-- Repetition accumulates only linearly because both the actual word and
ideal bracket flow are derived contractions. -/
theorem repeated_commutatorStep_error (A B : E →L[ℂ] E)
    (hA : A ∈ skewAdjoint (E →L[ℂ] E)) (hB : B ∈ skewAdjoint (E →L[ℂ] E))
    (s : ℝ) (r : ℕ) (hsmall : |s| * (‖A‖ + ‖B‖) ≤ 1 / 2) :
    ‖commutatorStep A B s ^ r - NormedSpace.exp (((r : ℝ) * s ^ 2) • bracket A B)‖ ≤
      14 * (r : ℝ) * |s| ^ 3 * (‖A‖ + ‖B‖) ^ 3 := by
  letI : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hp := contraction_pow_error (commutatorStep A B s)
    (NormedSpace.exp ((s ^ 2) • bracket A B))
    (groupCommutator_norm_le_one _ _ (real_smul_skewAdjoint A hA s)
      (real_smul_skewAdjoint B hB s))
    (skew_exp_norm_le_one _ (real_smul_skewAdjoint _ (bracket_skewAdjoint A B hA hB) _)) r
  rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hp
  exact hp.trans ((mul_le_mul_of_nonneg_left (commutatorStep_error A B hA hB s hsmall)
    (Nat.cast_nonneg r)).trans_eq (by ring))

/-- Explicit inverse-square-root repetition rate at a nonnegative time. -/
theorem positive_time_commutator_error (A B : E →L[ℂ] E)
    (hA : A ∈ skewAdjoint (E →L[ℂ] E)) (hB : B ∈ skewAdjoint (E →L[ℂ] E))
    (t : ℝ) (ht : 0 ≤ t) (r : ℕ) (hr : 0 < r)
    (hsmall : Real.sqrt (t / r) * (‖A‖ + ‖B‖) ≤ 1 / 2) :
    ‖commutatorStep A B (Real.sqrt (t / r)) ^ r - NormedSpace.exp (t • bracket A B)‖ ≤
      14 * t * Real.sqrt t * (‖A‖ + ‖B‖) ^ 3 / Real.sqrt r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs : 0 ≤ Real.sqrt (t / r) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (t / r) ^ 2 = t / r := Real.sq_sqrt (by positivity)
  have htime : (r : ℝ) * Real.sqrt (t / r) ^ 2 = t := by rw [hs2]; field_simp
  have he := repeated_commutatorStep_error A B hA hB (Real.sqrt (t / r)) r
    (by rw [abs_of_nonneg hs]; exact hsmall)
  rw [htime, abs_of_nonneg hs] at he
  refine he.trans_eq ?_
  calc
    14 * (r : ℝ) * Real.sqrt (t / r) ^ 3 * (‖A‖ + ‖B‖) ^ 3 =
        14 * t * Real.sqrt (t / r) * (‖A‖ + ‖B‖) ^ 3 := by
      calc
        _ = 14 * ((r : ℝ) * Real.sqrt (t / r) ^ 2) * Real.sqrt (t / r) *
            (‖A‖ + ‖B‖) ^ 3 := by ring
        _ = _ := by rw [htime]
    _ = _ := by rw [Real.sqrt_div ht]; ring

/-- Positive times use the displayed order; negative times reverse A and B. -/
def signedCommutatorStep (A B : E →L[ℂ] E) (t : ℝ) (r : ℕ) : E →L[ℂ] E :=
  if 0 ≤ t then commutatorStep A B (Real.sqrt (|t| / r))
  else commutatorStep B A (Real.sqrt (|t| / r))

/-- Both signs of time, with the source's explicit square-root step choice
and reversed order for negative time. The bound is O(r^(-1/2)). -/
theorem signed_time_commutator_error (A B : E →L[ℂ] E)
    (hA : A ∈ skewAdjoint (E →L[ℂ] E)) (hB : B ∈ skewAdjoint (E →L[ℂ] E))
    (t : ℝ) (r : ℕ) (hr : 0 < r)
    (hsmall : Real.sqrt (|t| / r) * (‖A‖ + ‖B‖) ≤ 1 / 2) :
    ‖signedCommutatorStep A B t r ^ r - NormedSpace.exp (t • bracket A B)‖ ≤
      14 * |t| * Real.sqrt |t| * (‖A‖ + ‖B‖) ^ 3 / Real.sqrt r := by
  by_cases ht : 0 ≤ t
  · simp only [signedCommutatorStep, if_pos ht, abs_of_nonneg ht] at hsmall ⊢
    exact positive_time_commutator_error A B hA hB t ht r hr hsmall
  · have htn : t ≤ 0 := le_of_lt (lt_of_not_ge ht)
    have he := positive_time_commutator_error B A hB hA |t| (abs_nonneg _) r hr
      (by simpa only [add_comm] using hsmall)
    have htime : |t| • bracket B A = t • bracket A B := by
      rw [bracket_swap, abs_of_nonpos htn, neg_smul_neg]
    simpa only [signedCommutatorStep, if_neg ht, htime, add_comm] using he

/-- A sufficient explicit lower bound on the number of repetitions. -/
theorem sqrt_step_small (L t : ℝ) (hL : 0 ≤ L) (r : ℕ) (hr : 0 < r)
    (hlarge : 4 * |t| * L ^ 2 ≤ (r : ℝ)) :
    Real.sqrt (|t| / r) * L ≤ 1 / 2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs := Real.sq_sqrt (show 0 ≤ |t| / (r : ℝ) by positivity)
  have hdiv : 4 * (|t| / (r : ℝ)) * L ^ 2 ≤ 1 := by
    convert (div_le_one hr').2 hlarge using 1 <;> ring
  have hnonneg : 0 ≤ Real.sqrt (|t| / r) * L := mul_nonneg (Real.sqrt_nonneg _) hL
  have hsL := congrArg (fun x : ℝ => x * L ^ 2) hs
  nlinarith [sq_nonneg (Real.sqrt (|t| / r) * L - 1 / 2)]

/-- The fully numeric fixed-time bracket formula with a simple r threshold. -/
theorem repeated_bracket_flow_error (A B : E →L[ℂ] E)
    (hA : A ∈ skewAdjoint (E →L[ℂ] E)) (hB : B ∈ skewAdjoint (E →L[ℂ] E))
    (t : ℝ) (r : ℕ) (hr : 0 < r)
    (hlarge : 4 * |t| * (‖A‖ + ‖B‖) ^ 2 ≤ (r : ℝ)) :
    ‖signedCommutatorStep A B t r ^ r - NormedSpace.exp (t • bracket A B)‖ ≤
      14 * |t| * Real.sqrt |t| * (‖A‖ + ‖B‖) ^ 3 / Real.sqrt r :=
  signed_time_commutator_error A B hA hB t r hr
    (sqrt_step_small _ t (by positivity) r hr hlarge)

end Hilbert
end
end AdditiveDichotomyRebuild.GroupCommutatorBounds
