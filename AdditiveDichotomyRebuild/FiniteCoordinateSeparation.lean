import AdditiveDichotomyRebuild.PauliSamplingCoordinates

/-!
# Coordinate separation and stability of mixture ratios

The finite coordinate table of a fixed unary frame gives one constant
c > 0 for both state and Hermitian Pauli coordinates. At width n every
nonzero endpoint coordinate has modulus at least cⁿ. This lower bound
controls the error in the mixture ratio on its support. The estimates
are independent of any implementation of algebraic arithmetic.
-/

namespace AdditiveDichotomyRebuild.FiniteCoordinateSeparation

open GateSemantics MonomialCircuitEstimator MixtureEstimator
open scoped BigOperators

noncomputable section

/-- A uniform positive lower bound on the nonzero members of an ACTUAL
finite complex table. The empty table is included. -/
theorem exists_table_separation {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ i, f i ≠ 0 → c ≤ ‖f i‖ := by
  classical
  have h (s : Finset ι) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ i ∈ s, f i ≠ 0 → c ≤ ‖f i‖ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1 / 2, by norm_num, le_rfl, by simp⟩
    | @insert a s ha ih =>
        obtain ⟨c, hc, hcsmall, hcs⟩ := ih
        by_cases hz : f a = 0
        · refine ⟨c, hc, hcsmall, ?_⟩
          intro i hi hfi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact False.elim (hfi hz)
          · exact hcs i hi hfi
        · refine ⟨min c ‖f a‖, lt_min hc (norm_pos_iff.mpr hz),
            (min_le_left _ _).trans hcsmall, ?_⟩
          intro i hi hfi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (hcs i hi hfi)
  obtain ⟨c, hc, hs, hf⟩ := h Finset.univ
  exact ⟨c, hc, hs, fun i hi => hf i (Finset.mem_univ i) hi⟩

theorem nonzero_table_product_lower {ι : Type*} (f : ι → ℂ)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, f i ≠ 0 → c ≤ ‖f i‖)
    {n : ℕ} (s : Fin n → ι) (hp : (∏ i, f (s i)) ≠ 0) :
    c ^ n ≤ ‖∏ i, f (s i)‖ := by
  have hnonzero (i : Fin n) : f (s i) ≠ 0 := by
    intro hz
    exact hp (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  rw [norm_prod]
  calc
    c ^ n = ∏ _i : Fin n, c := by simp
    _ ≤ ∏ i : Fin n, ‖f (s i)‖ :=
      Finset.prod_le_prod₀ (fun _ _ => hc) (fun i _ => hf (s i) (hnonzero i))

/-- The twelve entries are actual matrix-state and Pauli-state numbers.
No nonzero coefficient or lower bound is assumed in this definition. -/
def unaryCoordinateTable (V : UnaryFrame) :
    (Bit × Bit) ⊕ (Bit × Fin 4) → ℂ
  | Sum.inl p => V.matrix.conjTranspose p.2 p.1
  | Sum.inr p => PauliSamplingCoordinates.unaryCoordinates
      (fun b => V.matrix.conjTranspose b p.1) p.2

/-- One c works simultaneously for both easy estimators at EVERY width.
This statement requires no algebraicity yet; the eventual arithmetic
algorithm will require the separate algebraic-frame theorem. -/
theorem endpoint_separation (V : UnaryFrame) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
      (∀ n (x z : Bits n), framedEndpoint V x z ≠ 0 →
        c ^ n ≤ ‖framedEndpoint V x z‖) ∧
      (∀ n (x : Bits n) (p : PauliSamplingCoordinates.Label n),
        PauliSamplingCoordinates.endpointCoordinates V x p ≠ 0 →
        c ^ n ≤ ‖PauliSamplingCoordinates.endpointCoordinates V x p‖) := by
  obtain ⟨c, hc, hs, hf⟩ := exists_table_separation (unaryCoordinateTable V)
  refine ⟨c, hc, hs, ?_, ?_⟩
  · intro n x z hz
    rw [framedEndpoint_eq_product] at hz ⊢
    exact nonzero_table_product_lower (unaryCoordinateTable V) hc.le hf
      (fun i => Sum.inl (x i, z i)) hz
  · intro n x p hp
    unfold PauliSamplingCoordinates.endpointCoordinates at hp ⊢
    rw [framedEndpoint_eq_tensorState, PauliSamplingCoordinates.coordinates_product] at hp ⊢
    exact nonzero_table_product_lower (unaryCoordinateTable V) hc.le hf
      (fun i => Sum.inr (x i, p i)) hp

/-- Nonzero mixture support forces one nonzero product coordinate; it is
not necessary for both coordinates to be nonzero. -/
theorem mixtureMass_lower {Ω : Type*} [Fintype Ω]
    (a b : Ω → ℂ) (π : Equiv.Perm Ω) {c : ℝ} (hc : 0 < c) (n : ℕ)
    (ha : ∀ z, a z ≠ 0 → c ^ n ≤ ‖a z‖)
    (hb : ∀ z, b z ≠ 0 → c ^ n ≤ ‖b z‖)
    (z : Ω) (hq : mixtureMass a b π z ≠ 0) :
    c ^ (2 * n) / 2 ≤ mixtureMass a b π z := by
  have hpow : 0 ≤ c ^ n := pow_nonneg hc.le _
  have hp : c ^ (2 * n) = (c ^ n) ^ 2 := by rw [mul_comm 2 n, pow_mul]
  have hne : a z ≠ 0 ∨ b (π z) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hq ((mixtureMass_eq_zero_iff a b π z).mpr h)
  unfold mixtureMass
  rw [hp]
  rcases hne with hz | hz
  · have hl := ha z hz
    have hs : (c ^ n) ^ 2 ≤ ‖a z‖ ^ 2 := pow_le_pow_left₀ hpow hl 2
    nlinarith [sq_nonneg ‖b (π z)‖]
  · have hl := hb (π z) hz
    have hs : (c ^ n) ^ 2 ≤ ‖b (π z)‖ ^ 2 := pow_le_pow_left₀ hpow hl 2
    nlinarith [sq_nonneg ‖a z‖]

/-- Exact zero support can be read off the actual finite table products.
This records the mathematical zero test, not its bit-cost implementation. -/
theorem table_product_zero_iff {ι : Type*} (f : ι → ℂ) {n : ℕ}
    (s : Fin n → ι) : (∏ i, f (s i)) = 0 ↔ ∃ i, f (s i) = 0 := by
  classical
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]

/-! ## Explicit perturbation estimate for a genuinely bounded ratio -/

/-- The numerator-to-denominator bound removes the otherwise quadratic
inverse-denominator loss. No approximate-ratio bound is assumed. -/
theorem bounded_ratio_stability {z z' : ℂ} {q q' d ε τ : ℝ}
    (hd : 0 < d) (hdq : d ≤ q) (hzq : ‖z‖ ≤ q)
    (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hτsmall : τ ≤ d / 2)
    (hzerr : ‖z' - z‖ ≤ ε) (hqerr : |q' - q| ≤ τ) :
    ‖z' / (q' : ℂ) - z / (q : ℂ)‖ ≤ 2 * (ε + τ) / d := by
  have hq : 0 < q := hd.trans_le hdq
  have hq'half : d / 2 ≤ q' := by
    have hb := (abs_le.mp hqerr).1
    linarith
  have hq' : 0 < q' := lt_of_lt_of_le (by linarith : 0 < d / 2) hq'half
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  have hq'c : (q' : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hq'
  have hratio : ‖z / (q : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    exact (div_le_one hq).mpr hzq
  have hdiff : z' / (q' : ℂ) - z / (q : ℂ) =
      ((z' - z) + (z / (q : ℂ)) * ((q : ℂ) - (q' : ℂ))) / (q' : ℂ) := by
    field_simp
    ring
  have hn : ‖(z' - z) + (z / (q : ℂ)) * ((q : ℂ) - (q' : ℂ))‖ ≤ ε + τ := by
    calc
      _ ≤ ‖z' - z‖ + ‖(z / (q : ℂ)) * ((q : ℂ) - (q' : ℂ))‖ := norm_add_le _ _
      _ = ‖z' - z‖ + ‖z / (q : ℂ)‖ * |q' - q| := by
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_sub_comm]
      _ ≤ ε + 1 * τ := add_le_add hzerr
        (mul_le_mul hratio hqerr (abs_nonneg _) (by norm_num))
      _ = ε + τ := by ring
  have hinv : 1 / q' ≤ 2 / d := by
    calc
      1 / q' ≤ 1 / (d / 2) := one_div_le_one_div_of_le (by linarith) hq'half
      _ = 2 / d := by ring
  rw [hdiff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq']
  calc
    _ ≤ (ε + τ) / q' := div_le_div_of_nonneg_right hn hq'.le
    _ = (ε + τ) * (1 / q') := by ring
    _ ≤ (ε + τ) * (2 / d) := mul_le_mul_of_nonneg_left hinv (add_nonneg hε hτ)
    _ = 2 * (ε + τ) / d := by ring

/-- Instantiation with the ACTUAL mixture numerator, denominator and phase.
The lower-bound input can be supplied by endpoint_separation/mixtureMass_lower. -/
theorem mixture_ratio_stability {Ω : Type*} [Fintype Ω]
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω) (hω : ‖ω z‖ = 1)
    {N : ℂ} {Q d ε τ : ℝ} (hd : 0 < d) (hdq : d ≤ mixtureMass a b π z)
    (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hτsmall : τ ≤ d / 2)
    (hN : ‖N - numerator a b ω π z‖ ≤ ε)
    (hQ : |Q - mixtureMass a b π z| ≤ τ) :
    ‖N / (Q : ℂ) - estimator a b ω π z‖ ≤ 2 * (ε + τ) / d := by
  have hq : mixtureMass a b π z ≠ 0 := ne_of_gt (hd.trans_le hdq)
  rw [estimator, if_neg hq]
  exact bounded_ratio_stability hd hdq (norm_numerator_le_mixtureMass a b ω π z hω)
    hε hτ hτsmall hN hQ

/-- A quarter-error budget with precision linear in log(1/d).
The estimate concerns precision and leaves the arithmetic cost separate. -/
theorem mixture_ratio_quarter_error {Ω : Type*} [Fintype Ω]
    (a b ω : Ω → ℂ) (π : Equiv.Perm Ω) (z : Ω) (hω : ‖ω z‖ = 1)
    {N : ℂ} {Q d η : ℝ} (hd : 0 < d) (hdq : d ≤ mixtureMass a b π z)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hN : ‖N - numerator a b ω π z‖ ≤ η * d / 16)
    (hQ : |Q - mixtureMass a b π z| ≤ η * d / 16) :
    ‖N / (Q : ℂ) - estimator a b ω π z‖ ≤ η / 4 := by
  have ht : η * d / 16 ≤ d / 2 := by
    have hηd := mul_le_mul_of_nonneg_right hη1 hd.le
    nlinarith
  have h := mixture_ratio_stability a b ω π z hω hd hdq
    (by positivity : 0 ≤ η * d / 16) (by positivity) ht hN hQ
  have he : 2 * (η * d / 16 + η * d / 16) / d = η / 4 := by
    field_simp [ne_of_gt hd]
    ring
  simpa only [he] using h

end

end AdditiveDichotomyRebuild.FiniteCoordinateSeparation
