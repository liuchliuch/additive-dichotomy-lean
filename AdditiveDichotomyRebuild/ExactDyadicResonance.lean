import Mathlib

/-!
# Exact dyadic resonances at occurrences

Suppose that d(k) / 2^(width k) tends to c > 0. Consider the dyadic
form d(k) = 2^a and the Weil form d(k) = (2^a + s) / 3 with s in
{−2, −1, 1, 2}. For the Weil form assume also that the widths tend
to infinity.

For each form, either it occurs only finitely often or one integer
shift t gives a = width k + t at every sufficiently late occurrence.
The exponent a is natural, but t can be negative. The index k may
enumerate a progression of widths. The conclusions are conditional
on occurrences and give no eventual exclusion of odd-base branches.
-/

namespace AdditiveDichotomyRebuild.ExactDyadicResonance

open Filter

/-! ## Concrete isolation of integral powers -/

/-- Distinct integral powers of two are separated by a factor of at least two. -/
theorem two_mul_zpow_le_of_lt {i j : ℤ} (hij : i < j) :
    2 * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by
  have hstep : i + 1 ≤ j := by omega
  have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hstep
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at hpow
  nlinarith

/-- A positive center has a neighborhood containing at most one integral
power of two. This is a proved isolation bound, not a discreteness oracle. -/
theorem zpow_exponent_eq_of_close {c : ℝ} (hc : 0 < c) {i j : ℤ}
    (hi : |(2 : ℝ) ^ i - c| < c / 4)
    (hj : |(2 : ℝ) ^ j - c| < c / 4) : i = j := by
  obtain ⟨hi_lower, hi_upper⟩ := abs_lt.mp hi
  obtain ⟨hj_lower, hj_upper⟩ := abs_lt.mp hj
  rcases lt_trichotomy i j with hij | hij | hji
  · have hgap := two_mul_zpow_le_of_lt hij
    exfalso
    linarith
  · exact hij
  · have hgap := two_mul_zpow_le_of_lt hji
    exfalso
    linarith

/-- A particular power is isolated from all other integral powers. -/
theorem zpow_eq_of_close_to_zpow {i j : ℤ}
    (h : |(2 : ℝ) ^ i - (2 : ℝ) ^ j| < (2 : ℝ) ^ j / 4) : i = j := by
  apply zpow_exponent_eq_of_close (zpow_pos (by norm_num : (0 : ℝ) < 2) j) h
  simp only [sub_self, abs_zero]
  positivity

/-! ## Occurrence-sensitive exactification

The relation `R k i` can encode both a branch and an exponent or shift.
Uniform convergence is required only at occurrences. No witness is chosen
at indices where the branch does not occur.
-/

/-- Arbitrarily late occurrences, together with asymptotic closeness to a
positive constant, force a single exact integral power on the occurrence tail. -/
theorem exactify_unbounded_occurrences {ι : Type*}
    (R : ℕ → ι → Prop) (z : ℕ → ι → ℤ) {c : ℝ} (hc : 0 < c)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ i,
      R k i → |(2 : ℝ) ^ (z k i) - c| < ε)
    (hlate : ∀ N : ℕ, ∃ k, N ≤ k ∧ ∃ i, R k i) :
    ∃ t : ℤ, c = (2 : ℝ) ^ t ∧
      ∃ N : ℕ, ∀ k ≥ N, ∀ i, R k i → z k i = t := by
  obtain ⟨N, hN⟩ := happrox (c / 4) (by positivity)
  obtain ⟨k₀, hk₀, i₀, hi₀⟩ := hlate N
  let t : ℤ := z k₀ i₀
  have htail : ∀ k ≥ N, ∀ i, R k i → z k i = t := by
    intro k hk i hi
    exact zpow_exponent_eq_of_close hc (hN k hk i hi) (hN k₀ hk₀ i₀ hi₀)
  have hlimit : c = (2 : ℝ) ^ t := by
    by_contra hne
    have hdist : 0 < |(2 : ℝ) ^ t - c| :=
      abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    obtain ⟨M, hM⟩ := happrox |(2 : ℝ) ^ t - c| hdist
    obtain ⟨k, hk, i, hi⟩ := hlate (max N M)
    have hkN : N ≤ k := (le_max_left N M).trans hk
    have hkM : M ≤ k := (le_max_right N M).trans hk
    have hstrict := hM k hkM i hi
    rw [htail k hkN i hi] at hstrict
    exact (lt_irrefl _) hstrict
  exact ⟨t, hlimit, N, htail⟩

/-- A natural-indexed branch has either finitely many occurrences or the
exact occurrence-tail conclusion. Finite occurrences are proved finite by
containment in an actual finite prefix. -/
theorem occurrence_dichotomy {ι : Type*}
    (R : ℕ → ι → Prop) (z : ℕ → ι → ℤ) {c : ℝ} (hc : 0 < c)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ i,
      R k i → |(2 : ℝ) ^ (z k i) - c| < ε) :
    Set.Finite {k : ℕ | ∃ i, R k i} ∨
      ∃ t : ℤ, c = (2 : ℝ) ^ t ∧
        ∃ N : ℕ, ∀ k ≥ N, ∀ i, R k i → z k i = t := by
  classical
  by_cases hnone : ∃ N : ℕ, ∀ k ≥ N, ∀ i, ¬ R k i
  · left
    obtain ⟨N, hN⟩ := hnone
    apply (Finset.finite_toSet (Finset.range N)).subset
    rintro k ⟨i, hi⟩
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hk
    exact hN k (Nat.le_of_not_gt hk) i hi
  · right
    push_neg at hnone
    exact exactify_unbounded_occurrences R z hc happrox hnone

/-- The usual full-sequence result is a special case. An integer-power
sequence converging to a positive limit is eventually constant, and the
limit itself is that power. This statement also allows negative exponents. -/
theorem tendsto_zpow_eventually_constant {z : ℕ → ℤ} {c : ℝ}
    (hc : 0 < c)
    (hz : Tendsto (fun k => (2 : ℝ) ^ (z k)) atTop (nhds c)) :
    ∃ t : ℤ, c = (2 : ℝ) ^ t ∧ ∀ᶠ k in atTop, z k = t := by
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ _i : Unit,
      True → |(2 : ℝ) ^ (z k) - c| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz ε hε
    refine ⟨N, ?_⟩
    intro k hk _ _
    simpa only [Real.dist_eq] using hN k hk
  obtain ⟨t, ht, N, hN⟩ := exactify_unbounded_occurrences
    (fun (_k : ℕ) (_i : Unit) => True) (fun k _ => z k) hc happrox
    (fun N => ⟨N, le_rfl, (), trivial⟩)
  refine ⟨t, ht, Filter.eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro k hk
  exact hN k hk () trivial

/-! ## Algebra of normalized actual dimensions -/

/-- Natural powers divided by the width power are actual integer powers.
The subtraction occurs in `ℤ`, not in `ℕ`. -/
theorem normalized_power_identity {d e c : ℝ} {a n : ℕ}
    (hd : d = c * (2 : ℝ) ^ n + e) (ha : d = (2 : ℝ) ^ a) :
    (2 : ℝ) ^ ((a : ℤ) - (n : ℤ)) - c = e / (2 : ℝ) ^ n := by
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  have hden : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  apply (eq_div_iff hden).mpr
  rw [sub_mul, div_mul_cancel₀ _ hden]
  linarith

/-- The Weil branch has the same normalization, with the exact signed
correction retained. There is no rounding or asymptotic substitution here. -/
theorem normalized_weil_identity {d e c s : ℝ} {a n : ℕ}
    (hd : d = c * (2 : ℝ) ^ n + e)
    (ha : d = ((2 : ℝ) ^ a + s) / 3) :
    (2 : ℝ) ^ ((a : ℤ) - (n : ℤ)) - 3 * c =
      (3 * e - s) / (2 : ℝ) ^ n := by
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  have hden : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  apply (eq_div_iff hden).mpr
  rw [sub_mul, div_mul_cancel₀ _ hden]
  linarith

/-- A fixed bounded correction vanishes after division by the dyadic width. -/
theorem tendsto_one_div_two_pow :
    Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  simpa only [one_div, inv_pow] using h

/-- The four allowed corrections in the Weil branch. Membership of a
constituent dimension in this branch is a separate condition. -/
def WeilShift (s : ℤ) : Prop := s = -2 ∨ s = -1 ∨ s = 1 ∨ s = 2

theorem WeilShift.abs_cast_le_two {s : ℤ} (hs : WeilShift s) : |(s : ℝ)| ≤ 2 := by
  rcases hs with rfl | rfl | rfl | rfl <;> norm_num

/-- Uniform control of the four corrections, used to avoid selecting a
separate subsequence for every sign. -/
theorem weil_normalized_error_bound (e s : ℝ) (n : ℕ) (hs : |s| ≤ 2) :
    |(3 * e - s) / (2 : ℝ) ^ n| ≤
      3 * |e / (2 : ℝ) ^ n| + 2 * (1 / (2 : ℝ) ^ n) := by
  have hrecip : 0 ≤ 1 / (2 : ℝ) ^ n := by positivity
  calc
    |(3 * e - s) / (2 : ℝ) ^ n| =
        |3 * (e / (2 : ℝ) ^ n) - s * (1 / (2 : ℝ) ^ n)| := by
          congr 1
          ring
    _ ≤ |3 * (e / (2 : ℝ) ^ n)| + |s * (1 / (2 : ℝ) ^ n)| := abs_sub _ _
    _ = 3 * |e / (2 : ℝ) ^ n| + |s| * (1 / (2 : ℝ) ^ n) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hrecip]
      norm_num
    _ ≤ 3 * |e / (2 : ℝ) ^ n| + 2 * (1 / (2 : ℝ) ^ n) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hrecip)

/-! ## The two exact branch dichotomies -/

/-- Exactification of `d_k = 2^a` at occurrences, for arbitrary width
indexing. The near-dyadic decomposition is needed only eventually.

The natural occurrence exponent also proves `0 ≤ width k + t`; no
truncated negative exponent can enter the dimension identity. -/
theorem dyadic_branch_dichotomy (width : ℕ → ℕ) {d e : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (width k) + e k)
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (width k)) atTop (nhds 0)) :
    Set.Finite {k : ℕ | ∃ a : ℕ, d k = (2 : ℝ) ^ a} ∨
      ∃ t : ℤ, c = (2 : ℝ) ^ t ∧ ∃ N : ℕ,
        ∀ k ≥ N, ∀ a : ℕ, d k = (2 : ℝ) ^ a →
          (a : ℤ) = (width k : ℤ) + t ∧
          0 ≤ (width k : ℤ) + t ∧
          d k = (2 : ℝ) ^ ((width k : ℤ) + t) ∧ e k = 0 := by
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp hd
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ a : ℕ,
      d k = (2 : ℝ) ^ a →
        |(2 : ℝ) ^ ((a : ℤ) - (width k : ℤ)) - c| < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp he ε hε
    refine ⟨max D M, ?_⟩
    intro k hk a ha
    have hkD := (le_max_left D M).trans hk
    have hkM := (le_max_right D M).trans hk
    rw [normalized_power_identity (hD k hkD) ha]
    simpa only [Real.dist_eq, sub_zero] using hM k hkM
  rcases occurrence_dichotomy (fun k (a : ℕ) => d k = (2 : ℝ) ^ a)
      (fun k (a : ℕ) => (a : ℤ) - (width k : ℤ)) hc happrox with hfin | ⟨t, ht, N, hN⟩
  · exact Or.inl hfin
  · right
    refine ⟨t, ht, max D N, ?_⟩
    intro k hk a ha
    have hkD := (le_max_left D N).trans hk
    have hkN := (le_max_right D N).trans hk
    have hz := hN k hkN a ha
    have haeq : (a : ℤ) = (width k : ℤ) + t := by omega
    have hnonneg : 0 ≤ (width k : ℤ) + t := by
      rw [← haeq]
      exact_mod_cast (Nat.zero_le a)
    have hdim : d k = (2 : ℝ) ^ ((width k : ℤ) + t) := by
      calc
        d k = (2 : ℝ) ^ a := ha
        _ = (2 : ℝ) ^ (a : ℤ) := by simp only [zpow_natCast]
        _ = (2 : ℝ) ^ ((width k : ℤ) + t) := by rw [haeq]
    have herr := normalized_power_identity (hD k hkD) ha
    rw [hz, ← ht, sub_self] at herr
    have hden : (2 : ℝ) ^ (width k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hezero : e k = 0 := by
      have h := (eq_div_iff hden).mp herr
      simpa only [zero_mul] using h.symm
    exact ⟨haeq, hnonneg, hdim, hezero⟩

/-- Exactification of all four Weil corrections simultaneously. The first
alternative is a finite occurrence set, not eventual non-occurrence of an
odd-base branch. Widths tending to infinity make the bounded corrections
negligible. In particular one may take `width k = r + h*k` for `h > 0`. -/
theorem weil_branch_dichotomy (width : ℕ → ℕ) {d e : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hw : Tendsto width atTop atTop)
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (width k) + e k)
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (width k)) atTop (nhds 0)) :
    Set.Finite {k : ℕ | ∃ a : ℕ, ∃ s : ℤ,
      WeilShift s ∧ d k = ((2 : ℝ) ^ a + (s : ℝ)) / 3} ∨
      ∃ t : ℤ, 3 * c = (2 : ℝ) ^ t ∧ ∃ N : ℕ,
        ∀ k ≥ N, ∀ a : ℕ, ∀ s : ℤ, WeilShift s →
          d k = ((2 : ℝ) ^ a + (s : ℝ)) / 3 →
          (a : ℤ) = (width k : ℤ) + t ∧
          0 ≤ (width k : ℤ) + t ∧
          d k = ((2 : ℝ) ^ ((width k : ℤ) + t) + (s : ℝ)) / 3 ∧
          e k = (s : ℝ) / 3 := by
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp hd
  have hinv : Tendsto (fun k => 1 / (2 : ℝ) ^ (width k)) atTop (nhds 0) :=
    tendsto_one_div_two_pow.comp hw
  let R : ℕ → (ℕ × ℤ) → Prop := fun k p =>
    WeilShift p.2 ∧ d k = ((2 : ℝ) ^ p.1 + (p.2 : ℝ)) / 3
  let z : ℕ → (ℕ × ℤ) → ℤ := fun k p => (p.1 : ℤ) - (width k : ℤ)
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ p,
      R k p → |(2 : ℝ) ^ (z k p) - 3 * c| < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp he (ε / 6) (by positivity)
    obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp hinv (ε / 4) (by positivity)
    refine ⟨max D (max M Q), ?_⟩
    intro k hk p hp
    have hkD : D ≤ k := (le_max_left D (max M Q)).trans hk
    have hkMQ : max M Q ≤ k := (le_max_right D (max M Q)).trans hk
    have hkM : M ≤ k := (le_max_left M Q).trans hkMQ
    have hkQ : Q ≤ k := (le_max_right M Q).trans hkMQ
    have hsmall : |e k / (2 : ℝ) ^ (width k)| < ε / 6 := by
      simpa only [Real.dist_eq, sub_zero] using hM k hkM
    have hrecip : 1 / (2 : ℝ) ^ (width k) < ε / 4 := by
      have hpos : 0 ≤ 1 / (2 : ℝ) ^ (width k) := by positivity
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hpos] using hQ k hkQ
    have hbound := weil_normalized_error_bound (e k) (p.2 : ℝ) (width k)
      (WeilShift.abs_cast_le_two hp.1)
    change |(2 : ℝ) ^ ((p.1 : ℤ) - (width k : ℤ)) - 3 * c| < ε
    rw [normalized_weil_identity (hD k hkD) hp.2]
    linarith
  rcases occurrence_dichotomy R z (by positivity : 0 < 3 * c) happrox with
      hfin | ⟨t, ht, N, hN⟩
  · left
    have hsets : {k : ℕ | ∃ p, R k p} =
        {k : ℕ | ∃ a : ℕ, ∃ s : ℤ,
          WeilShift s ∧ d k = ((2 : ℝ) ^ a + (s : ℝ)) / 3} := by
      ext k
      constructor
      · rintro ⟨⟨a, s⟩, hs, ha⟩
        exact ⟨a, s, hs, ha⟩
      · rintro ⟨a, s, hs, ha⟩
        exact ⟨(a, s), hs, ha⟩
    rw [← hsets]
    exact hfin
  · right
    refine ⟨t, ht, max D N, ?_⟩
    intro k hk a s hs ha
    have hkD := (le_max_left D N).trans hk
    have hkN := (le_max_right D N).trans hk
    have hz : (a : ℤ) - (width k : ℤ) = t := hN k hkN (a, s) ⟨hs, ha⟩
    have haeq : (a : ℤ) = (width k : ℤ) + t := by omega
    have hnonneg : 0 ≤ (width k : ℤ) + t := by
      rw [← haeq]
      exact_mod_cast (Nat.zero_le a)
    have hpower : (2 : ℝ) ^ a = (2 : ℝ) ^ ((width k : ℤ) + t) := by
      calc
        (2 : ℝ) ^ a = (2 : ℝ) ^ (a : ℤ) := by simp only [zpow_natCast]
        _ = (2 : ℝ) ^ ((width k : ℤ) + t) := by rw [haeq]
    have hdim : d k = ((2 : ℝ) ^ ((width k : ℤ) + t) + (s : ℝ)) / 3 := by
      rw [ha, hpower]
    have herr := normalized_weil_identity (hD k hkD) ha
    rw [hz, ← ht, sub_self] at herr
    have hden : (2 : ℝ) ^ (width k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have heexact : e k = (s : ℝ) / 3 := by
      have h := (eq_div_iff hden).mp herr
      linarith
    exact ⟨haeq, hnonneg, hdim, heexact⟩

end AdditiveDichotomyRebuild.ExactDyadicResonance
