import AdditiveDichotomyRebuild.OddBaseSparseDimensions
import AdditiveDichotomyRebuild.ExactDyadicResonance
import AdditiveDichotomyRebuild.BoundedScalarPrimes

/-!
# Arithmetic of degrees close to a multiple of a power of two

On the progression `n = r + h * k` with `h > 0`, suppose the degrees are
eventually `c * 2^n + e k`, where `c > 0` and `e k / 2^n` tends to zero.
Assume `NumericDegreeAlternatives` holds eventually for a fixed bound and
a finite set of primes.

The odd-base alternatives occur on a set of parameters `k` of density zero.
Outside this set, all sufficiently large parameters satisfy the exact dyadic
or Weil formula, with `|e k| ≤ 2 / 3`. Density is measured along the given
progression.
-/

namespace AdditiveDichotomyRebuild.SparseDegreeArithmetic

open Filter SparseWidthSeparation OddBaseSparseDimensions
open IrrationalRotationSeparation ExactDyadicResonance

/-! ## Actual progression and elementary growth -/

theorem progression_tendsto (r : ℕ) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun k : ℕ => r + h * k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop N] with k hk
  have hm := Nat.mul_le_mul_right k (show 1 ≤ h by omega)
  simp only [one_mul] at hm
  omega

/-- The actual dimension eventually exceeds every fixed real bound.
This is derived from the decomposition and error limit, not supplied as a
separate growth assumption. -/
theorem eventually_dimension_gt (width : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    {d e : ℕ → ℝ} (hw : Tendsto width atTop atTop)
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (width k) + e k)
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (width k)) atTop (nhds 0))
    (B : ℝ) : ∀ᶠ k in atTop, B < d k := by
  have hsmall : ∀ᶠ k in atTop, -c / 2 < e k / (2 : ℝ) ^ (width k) :=
    he.eventually (lt_mem_nhds (by linarith : -c / 2 < 0))
  have hdecay := tendsto_one_div_two_pow.comp hw
  have hrecip : ∀ᶠ k in atTop,
      1 / (2 : ℝ) ^ (width k) < c / (2 * (|B| + 1)) :=
    hdecay.eventually (gt_mem_nhds (by positivity : 0 < c / (2 * (|B| + 1))))
  filter_upwards [hd, hsmall, hrecip] with k hdk hek hrk
  have hpow : 0 < (2 : ℝ) ^ (width k) := by positivity
  have helower := (lt_div_iff₀ hpow).mp hek
  have hrecip' := (div_lt_iff₀ hpow).mp hrk
  have hden : 0 < 2 * (|B| + 1) := by positivity
  have hlarge : 2 * (|B| + 1) < c * (2 : ℝ) ^ (width k) := by
    calc
      2 * (|B| + 1) = 1 * (2 * (|B| + 1)) := by ring
      _ < (c / (2 * (|B| + 1)) * (2 : ℝ) ^ (width k)) *
          (2 * (|B| + 1)) := mul_lt_mul_of_pos_right hrecip' hden
      _ = c * (2 : ℝ) ^ (width k) := by
        field_simp [ne_of_gt hden] <;> ring
  have hB : B ≤ |B| := le_abs_self B
  nlinarith

/-- A finite set of occurrence indices can be absorbed into a threshold. -/
theorem finite_eventually_not_mem {E : Set ℕ} (hE : E.Finite) :
    ∀ᶠ k in atTop, k ∉ E := by
  obtain ⟨N, hN⟩ := hE.bddAbove
  filter_upwards [eventually_ge_atTop (N + 1)] with k hk
  intro hmem
  have hbound : k ≤ N := hN hmem
  omega

/-! ## Odd-base sparsity with only progression-indexed asymptotics -/

/-- An eventual rotation bound suffices; the finite initial segment is
absorbed into the separation threshold rather than silently discarded. -/
theorem sparse_of_eventual_rotation_bound {E : Set ℕ} {θ β : ℝ}
    {δ : ℕ → ℝ} (hθ : Irrational θ) (hδ : Tendsto δ atTop (nhds 0))
    (hbound : ∀ᶠ k in atTop,
      k ∈ E → integerDistance ((k : ℝ) * θ + β) ≤ δ k) :
    HasNaturalDensityZero E := by
  obtain ⟨D, hD⟩ := eventually_atTop.mp hbound
  apply SparseDensityLimits.hasNaturalDensityZero_of_separatedAfter
  intro q hq
  obtain ⟨T, hT⟩ := separatedAfter_exceptionalSet (β := β) hθ hδ q hq
  refine ⟨max D (max T 1), ?_⟩
  intro x y hx hy hxL hyL hxy
  have hxD : D ≤ x := (le_max_left D (max T 1)).trans hxL
  have hyD : D ≤ y := (le_max_left D (max T 1)).trans hyL
  have hxT1 : max T 1 ≤ x := (le_max_right D (max T 1)).trans hxL
  have hyT1 : max T 1 ≤ y := (le_max_right D (max T 1)).trans hyL
  exact hT ⟨(le_max_right T 1).trans hxT1, hD x hxD hx⟩
    ⟨(le_max_right T 1).trans hyT1, hD y hyD hy⟩
    ((le_max_left T 1).trans hxT1) ((le_max_left T 1).trans hyT1) hxy

/-- The logarithmic envelope for an arbitrary actual width function. -/
theorem tendsto_width_logarithmic_envelope (width : ℕ → ℕ)
    (b c : ℝ) {e : ℕ → ℝ}
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (width k)) atTop (nhds 0)) :
    Tendsto (fun k => |Real.logb b (1 + e k / (c * (2 : ℝ) ^ (width k)))|)
      atTop (nhds 0) := by
  have hnorm : Tendsto (fun k => e k / (c * (2 : ℝ) ^ (width k)))
      atTop (nhds 0) := by
    have hfun : (fun k => (e k / (2 : ℝ) ^ (width k)) / c) =
        (fun k => e k / (c * (2 : ℝ) ^ (width k))) := by
      funext k
      rw [div_div, mul_comm ((2 : ℝ) ^ (width k)) c]
    simpa only [hfun, zero_div] using he.div_const c
  have harg : Tendsto (fun k => 1 + e k / (c * (2 : ℝ) ^ (width k)))
      atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hnorm
  have hlog := (Real.continuousAt_logb (b := b)
    (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp harg
  simpa only [Function.comp_def, Real.logb_one, abs_zero] using hlog.abs

/-- Odd-base powers remain sparse when the family exists only on the
progression. The irrational frequency is `h * log_b 2`, not `log_b 2`.
The density denominator is the number of progression parameters. -/
theorem sparse_progression_power_occurrences (r : ℕ) {h b : ℕ}
    (hh : 0 < h) (hb : 1 < b) (hodd : Odd b)
    {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (r + h * k) + e k)
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (r + h * k)) atTop (nhds 0)) :
    HasNaturalDensityZero (powerOccurrenceSet b d) := by
  apply sparse_of_eventual_rotation_bound
    (θ := (h : ℝ) * Real.logb (b : ℝ) 2)
    (β := (r : ℝ) * Real.logb (b : ℝ) 2 + Real.logb (b : ℝ) c)
    (δ := fun k => |Real.logb (b : ℝ) (1 + e k / (c * (2 : ℝ) ^ (r + h * k)))|)
    (irrational_progression_frequency (irrational_logb_two_of_odd hb hodd) hh)
    (tendsto_width_logarithmic_envelope (fun k => r + h * k) (b : ℝ) c he)
  filter_upwards [hd] with k hdk
  rintro ⟨a, ha⟩
  have hpower : (b : ℝ) ^ a = c * (2 : ℝ) ^ (r + h * k) + e k :=
    ha.symm.trans hdk
  have hbound := integerDistance_le_logarithmicEnvelope_of_power
    (e := fun _ => e k) (n := r + h * k)
    (by exact_mod_cast hb : (1 : ℝ) < b) hc hpower
  simpa only [logarithmicEnvelope, logarithmicError, progression_phase] using hbound

/-- Constant shifts and a factor of two preserve the actual normalized
error limit on any width sequence tending to infinity. -/
theorem tendsto_width_shifted_error (width : ℕ → ℕ)
    (hw : Tendsto width atTop atTop) {e : ℕ → ℝ}
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (width k)) atTop (nhds 0)) (η : ℝ) :
    Tendsto (fun k => (2 * e k - η) / (2 : ℝ) ^ (width k))
      atTop (nhds 0) := by
  have hdecay := tendsto_one_div_two_pow.comp hw
  have hlin : Tendsto
      (fun k => 2 * (e k / (2 : ℝ) ^ (width k)) - η * (1 / (2 : ℝ) ^ (width k)))
      atTop (nhds (2 * 0 - η * 0)) :=
    (tendsto_const_nhds.mul he).sub (tendsto_const_nhds.mul hdecay)
  have hfun : (fun k => (2 * e k - η) / (2 : ℝ) ^ (width k)) =
      (fun k => 2 * (e k / (2 : ℝ) ^ (width k)) - η * (1 / (2 : ℝ) ^ (width k))) := by
    funext k
    ring
  rw [hfun]
  simpa only [mul_zero, sub_zero] using hlin

theorem sparse_progression_half_power_occurrences (r : ℕ) {h b : ℕ}
    (hh : 0 < h) (hb : 1 < b) (hodd : Odd b)
    {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (r + h * k) + e k)
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (r + h * k)) atTop (nhds 0))
    (η : ℝ) : HasNaturalDensityZero (halfPowerOccurrenceSet b η d) := by
  have hform : ∀ᶠ k in atTop,
      2 * d k - η = (2 * c) * (2 : ℝ) ^ (r + h * k) + (2 * e k - η) := by
    filter_upwards [hd] with k hk
    rw [hk]
    ring
  have hzero := sparse_progression_power_occurrences r hh hb hodd
    (by positivity : 0 < 2 * c) hform
    (tendsto_width_shifted_error _ (progression_tendsto r hh) he η)
  apply densityZero_of_subset hzero
  rintro k ⟨a, ha⟩
  refine ⟨a, ?_⟩
  change 2 * d k - η = (b : ℝ) ^ a
  linarith

theorem sparse_progression_signed_half_occurrences (r : ℕ) {h b : ℕ}
    (hh : 0 < h) (hb : 1 < b) (hodd : Odd b)
    {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (r + h * k) + e k)
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (r + h * k)) atTop (nhds 0)) :
    HasNaturalDensityZero (signedHalfPowerOccurrenceSet b d) :=
  SparseDensityLimits.hasNaturalDensityZero_union
    (sparse_progression_half_power_occurrences r hh hb hodd hc hd he (-1))
    (sparse_progression_half_power_occurrences r hh hb hodd hc hd he 1)

/-! ## One explicit exceptional set -/

/-- Exactly the odd-prime power and odd-base Weil occurrences. Finite
occurrences of the surviving branches are absorbed into a later threshold. -/
def oddDegreeExceptions (P : Finset ℕ) (d : ℕ → ℝ) : Set ℕ :=
  finiteUnion (P.filter (fun p => p ≠ 2)) (fun p => powerOccurrenceSet p d) ∪
    (signedHalfPowerOccurrenceSet 3 d ∪ signedHalfPowerOccurrenceSet 5 d)

theorem sparse_oddDegreeExceptions (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ℕ) {h : ℕ} (hh : 0 < h)
    {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (r + h * k) + e k)
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (r + h * k)) atTop (nhds 0)) :
    HasNaturalDensityZero (oddDegreeExceptions P d) := by
  apply SparseDensityLimits.hasNaturalDensityZero_union
  · apply SparseDensityLimits.hasNaturalDensityZero_finiteUnion
    intro p hp
    obtain ⟨hpP, hp2⟩ := Finset.mem_filter.mp hp
    exact sparse_progression_power_occurrences r hh (hP p hpP).one_lt
      ((hP p hpP).odd_of_ne_two hp2) hc hd he
  · exact SparseDensityLimits.hasNaturalDensityZero_union
      (sparse_progression_signed_half_occurrences (b := 3) r hh
        (by norm_num) (by decide) hc hd he)
      (sparse_progression_signed_half_occurrences (b := 5) r hh
        (by norm_num) (by decide) hc hd he)

/-- The finite list of candidates for a given scalar-prime bound.
Application to an extraspecial group requires a bound for its prime. -/
noncomputable def scalarPrimeCandidates (D q : ℚ) : Finset ℕ :=
  (BoundedScalarPrimes.finite_scalar_prime_candidates D q).toFinset

@[simp] theorem mem_scalarPrimeCandidates (D q : ℚ) (p : ℕ) :
    p ∈ scalarPrimeCandidates D q ↔ p.Prime ∧ (p : ℚ) - 1 ≤ 2 * D / q := by
  simp only [scalarPrimeCandidates, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

theorem scalarPrimeCandidates_prime (D q : ℚ) :
    ∀ p ∈ scalarPrimeCandidates D q, p.Prime := by
  intro p hp
  exact ((mem_scalarPrimeCandidates D q p).mp hp).1

/-! ## Transparent numerical input and exact output -/

/-- This is ONLY a numerical necessary-alternatives premise. No finite
matrix group, moment condition, or classification theorem is encoded here.
The bounded alternative deliberately allows every degree at most B. -/
def NumericDegreeAlternatives (P : Finset ℕ) (B x : ℝ) : Prop :=
  x ≤ B ∨
    (∃ p ∈ P, ∃ a : ℕ, x = (p : ℝ) ^ a) ∨
    (∃ a : ℕ, x = ((3 : ℝ) ^ a + (-1)) / 2 ∨ x = ((3 : ℝ) ^ a + 1) / 2) ∨
    (∃ a : ℕ, x = ((5 : ℝ) ^ a + (-1)) / 2 ∨ x = ((5 : ℝ) ^ a + 1) / 2) ∨
    (∃ a : ℕ, ∃ s : ℤ, WeilShift s ∧ x = ((2 : ℝ) ^ a + (s : ℝ)) / 3)

/-- Integer shifts are never truncated. The nonnegative shifted exponent
is proved from an actual natural exponent in the branch. -/
def ExactDyadicAt (c : ℝ) (n : ℕ) (d e : ℝ) : Prop :=
  ∃ t : ℤ, c = (2 : ℝ) ^ t ∧ 0 ≤ (n : ℤ) + t ∧
    d = (2 : ℝ) ^ ((n : ℤ) + t) ∧ e = 0

def ExactWeilAt (c : ℝ) (n : ℕ) (d e : ℝ) : Prop :=
  ∃ t s : ℤ, 3 * c = (2 : ℝ) ^ t ∧ WeilShift s ∧ 0 ≤ (n : ℤ) + t ∧
    d = ((2 : ℝ) ^ ((n : ℤ) + t) + (s : ℝ)) / 3 ∧ e = (s : ℝ) / 3

def ExactResonanceAt (c : ℝ) (n : ℕ) (d e : ℝ) : Prop :=
  ExactDyadicAt c n d e ∨ ExactWeilAt c n d e

/-- Finite occurrences disappear; infinite occurrences have the exact
conclusion from `ExactDyadicResonance`. No branch is assumed to occur. -/
theorem eventually_dyadic_occurrences_exact (width : ℕ → ℕ)
    {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (width k) + e k)
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (width k)) atTop (nhds 0)) :
    ∀ᶠ k in atTop, (∃ a : ℕ, d k = (2 : ℝ) ^ a) →
      ExactDyadicAt c (width k) (d k) (e k) := by
  rcases dyadic_branch_dichotomy width hc hd he with hfin | ⟨t, ht, N, hN⟩
  · filter_upwards [finite_eventually_not_mem hfin] with k hk
    intro hocc
    exact False.elim (hk hocc)
  · filter_upwards [eventually_ge_atTop N] with k hk
    rintro ⟨a, ha⟩
    obtain ⟨_, hn, hdim, herr⟩ := hN k hk a ha
    exact ⟨t, ht, hn, hdim, herr⟩

theorem eventually_weil_occurrences_exact (width : ℕ → ℕ)
    {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ} (hw : Tendsto width atTop atTop)
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (width k) + e k)
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (width k)) atTop (nhds 0)) :
    ∀ᶠ k in atTop,
      (∃ a : ℕ, ∃ s : ℤ, WeilShift s ∧ d k = ((2 : ℝ) ^ a + (s : ℝ)) / 3) →
        ExactWeilAt c (width k) (d k) (e k) := by
  rcases weil_branch_dichotomy width hc hw hd he with hfin | ⟨t, ht, N, hN⟩
  · filter_upwards [finite_eventually_not_mem hfin] with k hk
    intro hocc
    exact False.elim (hk hocc)
  · filter_upwards [eventually_ge_atTop N] with k hk
    rintro ⟨a, s, hs, ha⟩
    obtain ⟨_, hn, hdim, herr⟩ := hN k hk a s hs ha
    exact ⟨t, s, ht, hs, hn, hdim, herr⟩

/-- Arithmetic assembly. The single exceptional set is explicitly defined,
and its density is a true relative-density limit on the original progression.
The final conclusion holds eventually OUTSIDE that set, not cofinitely on
all progression indices. The only branch premise is the displayed numerical
alternatives, supplied eventually. -/
theorem sparse_degree_arithmetic (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (B : ℝ) (r : ℕ) {h : ℕ} (hh : 0 < h)
    {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (r + h * k) + e k)
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (r + h * k)) atTop (nhds 0))
    (hnum : ∀ᶠ k in atTop, NumericDegreeAlternatives P B (d k)) :
    HasNaturalDensityZero (oddDegreeExceptions P d) ∧
      ∀ᶠ k in atTop, k ∉ oddDegreeExceptions P d →
        ExactResonanceAt c (r + h * k) (d k) (e k) := by
  refine ⟨sparse_oddDegreeExceptions P hP r hh hc hd he, ?_⟩
  have hw := progression_tendsto r hh
  filter_upwards [hnum, eventually_dimension_gt _ hc hw hd he B,
    eventually_dyadic_occurrences_exact _ hc hd he,
    eventually_weil_occurrences_exact _ hc hw hd he] with k hnumk hlarge hdy hweil
  intro hgood
  rcases hnumk with hbounded | ⟨p, hp, a, ha⟩ | ⟨a, hthree⟩ | ⟨a, hfive⟩ | hweilocc
  · exact False.elim ((not_le_of_gt hlarge) hbounded)
  · by_cases hp2 : p = 2
    · subst p
      exact Or.inl (hdy ⟨a, ha⟩)
    · exact False.elim (hgood (Or.inl ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩, a, ha⟩))
  · apply False.elim
    apply hgood
    right
    left
    rcases hthree with ha | ha
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr ⟨a, ha⟩
  · apply False.elim
    apply hgood
    right
    right
    rcases hfive with ha | ha
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr ⟨a, ha⟩
  · exact Or.inr (hweil hweilocc)

/-- The scalar-bound candidate list can be passed directly to the assembly.
This does not obtain the required numerical alternatives from actual groups. -/
theorem sparse_degree_arithmetic_with_scalar_candidates (D q : ℚ)
    (B : ℝ) (r : ℕ) {h : ℕ} (hh : 0 < h)
    {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (r + h * k) + e k)
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (r + h * k)) atTop (nhds 0))
    (hnum : ∀ᶠ k in atTop, NumericDegreeAlternatives (scalarPrimeCandidates D q) B (d k)) :
    HasNaturalDensityZero (oddDegreeExceptions (scalarPrimeCandidates D q) d) ∧
      ∀ᶠ k in atTop, k ∉ oddDegreeExceptions (scalarPrimeCandidates D q) d →
        ExactResonanceAt c (r + h * k) (d k) (e k) :=
  sparse_degree_arithmetic _ (scalarPrimeCandidates_prime D q) B r hh hc hd he hnum

/-! ## Actual width sets and relative density -/

/-- Actual exceptional widths, as opposed to the indices used to count them. -/
def exceptionalWidths (r h : ℕ) (E : Set ℕ) : Set ℕ :=
  (fun k : ℕ => r + h * k) '' E

/-- Positive step gives an exact preimage identity, including index zero. -/
theorem preimage_exceptionalWidths (r : ℕ) {h : ℕ} (hh : 0 < h) (E : Set ℕ) :
    (fun k : ℕ => r + h * k) ⁻¹' exceptionalWidths r h E = E := by
  ext k
  constructor
  · rintro ⟨j, hj, heq⟩
    have heqmul : h * j = h * k := Nat.add_left_cancel heq
    have hjk : j = k := by
      rcases lt_trichotomy j k with hjk | hjk | hkj
      · have hlt := Nat.mul_lt_mul_of_pos_left hjk hh
        omega
      · exact hjk
      · have hlt := Nat.mul_lt_mul_of_pos_left hkj hh
        omega
    simpa only [hjk] using hj
  · intro hk
    exact ⟨k, hk, rfl⟩

/-- This is relative density zero in the actual progression, counted by its
first N members. It is not an absolute-width-density substitute. -/
theorem relative_density_exceptionalWidths (r : ℕ) {h : ℕ} (hh : 0 < h)
    {E : Set ℕ} (hE : HasNaturalDensityZero E) :
    Tendsto (fun N : ℕ =>
      (countBelow ((fun k : ℕ => r + h * k) ⁻¹' exceptionalWidths r h E) N : ℝ) /
        (N : ℝ)) atTop (nhds 0) := by
  rw [preimage_exceptionalWidths r hh E]
  exact hE

/-- Source-shaped arithmetic statement for functions indexed by actual widths.
Only the decomposition, error limit, and numerical alternatives on the given
progression are required. The exceptional widths are an actual subset of
that progression, and their preimage has relative density zero. -/
theorem sparse_degree_arithmetic_on_widths (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (B : ℝ) (r : ℕ) {h : ℕ} (hh : 0 < h)
    {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ᶠ k in atTop,
      d (r + h * k) = c * (2 : ℝ) ^ (r + h * k) + e (r + h * k))
    (he : Tendsto (fun k => e (r + h * k) / (2 : ℝ) ^ (r + h * k))
      atTop (nhds 0))
    (hnum : ∀ᶠ k in atTop, NumericDegreeAlternatives P B (d (r + h * k))) :
    ∃ E : Set ℕ, E ⊆ Set.range (fun k : ℕ => r + h * k) ∧
      HasNaturalDensityZero ((fun k : ℕ => r + h * k) ⁻¹' E) ∧
      ∀ᶠ k in atTop, r + h * k ∉ E →
        ExactResonanceAt c (r + h * k) (d (r + h * k)) (e (r + h * k)) := by
  let E₀ := oddDegreeExceptions P (fun k => d (r + h * k))
  obtain ⟨hzero, hexact⟩ := sparse_degree_arithmetic P hP B r hh hc hd he hnum
  refine ⟨exceptionalWidths r h E₀, ?_, ?_, ?_⟩
  · rintro n ⟨k, hk, rfl⟩
    exact ⟨k, rfl⟩
  · rw [preimage_exceptionalWidths r hh E₀]
    exact hzero
  · filter_upwards [hexact] with k hk
    intro hgood
    apply hk
    intro hbad
    exact hgood ⟨k, hbad, rfl⟩

/-- Good progression parameters have density one, and hence are not
merely nonempty or assumed to occur eventually. -/
theorem relative_density_good_parameters {E : Set ℕ} (hE : HasNaturalDensityZero E) :
    Tendsto (fun N : ℕ => (countBelow Eᶜ N : ℝ) / (N : ℝ)) atTop (nhds 1) :=
  SparseDensityLimits.tendsto_density_compl hE

/-! ## Consequences and optional numerical type restrictions -/

theorem exactResonance_error_bound {c d e : ℝ} {n : ℕ}
    (h : ExactResonanceAt c n d e) : |e| ≤ 2 / 3 := by
  rcases h with ⟨t, ht, hn, hdim, he⟩ | ⟨t, s, ht, hs, hn, hdim, he⟩
  · rw [he]
    norm_num
  · rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hbound := WeilShift.abs_cast_le_two hs
    linarith

/-- No family satisfying the explicit numerical premises can have errors
with absolute value eventually bigger than 2/3. In particular this blocks
errors tending to either infinity once that elementary eventual inequality
is supplied; no finite-group input is smuggled into this consequence. -/
theorem not_eventually_large_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (B : ℝ) (r : ℕ) {h : ℕ} (hh : 0 < h)
    {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (r + h * k) + e k)
    (he : Tendsto (fun k => e k / (2 : ℝ) ^ (r + h * k)) atTop (nhds 0))
    (hnum : ∀ᶠ k in atTop, NumericDegreeAlternatives P B (d k)) :
    ¬ (∀ᶠ k in atTop, (2 / 3 : ℝ) < |e k|) := by
  intro hlarge
  obtain ⟨hzero, hexact⟩ := sparse_degree_arithmetic P hP B r hh hc hd he hnum
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hexact.and hlarge)
  obtain ⟨k, hk, hgood⟩ :=
    SparseDensityLimits.exists_ge_not_mem_of_hasNaturalDensityZero hzero N
  exact (not_lt_of_ge (exactResonance_error_bound ((hN k hk).1 hgood))) ((hN k hk).2)

/-- A density-one exact-resonance conclusion rules out errors tending to
positive or negative infinity. The contradiction uses an arbitrarily late
good parameter, not a false assertion that bad parameters eventually stop. -/
theorem error_cannot_diverge {E : Set ℕ} (hE : HasNaturalDensityZero E)
    {width : ℕ → ℕ} {c : ℝ} {d e : ℕ → ℝ}
    (hexact : ∀ᶠ k in atTop,
      k ∉ E → ExactResonanceAt c (width k) (d k) (e k)) :
    ¬ Tendsto e atTop atTop ∧ ¬ Tendsto e atTop atBot := by
  have hnotlarge : ¬ (∀ᶠ k in atTop, (2 / 3 : ℝ) < |e k|) := by
    intro hlarge
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hexact.and hlarge)
    obtain ⟨k, hk, hgood⟩ :=
      SparseDensityLimits.exists_ge_not_mem_of_hasNaturalDensityZero hE N
    exact (not_lt_of_ge (exactResonance_error_bound ((hN k hk).1 hgood))) ((hN k hk).2)
  constructor
  · intro hplus
    apply hnotlarge
    have htail : ∀ᶠ k in atTop, (1 : ℝ) ≤ e k := (tendsto_atTop.mp hplus) 1
    filter_upwards [htail] with k hk
    have hbound := le_abs_self (e k)
    linarith
  · intro hminus
    apply hnotlarge
    have htail : ∀ᶠ k in atTop, e k ≤ (-1 : ℝ) := (tendsto_atBot.mp hminus) (-1)
    filter_upwards [htail] with k hk
    have hbound := neg_le_abs (e k)
    linarith

/-- Names here refer only to the numerical restrictions, not actual
representations or a theorem classifying them. -/
inductive NumericalRepresentationType where
  | unitary
  | orthogonal
  | symplectic

def WeilTypeRestriction : NumericalRepresentationType → ℕ → ℤ → Prop
  | .unitary, a, s => s = -((-1 : ℤ) ^ a)
  | .orthogonal, a, s => Even a ∧ s = 2
  | .symplectic, a, s => Odd a ∧ s = -2

/-- Once an upstream numerical branch carries a type restriction, exact
exponent alignment transports it without a parity assumption or truncated
negative shift. This is not a proof that actual groups satisfy the premise. -/
theorem transport_weil_type_restriction (τ : NumericalRepresentationType)
    {a n : ℕ} {t s : ℤ} (ha : (a : ℤ) = (n : ℤ) + t)
    (htype : WeilTypeRestriction τ a s) :
    0 ≤ (n : ℤ) + t ∧ WeilTypeRestriction τ ((n : ℤ) + t).toNat s := by
  rw [← ha]
  constructor
  · exact_mod_cast (Nat.zero_le a)
  · simpa using htype

end AdditiveDichotomyRebuild.SparseDegreeArithmetic
