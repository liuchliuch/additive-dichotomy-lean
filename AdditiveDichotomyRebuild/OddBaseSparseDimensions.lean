import AdditiveDichotomyRebuild.IrrationalRotationSeparation

/-!
# Sparse occurrence of odd-base dimensions near a dyadic scale

Suppose `d n = c * 2^n + e n` with `c > 0` and `e n / 2^n` tending to
zero. For each odd integer `b > 1`, irrationality of the base-`b`
logarithm of two and a vanishing logarithmic error imply that widths
with `d n = b^a` have density zero. The same holds for `(b^a + η) / 2`
with fixed real `η`, including both signs for the Weil bases 3 and 5.
The exceptional widths have relative density zero on every arithmetic
progression with positive step and may still form an infinite set.
-/

namespace AdditiveDichotomyRebuild
namespace OddBaseSparseDimensions

open Filter SparseWidthSeparation IrrationalRotationSeparation

/-- Positive natural powers of an odd base cannot be positive powers of two.
The exponent on the odd base is allowed to be zero. -/
theorem odd_pow_ne_two_pow {b : ℕ} (hb : Odd b) (a : ℕ)
    {m : ℕ} (hm : m ≠ 0) : b ^ a ≠ 2 ^ m := by
  intro heq
  have hodd : Odd (2 ^ m) := by rw [← heq]; exact hb.pow
  have heven : Even (2 ^ m) := (show Even (2 : ℕ) from even_two).pow_of_ne_zero hm
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- Irrationality is proved for every odd base greater than one, not assumed.

If `log_b 2 = q`, clearing the positive rational denominator and applying
injectivity of the real logarithm gives `2^q.den = b^q.num.toNat`.
The numerator is positive because both logarithms are positive. Parity
then contradicts the equality of natural powers.
-/
theorem irrational_logb_two_of_odd {b : ℕ} (hb : 1 < b) (hodd : Odd b) :
    Irrational (Real.logb (b : ℝ) 2) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  have hlogtwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  by_contra hirr
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hirr
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hqpos : (0 : ℝ) < q := by
    rw [← hq]
    exact div_pos hlogtwo hlogb
  have hnumpos : (0 : ℝ) < q.num := by
    have hmul : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) :=
      (eq_div_iff (ne_of_gt hden)).mp (Rat.cast_def q)
    rw [← hmul]
    exact mul_pos hqpos hden
  have hnumZ : 0 < q.num := by exact_mod_cast hnumpos
  have hnumCast : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnumZ)
  have hquot : Real.log (2 : ℝ) / Real.log (b : ℝ) =
      (q.num : ℝ) / (q.den : ℝ) := by
    simpa only [Real.logb, Rat.cast_def] using hq
  have hcross := (div_eq_div_iff (ne_of_gt hlogb) (ne_of_gt hden)).mp hquot
  have hlogs : (q.den : ℝ) * Real.log (2 : ℝ) =
      (q.num.toNat : ℝ) * Real.log (b : ℝ) := by
    rw [hnumCast]
    nlinarith [hcross]
  have hpowers : (2 : ℝ) ^ q.den = (b : ℝ) ^ q.num.toNat := by
    apply Real.log_injOn_pos (pow_pos (by norm_num : (0 : ℝ) < 2) q.den) (pow_pos hbpos q.num.toNat)
    simpa only [Real.log_pow] using hlogs
  have hpowersNat : 2 ^ q.den = b ^ q.num.toNat := by exact_mod_cast hpowers
  exact odd_pow_ne_two_pow hodd q.num.toNat q.den_nz hpowersNat.symm

/-- Odd prime bases are a special case of the elementary parity argument. -/
theorem irrational_logb_two_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Irrational (Real.logb (p : ℝ) 2) :=
  irrational_logb_two_of_odd hp.one_lt (hp.odd_of_ne_two hp2)

theorem irrational_log_three_two : Irrational (Real.logb 3 2) := by
  exact irrational_logb_two_of_odd (b := 3) (by norm_num) (by decide)

theorem irrational_log_five_two : Irrational (Real.logb 5 2) := by
  exact irrational_logb_two_of_odd (b := 5) (by norm_num) (by decide)

/-- The signed error in the source's logarithmic approximation. -/
noncomputable def logarithmicError (b c : ℝ) (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.logb b (1 + e n / (c * (2 : ℝ) ^ n))

/-- A concrete shrinking nonnegative envelope, defined even at early widths. -/
noncomputable def logarithmicEnvelope (b c : ℝ) (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  |logarithmicError b c e n|

theorem logarithmicEnvelope_nonneg (b c : ℝ) (e : ℕ → ℝ) (n : ℕ) :
    0 ≤ logarithmicEnvelope b c e n := abs_nonneg _

/-- Dividing a little-o error by a fixed positive leading coefficient
still tends to zero. -/
theorem tendsto_normalized_error {c : ℝ} {e : ℕ → ℝ}
    (he : Tendsto (fun n => e n / (2 : ℝ) ^ n) atTop (nhds 0)) :
    Tendsto (fun n => e n / (c * (2 : ℝ) ^ n)) atTop (nhds 0) := by
  have h := he.div_const c
  have hfun : (fun n => (e n / (2 : ℝ) ^ n) / c) =
      (fun n => e n / (c * (2 : ℝ) ^ n)) := by
    funext n
    rw [div_div, mul_comm ((2 : ℝ) ^ n) c]
  simpa only [hfun, zero_div] using h

/-- Continuity at `1` gives the actual `o(1)` logarithmic error.
No positivity hypothesis is required at the finitely many early indices. -/
theorem tendsto_logarithmicError {b c : ℝ} {e : ℕ → ℝ}
    (he : Tendsto (fun n => e n / (2 : ℝ) ^ n) atTop (nhds 0)) :
    Tendsto (logarithmicError b c e) atTop (nhds 0) := by
  have hnorm := tendsto_normalized_error (c := c) he
  have harg : Tendsto (fun n => 1 + e n / (c * (2 : ℝ) ^ n))
      atTop (nhds 1) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hnorm)
  have hlog := (Real.continuousAt_logb (b := b) (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp harg
  change Tendsto (fun n => Real.logb b (1 + e n / (c * (2 : ℝ) ^ n))) atTop (nhds 0)
  simpa only [Function.comp_def, Real.logb_one] using hlog

theorem tendsto_logarithmicEnvelope {b c : ℝ} {e : ℕ → ℝ}
    (he : Tendsto (fun n => e n / (2 : ℝ) ^ n) atTop (nhds 0)) :
    Tendsto (logarithmicEnvelope b c e) atTop (nhds 0) := by
  change Tendsto (fun n => |logarithmicError b c e n|) atTop (nhds 0)
  simpa only [abs_zero] using
    (tendsto_logarithmicError (b := b) (c := c) he).abs

/-- Positivity of the logarithm's argument is eventually derived.
The logarithmic convergence theorem above does not need this auxiliary fact. -/
theorem eventually_pos_logarithm_argument {c : ℝ} {e : ℕ → ℝ}
    (he : Tendsto (fun n => e n / (2 : ℝ) ^ n) atTop (nhds 0)) :
    ∀ᶠ n in atTop, 0 < 1 + e n / (c * (2 : ℝ) ^ n) := by
  have hnorm := tendsto_normalized_error (c := c) he
  have hsmall : ∀ᶠ n in atTop, (-1 : ℝ) < e n / (c * (2 : ℝ) ^ n) :=
    hnorm.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  filter_upwards [hsmall] with n hn
  linarith

/-- Exact logarithmic approximation, derived from the dimension equation.

At an occurrence the logarithm's argument is the positive quotient
`b^a / (c*2^n)`, even before the eventual positivity threshold.
-/
theorem logarithmic_identity_of_power {b c x : ℝ} (hb : 1 < b) (hc : 0 < c)
    (n a : ℕ) (hpower : b ^ a = c * (2 : ℝ) ^ n + x) :
    (a : ℝ) - (n : ℝ) * Real.logb b 2 - Real.logb b c =
      Real.logb b (1 + x / (c * (2 : ℝ) ^ n)) := by
  have hb0 : b ≠ 0 := ne_of_gt (lt_trans (by norm_num) hb)
  have htwo : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hden : c * (2 : ℝ) ^ n ≠ 0 := mul_ne_zero (ne_of_gt hc) htwo
  have harg : 1 + x / (c * (2 : ℝ) ^ n) = b ^ a / (c * (2 : ℝ) ^ n) := by
    calc
      1 + x / (c * (2 : ℝ) ^ n) =
          (c * (2 : ℝ) ^ n) / (c * (2 : ℝ) ^ n) + x / (c * (2 : ℝ) ^ n) := by
            rw [div_self hden]
      _ = (c * (2 : ℝ) ^ n + x) / (c * (2 : ℝ) ^ n) := (add_div _ _ _).symm
      _ = b ^ a / (c * (2 : ℝ) ^ n) := by rw [hpower]
  rw [harg, Real.logb_div (pow_ne_zero a hb0) hden,
    Real.logb_pow, Real.logb_self_eq_one hb, mul_one,
    Real.logb_mul (ne_of_gt hc) htwo, Real.logb_pow]
  ring

/-- An exact power occurrence forces the required nearest-integer bound. -/
theorem integerDistance_le_logarithmicEnvelope_of_power
    {b c : ℝ} {e : ℕ → ℝ} (hb : 1 < b) (hc : 0 < c)
    {n a : ℕ} (hpower : b ^ a = c * (2 : ℝ) ^ n + e n) :
    integerDistance ((n : ℝ) * Real.logb b 2 + Real.logb b c) ≤
      logarithmicEnvelope b c e n := by
  have hid := logarithmic_identity_of_power hb hc n a hpower
  calc
    integerDistance ((n : ℝ) * Real.logb b 2 + Real.logb b c) ≤
        |((n : ℝ) * Real.logb b 2 + Real.logb b c) - ((a : ℤ) : ℝ)| :=
          integerDistance_le_abs_sub_int _ (a : ℤ)
    _ = |(a : ℝ) - (n : ℝ) * Real.logb b 2 - Real.logb b c| := by
      simp only [Int.cast_natCast]
      rw [show (n : ℝ) * Real.logb b 2 + Real.logb b c - (a : ℝ) =
        -((a : ℝ) - (n : ℝ) * Real.logb b 2 - Real.logb b c) by ring, abs_neg]
    _ = logarithmicEnvelope b c e n := by rw [hid]; rfl

/-- Subsets preserve the actual counting-ratio density-zero limit. -/
theorem densityZero_of_subset {E F : Set ℕ} (hF : HasNaturalDensityZero F)
    (hsub : E ⊆ F) : HasNaturalDensityZero E := by
  apply SparseDensityLimits.hasNaturalDensityZero_iff.mpr
  intro ε hε
  obtain ⟨T, hT⟩ := SparseDensityLimits.hasNaturalDensityZero_iff.mp hF ε hε
  refine ⟨T, ?_⟩
  intro N hN
  have hcount : countBelow E N ≤ countBelow F N := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hnN, hnE⟩ := mem_prefix.mp hn
    exact mem_prefix.mpr ⟨hnN, hsub hnE⟩
  have hcountR : (countBelow E N : ℝ) ≤ (countBelow F N : ℝ) := by exact_mod_cast hcount
  exact hcountR.trans_lt (hT N hN)

/-- Retain, rather than silently discard, the possible width-zero occurrence. -/
theorem densityZero_singleton_zero : HasNaturalDensityZero ({0} : Set ℕ) := by
  apply SparseDensityLimits.hasNaturalDensityZero_of_separatedAfter
  intro d hd
  refine ⟨1, ?_⟩
  intro x y hx hy hxT hyT hxy
  have hxzero : x = 0 := Set.mem_singleton_iff.mp hx
  omega

/-- Transfer the concrete sparse-rotation theorem to a set bounded by that
rotation at all positive widths. Its true progression preimages retain `s=0`. -/
theorem sparse_of_rotation_bound {E : Set ℕ} {θ β : ℝ} {δ : ℕ → ℝ}
    (hθ : Irrational θ) (hδnonneg : ∀ n, 0 ≤ δ n)
    (hδ : Tendsto δ atTop (nhds 0))
    (hbound : ∀ n, 1 ≤ n → n ∈ E → integerDistance ((n : ℝ) * θ + β) ≤ δ n) :
    HasNaturalDensityZero E ∧
      ∀ r h : ℕ, 0 < h → HasNaturalDensityZero ((fun s : ℕ => r + h * s) ⁻¹' E) := by
  obtain ⟨hzero, hprogression⟩ := sparse_rotation (β := β) hθ (fun n _ => hδnonneg n) hδ
  have transfer : ∀ F G : Set ℕ, HasNaturalDensityZero G →
      (∀ n, 1 ≤ n → n ∈ F → n ∈ G) → HasNaturalDensityZero F := by
    intro F G hG hFG
    apply densityZero_of_subset (SparseDensityLimits.hasNaturalDensityZero_union
      densityZero_singleton_zero hG)
    intro n hn
    by_cases hnzero : n = 0
    · exact Or.inl (Set.mem_singleton_iff.mpr hnzero)
    · exact Or.inr (hFG n (by omega) hn)
  constructor
  · apply transfer E (exceptionalSet θ β δ) hzero
    intro n hn hmem
    exact ⟨hn, hbound n hn hmem⟩
  · intro r h hh
    apply transfer ((fun s : ℕ => r + h * s) ⁻¹' E)
      (progressionExceptionalSet θ β δ r h) (hprogression r h hh)
    intro s hs hmem
    have hn : 1 ≤ r + h * s := by
      have hm := Nat.mul_le_mul_right s (show 1 ≤ h by omega)
      simp only [one_mul] at hm
      omega
    exact ⟨hn, hbound (r + h * s) hn hmem⟩

/-- All natural widths with an odd-base power dimension, including width zero. -/
def powerOccurrenceSet (b : ℕ) (d : ℕ → ℝ) : Set ℕ :=
  {n | ∃ a : ℕ, d n = (b : ℝ) ^ a}

/-- Odd-base power occurrences have natural and relative progression density zero.
The only asymptotic premise is exactly `e_n / 2^n → 0`.
-/
theorem sparse_power_occurrences {b : ℕ} (hb : 1 < b) (hodd : Odd b)
    {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ n, d n = c * (2 : ℝ) ^ n + e n)
    (he : Tendsto (fun n => e n / (2 : ℝ) ^ n) atTop (nhds 0)) :
    HasNaturalDensityZero (powerOccurrenceSet b d) ∧
      ∀ r h : ℕ, 0 < h →
        HasNaturalDensityZero ((fun s : ℕ => r + h * s) ⁻¹' powerOccurrenceSet b d) := by
  apply sparse_of_rotation_bound (θ := Real.logb (b : ℝ) 2)
    (β := Real.logb (b : ℝ) c) (δ := logarithmicEnvelope (b : ℝ) c e)
    (irrational_logb_two_of_odd hb hodd)
    (logarithmicEnvelope_nonneg _ _ _) (tendsto_logarithmicEnvelope he)
  intro n hn hmem
  obtain ⟨a, ha⟩ := hmem
  apply integerDistance_le_logarithmicEnvelope_of_power (by exact_mod_cast hb) hc
  exact ha.symm.trans (hd n)

/-- Once an independent arithmetic argument supplies a finite list of odd
bases, the union of their power occurrences is sparse. No prime-list bound
or classification statement is assumed or proved here. -/
theorem sparse_finite_odd_power_occurrences (J : Finset ℕ)
    (hJ : ∀ b ∈ J, 1 < b ∧ Odd b) {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ n, d n = c * (2 : ℝ) ^ n + e n)
    (he : Tendsto (fun n => e n / (2 : ℝ) ^ n) atTop (nhds 0)) :
    HasNaturalDensityZero (finiteUnion J (fun b => powerOccurrenceSet b d)) ∧
      ∀ r h : ℕ, 0 < h → HasNaturalDensityZero
        ((fun s : ℕ => r + h * s) ⁻¹' finiteUnion J (fun b => powerOccurrenceSet b d)) := by
  constructor
  · apply SparseDensityLimits.hasNaturalDensityZero_finiteUnion
    intro b hb
    exact (sparse_power_occurrences (hJ b hb).1 (hJ b hb).2 hc hd he).1
  · intro r h hh
    have hpreimage :
        ((fun s : ℕ => r + h * s) ⁻¹' finiteUnion J (fun b => powerOccurrenceSet b d)) =
          finiteUnion J (fun b => (fun s : ℕ => r + h * s) ⁻¹' powerOccurrenceSet b d) := by
      ext s
      rfl
    rw [hpreimage]
    apply SparseDensityLimits.hasNaturalDensityZero_finiteUnion
    intro b hb
    exact (sparse_power_occurrences (hJ b hb).1 (hJ b hb).2 hc hd he).2 r h hh

/-- Subtracting a fixed constant and multiplying the little-o error by two
preserves the dyadic little-o condition. The constant is arbitrary. -/
theorem tendsto_shifted_error {e : ℕ → ℝ}
    (he : Tendsto (fun n => e n / (2 : ℝ) ^ n) atTop (nhds 0)) (η : ℝ) :
    Tendsto (fun n => (2 * e n - η) / (2 : ℝ) ^ n) atTop (nhds 0) := by
  have hdecay : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (nhds 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  have hlin : Tendsto (fun n => 2 * (e n / (2 : ℝ) ^ n) - η * ((2 : ℝ) ^ n)⁻¹)
      atTop (nhds (2 * 0 - η * 0)) :=
    (tendsto_const_nhds.mul he).sub (tendsto_const_nhds.mul hdecay)
  have hfun : (fun n => (2 * e n - η) / (2 : ℝ) ^ n) =
      (fun n => 2 * (e n / (2 : ℝ) ^ n) - η * ((2 : ℝ) ^ n)⁻¹) := by
    funext n
    ring
  rw [hfun]
  simpa only [mul_zero, sub_zero] using hlin

/-- The source's second displayed logarithmic identity, proved directly by
reduction to the power identity at leading coefficient `2*c`. -/
theorem logarithmic_identity_of_half_power {b c x η : ℝ}
    (hb : 1 < b) (hc : 0 < c) (n a : ℕ)
    (hhalf : (b ^ a + η) / 2 = c * (2 : ℝ) ^ n + x) :
    (a : ℝ) - (n : ℝ) * Real.logb b 2 - Real.logb b (2 * c) =
      Real.logb b (1 + (2 * x - η) / ((2 * c) * (2 : ℝ) ^ n)) := by
  apply logarithmic_identity_of_power hb (by positivity) n a
  nlinarith [hhalf]

/-- Fixed-offset half-power dimensions; in particular `η=-1` or `η=1`. -/
def halfPowerOccurrenceSet (b : ℕ) (η : ℝ) (d : ℕ → ℝ) : Set ℕ :=
  {n | ∃ a : ℕ, d n = ((b : ℝ) ^ a + η) / 2}

/-- The half-power conclusion actually holds for any fixed real offset.
It therefore covers both signs in the source without an extra assumption.
-/
theorem sparse_half_power_occurrences {b : ℕ} (hb : 1 < b) (hodd : Odd b)
    {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ n, d n = c * (2 : ℝ) ^ n + e n)
    (he : Tendsto (fun n => e n / (2 : ℝ) ^ n) atTop (nhds 0)) (η : ℝ) :
    HasNaturalDensityZero (halfPowerOccurrenceSet b η d) ∧
      ∀ r h : ℕ, 0 < h → HasNaturalDensityZero
        ((fun s : ℕ => r + h * s) ⁻¹' halfPowerOccurrenceSet b η d) := by
  apply sparse_of_rotation_bound (θ := Real.logb (b : ℝ) 2)
    (β := Real.logb (b : ℝ) (2 * c))
    (δ := logarithmicEnvelope (b : ℝ) (2 * c) (fun n => 2 * e n - η))
    (irrational_logb_two_of_odd hb hodd)
    (logarithmicEnvelope_nonneg _ _ _)
    (tendsto_logarithmicEnvelope (tendsto_shifted_error he η))
  intro n hn hmem
  obtain ⟨a, ha⟩ := hmem
  apply integerDistance_le_logarithmicEnvelope_of_power
    (by exact_mod_cast hb) (by positivity)
  have hhalf : ((b : ℝ) ^ a + η) / 2 = c * (2 : ℝ) ^ n + e n :=
    ha.symm.trans (hd n)
  nlinarith [hhalf]

/-- Both signs may occur at different widths; their union is still sparse. -/
def signedHalfPowerOccurrenceSet (b : ℕ) (d : ℕ → ℝ) : Set ℕ :=
  halfPowerOccurrenceSet b (-1) d ∪ halfPowerOccurrenceSet b 1 d

theorem sparse_signed_half_power_occurrences {b : ℕ}
    (hb : 1 < b) (hodd : Odd b) {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ n, d n = c * (2 : ℝ) ^ n + e n)
    (he : Tendsto (fun n => e n / (2 : ℝ) ^ n) atTop (nhds 0)) :
    HasNaturalDensityZero (signedHalfPowerOccurrenceSet b d) ∧
      ∀ r h : ℕ, 0 < h → HasNaturalDensityZero
        ((fun s : ℕ => r + h * s) ⁻¹' signedHalfPowerOccurrenceSet b d) := by
  obtain ⟨hminus, hminusProg⟩ := sparse_half_power_occurrences hb hodd hc hd he (-1)
  obtain ⟨hplus, hplusProg⟩ := sparse_half_power_occurrences hb hodd hc hd he 1
  constructor
  · exact SparseDensityLimits.hasNaturalDensityZero_union hminus hplus
  · intro r h hh
    simpa only [signedHalfPowerOccurrenceSet, Set.preimage_union] using
      SparseDensityLimits.hasNaturalDensityZero_union (hminusProg r h hh) (hplusProg r h hh)

/-- The two odd Weil bases in the source, with both possible signs. -/
theorem sparse_weil_three_five {c : ℝ} (hc : 0 < c) {d e : ℕ → ℝ}
    (hd : ∀ n, d n = c * (2 : ℝ) ^ n + e n)
    (he : Tendsto (fun n => e n / (2 : ℝ) ^ n) atTop (nhds 0)) :
    HasNaturalDensityZero (signedHalfPowerOccurrenceSet 3 d ∪ signedHalfPowerOccurrenceSet 5 d) ∧
      ∀ r h : ℕ, 0 < h → HasNaturalDensityZero
        ((fun s : ℕ => r + h * s) ⁻¹'
          (signedHalfPowerOccurrenceSet 3 d ∪ signedHalfPowerOccurrenceSet 5 d)) := by
  obtain ⟨hthree, hthreeProg⟩ := sparse_signed_half_power_occurrences
    (b := 3) (by norm_num) (by decide) hc hd he
  obtain ⟨hfive, hfiveProg⟩ := sparse_signed_half_power_occurrences
    (b := 5) (by norm_num) (by decide) hc hd he
  constructor
  · exact SparseDensityLimits.hasNaturalDensityZero_union hthree hfive
  · intro r h hh
    simpa only [Set.preimage_union] using
      SparseDensityLimits.hasNaturalDensityZero_union (hthreeProg r h hh) (hfiveProg r h hh)

end OddBaseSparseDimensions
end AdditiveDichotomyRebuild
