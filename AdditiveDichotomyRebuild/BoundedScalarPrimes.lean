import AdditiveDichotomyRebuild.ScalarRestrictionBridge

/-!
# A uniform finite set of scalar primes for large constituents

For a finite matrix group over a number field of degree `D`, consider
an invariant subspace of relative dimension at least `c / 2` with `c > 0`.
If two restricted elements have a nontrivial scalar commutator and the
first has scalar `p`-th power for a prime `p`, then the commutator scalar
is a primitive `p`-th root of unity and `p - 1 ≤ 2D / c`. A positive
limiting dimension ratio supplies a uniform rational choice of `c`
for all sufficiently large widths.
-/

namespace AdditiveDichotomyRebuild.BoundedScalarPrimes

open ScalarRestrictionBridge PerfectProjectiveCentralizer FormConventionBridge
open Filter
open scoped Topology

/-- A positive real limiting proportion supplies a positive rational
constant that can be used uniformly in the original-field arithmetic. -/
theorem exists_rational_eventual_dimension_ratio (d : ℕ → ℕ) {c : ℝ}
    (hc : 0 < c)
    (hlim : Tendsto (fun n => (d n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 c)) :
    ∃ q : ℚ, 0 < q ∧
      ∀ᶠ n in atTop, (q / 2) * (2 : ℚ) ^ n ≤ (d n : ℚ) := by
  obtain ⟨q, hq0, hqc⟩ := exists_rat_btwn hc
  have hq : 0 < q := by exact_mod_cast hq0
  have hhalf : (q : ℝ) / 2 < c := by linarith
  have he := (tendsto_order.1 hlim).1 ((q : ℝ) / 2) hhalf
  refine ⟨q, hq, ?_⟩
  filter_upwards [he] with n hn
  have hpow : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hmul : ((q : ℝ) / 2) * (2 : ℝ) ^ n < (d n : ℝ) :=
    (lt_div_iff₀ hpow).mp hn
  exact_mod_cast hmul.le

/-- The displayed near-dyadic dimension equation gives the ratio limit.
An arbitrary finite initial segment need not satisfy the equation. -/
theorem dimension_ratio_tendsto_of_error (d : ℕ → ℕ) (e : ℕ → ℝ) (c : ℝ)
    (hform : ∀ᶠ n in atTop, (d n : ℝ) = c * (2 : ℝ) ^ n + e n)
    (herr : Tendsto (fun n => e n / (2 : ℝ) ^ n) atTop (𝓝 0)) :
    Tendsto (fun n => (d n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 c) := by
  have hsum : Tendsto (fun n => c + e n / (2 : ℝ) ^ n) atTop (𝓝 c) := by
    simpa only [add_zero] using tendsto_const_nhds.add herr
  apply hsum.congr'
  filter_upwards [hform] with n hn
  rw [hn]
  have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hpow]

/-- A constituent occupying at least c/2 of its ambient dimension makes
the source field bound uniform in that dimension. -/
theorem prime_bound_of_dimension_ratio {p : ℕ} {D N d c : ℚ}
    (hp : 1 ≤ p) (hN : 0 < N) (hd : 0 < d) (hc : 0 < c)
    (hlarge : (c / 2) * N ≤ d)
    (hscalar : (p : ℚ) - 1 ≤ D * N / d) :
    (p : ℚ) - 1 ≤ 2 * D / c := by
  have hpq : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hnonneg : 0 ≤ (p : ℚ) - 1 := by linarith
  have hmul : ((p : ℚ) - 1) * ((c / 2) * N) ≤ ((p : ℚ) - 1) * d :=
    mul_le_mul_of_nonneg_left hlarge hnonneg
  have hbound : ((p : ℚ) - 1) * d ≤ D * N := (le_div_iff₀ hd).mp hscalar
  have hcancel : ((p : ℚ) - 1) * (c / 2) ≤ D := by
    nlinarith
  apply (le_div_iff₀ hc).mpr
  nlinarith

/-- The concrete source representation supplies the scalar inequality and
primitivity. The same original number field F appears in the final bound. -/
theorem prime_bound_of_large_actual_constituent
    {F ι : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [IsScalarTower ℚ F ℂ] [FiniteDimensional ℚ F]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) [Finite Δ]
    (W : Submodule ℂ (ι → ℂ)) (hW : IsInvariant Δ W)
    (a b : Δ) (z : ℂˣ) {p : ℕ} (hp : p.Prime)
    (hd : 0 < Module.finrank ℂ W) {c : ℚ} (hc : 0 < c)
    (hlarge : (c / 2) * (Fintype.card ι : ℚ) ≤ (Module.finrank ℂ W : ℚ))
    (hcomm : groupCommutator (finiteBasisRepresentation Δ W hW a)
      (finiteBasisRepresentation Δ W hW b) = scalarMatrixUnit z)
    (hne : groupCommutator (finiteBasisRepresentation Δ W hW a)
      (finiteBasisRepresentation Δ W hW b) ≠ 1)
    (hpcentral : ∃ s : ℂˣ, (finiteBasisRepresentation Δ W hW a) ^ p =
      scalarMatrixUnit s) :
    IsPrimitiveRoot (z : ℂ) p ∧
      (p : ℚ) - 1 ≤ 2 * (Module.finrank ℚ F : ℚ) / c := by
  obtain ⟨hroot, hbound⟩ := scalar_prime_bound_of_finiteBasis_commutator
    Δ W hW a b z hp hd hcomm hne hpcentral
  refine ⟨hroot, prime_bound_of_dimension_ratio hp.one_lt.le ?_ ?_ hc hlarge hbound⟩
  · exact_mod_cast Fintype.card_pos
  · exact_mod_cast hd

/-- A fixed rational bound yields a genuinely finite candidate set. This
does not assert that only finitely many widths realize those primes. -/
theorem finite_primes_below_bound (B : ℚ) :
    {p : ℕ | p.Prime ∧ (p : ℚ) - 1 ≤ B}.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_gt (B + 1)
  apply (Finset.finite_toSet (Finset.range M)).subset
  intro p hp
  have hlt : (p : ℚ) < (M : ℚ) := by linarith [hp.2]
  have hpM : p < M := by exact_mod_cast hlt
  exact Finset.mem_range.mpr hpM

theorem finite_scalar_prime_candidates (D c : ℚ) :
    {p : ℕ | p.Prime ∧ (p : ℚ) - 1 ≤ 2 * D / c}.Finite :=
  finite_primes_below_bound (2 * D / c)

end AdditiveDichotomyRebuild.BoundedScalarPrimes
