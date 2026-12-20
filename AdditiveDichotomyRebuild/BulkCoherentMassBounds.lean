import AdditiveDichotomyRebuild.CoherentSphereResolution
import AdditiveDichotomyRebuild.CoherentDimensionBounds

/-!
# Actual coherent mass decay in bulk neighborhoods

The sphere measure and exact symmetric-power dimension are the definitions
used in coherent localization. These results integrate a pointwise overlap
bound and prove decay along arbitrary cofinal widths. They do not assert
that an arbitrary commutant satisfies the pointwise hypothesis.
-/
namespace AdditiveDichotomyRebuild.BulkCoherentMassBounds

open MeasureTheory Filter Set
open scoped Topology
open CoherentExcitationDecay CoherentSphereResolution CoherentDimensionBounds
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- The actual binomial symmetric dimension cannot defeat geometric decay. -/
theorem symmetricDimension_mul_pow_tendsto_zero (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => (symmetricDimension (α := α) n : ℝ) * q ^ n)
      atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one (Fintype.card α - 1) hq hq1).const_mul
    ((2 : ℝ) ^ (Fintype.card α - 1))
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ (by simpa using ht)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [symmetricDimension_eq]
  simpa only [coherentDimension, mul_assoc] using
    mul_le_mul_of_nonneg_right
      (coherentDimension_le_two_mul (Fintype.card α - 1) n hn) (pow_nonneg hq n)

/-- Pointwise overlap control gives the actual coherent mass bound on any
measurable region. Neither symmetry nor unit normalization of x is needed. -/
theorem coherentMeasure_real_le (n : ℕ) (x : TensorHilbert n α)
    (S : Set (ComplexSphere α)) (hS : MeasurableSet S) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ S, ‖inner ℂ (coherentTensor n z.val) x‖ ^ 2 ≤ C) :
    (coherentMeasure n x).real S ≤ (symmetricDimension (α := α) n : ℝ) * C := by
  rw [coherentMeasure_real_apply n x S hS]
  exact mul_le_mul_of_nonneg_left
    (cap_integral_le (sigma α) S hS hC (fun _ => sq_nonneg _) hbound) (Nat.cast_nonneg _)

/-- Uniform geometric pointwise decay forces actual mass to vanish, even
when tensors exist only at the cofinal physical widths w(k). -/
theorem coherentMass_tendsto_zero_of_geometric_bound
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (x : ∀ k, TensorHilbert (w k) α)
    (S : Set (ComplexSphere α)) (hS : MeasurableSet S)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ᶠ k in atTop, ∀ z ∈ S,
      ‖inner ℂ (coherentTensor (w k) z.val) (x k)‖ ^ 2 ≤ q ^ (w k)) :
    Tendsto (fun k => (coherentMeasure (w k) (x k)).real S) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun k => measureReal_nonneg)) _
    ((symmetricDimension_mul_pow_tendsto_zero (α := α) q hq hq1).comp hw)
  filter_upwards [hbound] with k hk
  exact coherentMeasure_real_le (w k) (x k) S hS _ (pow_nonneg hq _) hk

/-- Division by an exponentially growing invariant-subspace dimension
produces a geometric ratio strictly below one. -/
theorem dimension_overlap_le_ratio_pow (n : ℕ) (b c d : ℝ)
    (hb : 0 < b) (hc : 0 ≤ c) (hd : b ^ n ≤ d) :
    (1 / d) * c ^ n ≤ (c / b) ^ n := by
  have hbn : 0 < b ^ n := pow_pos hb n
  calc
    (1 / d) * c ^ n ≤ (1 / b ^ n) * c ^ n :=
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hbn hd) (pow_nonneg hc n)
    _ = (c / b) ^ n := by rw [div_pow]; ring

/-- Actual mass vanishes from the source's dimension and overlap bounds.
The dimension lower bound and the overlap bound need hold only eventually. -/
theorem coherentMass_tendsto_zero_of_dimension_bound
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (x : ∀ k, TensorHilbert (w k) α)
    (S : Set (ComplexSphere α)) (hS : MeasurableSet S)
    (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (hcb : c < b) (d : ℕ → ℝ)
    (hd : ∀ᶠ k in atTop, b ^ (w k) ≤ d k)
    (hbound : ∀ᶠ k in atTop, ∀ z ∈ S,
      ‖inner ℂ (coherentTensor (w k) z.val) (x k)‖ ^ 2 ≤ (1 / d k) * c ^ (w k)) :
    Tendsto (fun k => (coherentMeasure (w k) (x k)).real S) atTop (𝓝 0) := by
  apply coherentMass_tendsto_zero_of_geometric_bound w hw x S hS (c / b)
    (div_nonneg hc hb.le) ((div_lt_one hb).mpr hcb)
  filter_upwards [hd, hbound] with k hdk hk z hz
  exact (hk z hz).trans (dimension_overlap_le_ratio_pow (w k) b c (d k) hb hc hdk)

/-- The exponential dimension law from `analytic:bulk`, with the actual
Schmidt-neighborhood factor and no restriction to all integer widths. -/
theorem coherentMass_tendsto_zero_of_exponential_dimension
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (x : ∀ k, TensorHilbert (w k) α)
    (S : Set (ComplexSphere α)) (hS : MeasurableSet S)
    (κ η : ℝ) (hη : 1 + 2 * Real.sqrt η < Real.exp κ) (d : ℕ → ℝ)
    (hd : ∀ᶠ k in atTop, Real.exp (κ * (w k : ℝ)) ≤ d k)
    (hbound : ∀ᶠ k in atTop, ∀ z ∈ S,
      ‖inner ℂ (coherentTensor (w k) z.val) (x k)‖ ^ 2 ≤
        (1 / d k) * (1 + 2 * Real.sqrt η) ^ (w k)) :
    Tendsto (fun k => (coherentMeasure (w k) (x k)).real S) atTop (𝓝 0) := by
  apply coherentMass_tendsto_zero_of_dimension_bound w hw x S hS
    (Real.exp κ) (1 + 2 * Real.sqrt η) (Real.exp_pos κ) (by positivity) hη d _ hbound
  simpa only [mul_comm κ, Real.exp_nat_mul] using hd

/-- An explicit fixed positive Schmidt threshold for any exponential base
b > 1. The choice is independent of width and of the particular tensor. -/
theorem exists_positive_schmidt_threshold (b : ℝ) (hb : 1 < b) :
    ∃ η : ℝ, 0 < η ∧ 1 + 2 * Real.sqrt η < b := by
  refine ⟨((b - 1) / 4) ^ 2, sq_pos_of_pos (by linarith), ?_⟩
  rw [Real.sqrt_sq (by linarith : 0 ≤ (b - 1) / 4)]
  linarith

/-- The requested dyadic growth law is exactly a fixed-base natural power. -/
theorem dyadic_growth_eq (ε : ℝ) (n : ℕ) :
    (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) = ((2 : ℝ) ^ (1 - ε)) ^ n :=
  Real.rpow_mul_natCast (by norm_num) (1 - ε) n

theorem exists_positive_dyadic_schmidt_threshold (ε : ℝ) (hε : ε < 1) :
    ∃ η : ℝ, 0 < η ∧ 1 + 2 * Real.sqrt η < (2 : ℝ) ^ (1 - ε) :=
  exists_positive_schmidt_threshold _ (Real.one_lt_rpow (by norm_num) (by linarith))

/-- Literal dyadic dimension hypothesis d_k ≥ 2^((1-ε)w_k), exact coherent
measure, exact D_n, and an arbitrary cofinal width sequence. -/
theorem coherentMass_tendsto_zero_of_dyadic_dimension
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (x : ∀ k, TensorHilbert (w k) α)
    (S : Set (ComplexSphere α)) (hS : MeasurableSet S)
    (ε η : ℝ) (hη : 1 + 2 * Real.sqrt η < (2 : ℝ) ^ (1 - ε)) (d : ℕ → ℝ)
    (hd : ∀ᶠ k in atTop, (2 : ℝ) ^ ((1 - ε) * (w k : ℝ)) ≤ d k)
    (hbound : ∀ᶠ k in atTop, ∀ z ∈ S,
      ‖inner ℂ (coherentTensor (w k) z.val) (x k)‖ ^ 2 ≤
        (1 / d k) * (1 + 2 * Real.sqrt η) ^ (w k)) :
    Tendsto (fun k => (coherentMeasure (w k) (x k)).real S) atTop (𝓝 0) := by
  apply coherentMass_tendsto_zero_of_dimension_bound w hw x S hS
    ((2 : ℝ) ^ (1 - ε)) (1 + 2 * Real.sqrt η) (by positivity) (by positivity) hη d _ hbound
  simpa only [dyadic_growth_eq] using hd

end
end AdditiveDichotomyRebuild.BulkCoherentMassBounds
