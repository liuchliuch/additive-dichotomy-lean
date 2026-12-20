import AdditiveDichotomyRebuild.Reconstruction.AlgebraicDesignatedTable
import AdditiveDichotomyRebuild.Reconstruction.MonomialPrecisionExponent

/-!
Executable rational products from one fixed, certified algebraic coordinate
table. The safety margin is rational, so neither complex norms nor real-floor
operations occur in the algorithm. Theorems connect the actual output to the
designated coordinates and give a deterministic probability error bound.

The table's semantic identification and acceptance are fixed preprocessing
obligations. This file does not assert a polynomial-time machine certificate,
construct an algebraic frame, or implement the mixture sampler.
-/
namespace AdditiveDichotomyReconstruction.AlgebraicProductAlgorithm

open AdditiveDichotomyReconstruction.AlgebraicComplexCoordinates
open AdditiveDichotomyReconstruction.AlgebraicDesignatedTable
open AdditiveDichotomyReconstruction.MonomialProductPrecision

/-- Exact rational arithmetic on two real coordinates. -/
def multiply (a b : ℚ × ℚ) : ℚ × ℚ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def product : List (ℚ × ℚ) → ℚ × ℚ
  | [] => (1, 0)
  | a :: as => multiply a (product as)

def probability (q : ℚ × ℚ) : ℚ := q.1 ^ 2 + q.2 ^ 2

theorem value_multiply (a b : ℚ × ℚ) :
    value (multiply a b) = value a * value b := by
  apply Complex.ext <;> simp [value, multiply] <;> ring

theorem value_product (qs : List (ℚ × ℚ)) :
    value (product qs) = (qs.map value).prod := by
  induction qs with
  | nil => simp [product, value]
  | cons q qs ih => simp [product, value_multiply, ih]

theorem probability_cast (q : ℚ × ℚ) :
    (probability q : ℝ) = ‖value q‖ ^ 2 := by
  rw [Complex.sq_norm]
  simp [probability, value, Complex.normSq_apply, pow_two]

/-- The same rational margin works for every entry of the fixed table. -/
def margin {ι : Type*} [Fintype ι] (codes : ι → ComplexCode) (n : ℕ) : ℚ :=
  widthBudget codes / (2 * 2 ^ n)

theorem margin_nonneg {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (n : ℕ) : 0 ≤ margin codes n := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  · positivity

/-- No square root, norm test, or comparison of arbitrary reals is evaluated. -/
def safeApprox {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (n : ℕ) (i : ι) : ℚ × ℚ :=
  let q := approximateTable codes n i
  (q.1 / (1 + margin codes n), q.2 / (1 + margin codes n))

theorem value_safeApprox {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (n : ℕ) (i : ι) :
    value (safeApprox codes n i) =
      diskShrink (margin codes n : ℝ) (value (approximateTable codes n i)) := by
  apply Complex.ext <;>
    simp [safeApprox, value, diskShrink, div_eq_mul_inv, mul_comm]

theorem safeApprox_properties {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (coordinates : ι → ℂ)
    (hc : acceptsTable codes = true)
    (hidentity : ∀ i, Describes (codes i) (coordinates i))
    (hdisk : ∀ i, ‖coordinates i‖ ≤ 1) (n : ℕ) (i : ι) :
    ‖value (safeApprox codes n i)‖ ≤ 1 ∧
      ‖coordinates i - value (safeApprox codes n i)‖ ≤ 2 * (margin codes n : ℝ) := by
  have hδ : (0 : ℝ) ≤ margin codes n := by
    exact_mod_cast margin_nonneg codes n
  have he : ‖coordinates i - value (approximateTable codes n i)‖ ≤
      (margin codes n : ℝ) := by
    rw [norm_sub_rev]
    simpa [margin] using fixed_table_error codes coordinates hc hidentity n i
  rw [value_safeApprox]
  exact ⟨diskShrink_norm_le_one _ _ _ hδ (hdisk i) he,
    diskShrink_error _ _ _ hδ (hdisk i) he⟩

/-- The actual executable output uses the same table at every occurrence. -/
def approximateProduct {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (n : ℕ) (indices : List ι) : ℚ × ℚ :=
  product (indices.map (safeApprox codes n))

def approximateProbability {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (n : ℕ) (indices : List ι) : ℚ :=
  probability (approximateProduct codes n indices)

private noncomputable def paired {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (coordinates : ι → ℂ)
    (n : ℕ) (indices : List ι) : List (ℂ × ℂ) :=
  indices.map fun i => (coordinates i, value (safeApprox codes n i))

private theorem paired_left {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (coordinates : ι → ℂ)
    (n : ℕ) (indices : List ι) :
    productLeft (paired codes coordinates n indices) = (indices.map coordinates).prod := by
  induction indices with
  | nil => rfl
  | cons i is ih => simpa [paired, productLeft] using congrArg (coordinates i * ·) ih

private theorem paired_right {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (coordinates : ι → ℂ)
    (n : ℕ) (indices : List ι) :
    productRight (paired codes coordinates n indices) =
      value (approximateProduct codes n indices) := by
  rw [approximateProduct, value_product, List.map_map]
  induction indices with
  | nil => rfl
  | cons i is ih =>
      simpa [paired, productRight] using
        congrArg (value (safeApprox codes n i) * ·) ih

/-- Empty products and repeated indices are both included. -/
theorem approximateProduct_error {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (coordinates : ι → ℂ)
    (hc : acceptsTable codes = true)
    (hidentity : ∀ i, Describes (codes i) (coordinates i))
    (hdisk : ∀ i, ‖coordinates i‖ ≤ 1) (n : ℕ) (indices : List ι) :
    ‖(indices.map coordinates).prod - value (approximateProduct codes n indices)‖ ≤
      2 * (indices.length : ℝ) * (margin codes n : ℝ) := by
  have hd : InUnitDisk (paired codes coordinates n indices) := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨hdisk i, (safeApprox_properties codes coordinates hc hidentity hdisk n i).1⟩
  have he := errorBudget_le_length_mul (paired codes coordinates n indices)
    (2 * (margin codes n : ℝ)) (by
      intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact (safeApprox_properties codes coordinates hc hidentity hdisk n i).2)
  have hb := (product_error _ hd).trans he
  rw [paired_left, paired_right] at hb
  simpa [paired, mul_assoc, mul_left_comm, mul_comm] using hb

theorem approximateProbability_error {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (coordinates : ι → ℂ)
    (hc : acceptsTable codes = true)
    (hidentity : ∀ i, Describes (codes i) (coordinates i))
    (hdisk : ∀ i, ‖coordinates i‖ ≤ 1) (n : ℕ) (indices : List ι) :
    |‖(indices.map coordinates).prod‖ ^ 2 -
      (approximateProbability codes n indices : ℝ)| ≤
      4 * (indices.length : ℝ) * (margin codes n : ℝ) := by
  have hd : InUnitDisk (paired codes coordinates n indices) := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨hdisk i, (safeApprox_properties codes coordinates hc hidentity hdisk n i).1⟩
  have he := errorBudget_le_length_mul (paired codes coordinates n indices)
    (2 * (margin codes n : ℝ)) (by
      intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact (safeApprox_properties codes coordinates hc hidentity hdisk n i).2)
  have hb := (probability_error _ hd).trans (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2))
  rw [paired_left, paired_right] at hb
  simp only [paired, List.length_map] at hb
  rw [approximateProbability, probability_cast]
  convert hb using 1 <;> ring

/-- The output already lies in the probability interval: no real clipping
procedure needs to be called by a consumer of this rational algorithm. -/
theorem approximateProbability_bounds {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (coordinates : ι → ℂ)
    (hc : acceptsTable codes = true)
    (hidentity : ∀ i, Describes (codes i) (coordinates i))
    (hdisk : ∀ i, ‖coordinates i‖ ≤ 1) (n : ℕ) (indices : List ι) :
    0 ≤ approximateProbability codes n indices ∧
      approximateProbability codes n indices ≤ 1 := by
  have hd : InUnitDisk (paired codes coordinates n indices) := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨hdisk i, (safeApprox_properties codes coordinates hc hidentity hdisk n i).1⟩
  have hb := (products_norm_le_one _ hd).2
  rw [paired_right] at hb
  have hn := norm_nonneg (value (approximateProduct codes n indices))
  have hs : (0 : ℝ) ≤ (approximateProbability codes n indices : ℝ) ∧
      (approximateProbability codes n indices : ℝ) ≤ 1 := by
    rw [approximateProbability, probability_cast]
    constructor
    · positivity
    · nlinarith
  exact_mod_cast hs

/-- This integer depends only on the fixed coordinate table. -/
def tableScale {ι : Type*} [Fintype ι] (codes : ι → ComplexCode) : ℕ :=
  ⌈widthBudget codes⌉₊

/-- A deliberately coarse executable precision schedule. It is polynomial
in list length and the unary reciprocal-accuracy request. No bit-time bound
for the rational operations is inferred from this iteration count. -/
def productPrecision {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (length k : ℕ) : ℕ :=
  2 * length * tableScale codes * k

theorem productPrecision_budget {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (length k : ℕ) (hk : 0 < k) :
    4 * (length : ℝ) * (margin codes (productPrecision codes length k) : ℝ) ≤
      1 / (k : ℝ) := by
  have hw : (widthBudget codes : ℝ) ≤ (tableScale codes : ℝ) := by
    exact_mod_cast Nat.le_ceil (widthBudget codes)
  have hn : (2 : ℝ) * length * tableScale codes * k ≤
      (2 : ℝ) ^ productPrecision codes length k := by
    exact_mod_cast self_le_two_pow (productPrecision codes length k)
  have hd : (0 : ℝ) < 2 ^ productPrecision codes length k := by positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  calc
    _ = (2 * (length : ℝ) * (widthBudget codes : ℝ)) /
        (2 : ℝ) ^ productPrecision codes length k := by
      simp only [margin, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow]
      ring
    _ ≤ (2 * (length : ℝ) * (tableScale codes : ℝ)) /
        (2 : ℝ) ^ productPrecision codes length k := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (by positivity)) hd.le
    _ ≤ 1 / (k : ℝ) := by
      apply (div_le_div_iff₀ hd hkR).2
      simpa only [one_mul] using hn

/-- Complete rational output at requested reciprocal-integer accuracy. -/
def estimateProbability {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (indices : List ι) (k : ℕ) : ℚ :=
  approximateProbability codes (productPrecision codes indices.length k) indices

theorem estimateProbability_error {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (coordinates : ι → ℂ)
    (hc : acceptsTable codes = true)
    (hidentity : ∀ i, Describes (codes i) (coordinates i))
    (hdisk : ∀ i, ‖coordinates i‖ ≤ 1)
    (indices : List ι) (k : ℕ) (hk : 0 < k) :
    |‖(indices.map coordinates).prod‖ ^ 2 -
      (estimateProbability codes indices k : ℝ)| ≤ 1 / (k : ℝ) := by
  exact (approximateProbability_error codes coordinates hc hidentity hdisk
    (productPrecision codes indices.length k) indices).trans
      (productPrecision_budget codes indices.length k hk)

end AdditiveDichotomyReconstruction.AlgebraicProductAlgorithm
