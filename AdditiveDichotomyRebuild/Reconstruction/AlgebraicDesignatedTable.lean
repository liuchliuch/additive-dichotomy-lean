import AdditiveDichotomyRebuild.Reconstruction.AlgebraicSlopeCertificate

/-! Uniform approximation of a fixed finite table of complex coordinates. The
same rational codes are used at every precision. The `Describes` hypothesis
ties each designated coordinate to a polynomial root in its specified interval.
The rational checks certify uniqueness, and the initial interval widths give
one error bound for every entry. -/
namespace AdditiveDichotomyReconstruction.AlgebraicDesignatedTable
open AdditiveDichotomyReconstruction.AlgebraicHorner
open AdditiveDichotomyReconstruction.AlgebraicComplexCoordinates
open AdditiveDichotomyReconstruction.AlgebraicSlopeCertificate

/-- Target identification data, not an isolation/uniqueness assumption. -/
def RealDescribes (c : RealCode) (x : ℝ) : Prop :=
  (c.interval.1 : ℝ) ≤ x ∧ x ≤ (c.interval.2 : ℝ) ∧
    (polynomial c.coefficients).eval x = 0

def Describes (c : ComplexCode) (z : ℂ) : Prop :=
  RealDescribes c.realCode z.re ∧ RealDescribes c.imagCode z.im

/-- The checker supplies uniqueness; root identity is then forced. -/
theorem designated_real_valid (c : RealCode) (x : ℝ)
    (hc : accepts c = true) (hx : RealDescribes c x) : c.ValidFor x := by
  obtain ⟨y, hy⟩ := accepts_sound c hc
  have he : x = y := hy.2.2.2.2 x hx.1 hx.2.1 hx.2.2
  simpa only [he] using hy

theorem designated_complex_valid (c : ComplexCode) (z : ℂ)
    (hc : acceptsComplex c = true) (hz : Describes c z) : c.ValidFor z := by
  have ha : accepts c.realCode = true ∧ accepts c.imagCode = true := by
    simpa only [acceptsComplex, Bool.and_eq_true] using hc
  exact ⟨designated_real_valid _ _ ha.1 hz.1,
    designated_real_valid _ _ ha.2 hz.2⟩

/-- Runnable check of all entries of a fixed finite table. -/
def acceptsTable {ι : Type*} [Fintype ι] (codes : ι → ComplexCode) : Bool :=
  decide (∀ i, acceptsComplex (codes i) = true)

/-- Rational-pair table output. The precision does not select a new root code. -/
def approximateTable {ι : Type*} (codes : ι → ComplexCode) (n : ℕ) : ι → ℚ × ℚ :=
  fun i => (codes i).approx n

/-- A rational constant depending only on the fixed table, never on n. -/
def widthBudget {ι : Type*} [Fintype ι] (codes : ι → ComplexCode) : ℚ :=
  ∑ i, (|(codes i).realCode.interval.2 - (codes i).realCode.interval.1| +
    |(codes i).imagCode.interval.2 - (codes i).imagCode.interval.1|)

/-- Quantifiers: choose one table and establish its identity once; then all
precisions and all coordinate indices share the resulting error bound. -/
theorem fixed_table_error {ι : Type*} [Fintype ι]
    (codes : ι → ComplexCode) (coordinates : ι → ℂ)
    (hc : acceptsTable codes = true)
    (hidentity : ∀ i, Describes (codes i) (coordinates i)) :
    ∀ n i, ‖value (approximateTable codes n i) - coordinates i‖ ≤
      (widthBudget codes : ℝ) / (2 * 2 ^ n) := by
  classical
  have ha : ∀ i, acceptsComplex (codes i) = true := by
    simpa only [acceptsTable, decide_eq_true_eq] using hc
  intro n i
  have hv := designated_complex_valid (codes i) (coordinates i) (ha i) (hidentity i)
  have he := (codes i).error (coordinates i) hv n
  have hs :
      |(codes i).realCode.interval.2 - (codes i).realCode.interval.1| +
      |(codes i).imagCode.interval.2 - (codes i).imagCode.interval.1| ≤
      widthBudget codes := by
    unfold widthBudget
    apply Finset.single_le_sum (s := Finset.univ) (f := fun j : ι =>
      |(codes j).realCode.interval.2 - (codes j).realCode.interval.1| +
      |(codes j).imagCode.interval.2 - (codes j).imagCode.interval.1|)
    · intro j _
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    · exact Finset.mem_univ i
  have hsR :
      |((codes i).realCode.interval.2 : ℝ) - (codes i).realCode.interval.1| +
      |((codes i).imagCode.interval.2 : ℝ) - (codes i).imagCode.interval.1| ≤
      (widthBudget codes : ℝ) := by exact_mod_cast hs
  have hw :
      (((codes i).realCode.interval.2 : ℝ) - (codes i).realCode.interval.1) +
      (((codes i).imagCode.interval.2 : ℝ) - (codes i).imagCode.interval.1) ≤
      (widthBudget codes : ℝ) :=
    (add_le_add (le_abs_self _) (le_abs_self _)).trans hsR
  exact he.trans (div_le_div_of_nonneg_right hw (by positivity))

end AdditiveDichotomyReconstruction.AlgebraicDesignatedTable
