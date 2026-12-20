import AdditiveDichotomyRebuild.AlgebraicFixedRootCodeSlope
import AdditiveDichotomyRebuild.AlgebraicFixedRootCodePolynomial
import AdditiveDichotomyRebuild.CollectiveAlgebraicFrame

/-! Fixed preprocessing for algebraic constants. Existence of the finite
rational root data and acceptance by the actual checker are derived from
algebraicity. These choices are made once, before the precision input; no
uniform classification algorithm or bit-cost bound is asserted here. -/
namespace AdditiveDichotomyRebuild.AlgebraicFixedRootCode
noncomputable section
open AdditiveDichotomyReconstruction.AlgebraicComplexCoordinates
open AdditiveDichotomyReconstruction.AlgebraicSlopeCertificate
open AdditiveDichotomyReconstruction.AlgebraicDesignatedTable
set_option maxHeartbeats 800000

/-- Every designated real algebraic constant has a finite code accepted by
the existing rational checker; validity is proved for that same constant. -/
theorem exists_accepted_real_code (x : ℝ) (hx : IsAlgebraic ℚ x) :
    ∃ c : RealCode, accepts c = true ∧ RealDescribes c x ∧ c.ValidFor x := by
  obtain ⟨p,hroot,hpos⟩ :=
    AlgebraicFixedRootCodePolynomial.exists_positive_slope_polynomial x hx
  exact AlgebraicFixedRootCodeSlope.exists_accepted_of_positive_slope p x hroot hpos

/-- One fixed finite rational code, independent of approximation precision. -/
def fixedRealCode (x : ℝ) (hx : IsAlgebraic ℚ x) : RealCode :=
  Classical.choose (exists_accepted_real_code x hx)

theorem fixedRealCode_accepted (x : ℝ) (hx : IsAlgebraic ℚ x) :
    accepts (fixedRealCode x hx) = true :=
  (Classical.choose_spec (exists_accepted_real_code x hx)).1

theorem fixedRealCode_describes (x : ℝ) (hx : IsAlgebraic ℚ x) :
    RealDescribes (fixedRealCode x hx) x :=
  (Classical.choose_spec (exists_accepted_real_code x hx)).2.1

theorem fixedRealCode_valid (x : ℝ) (hx : IsAlgebraic ℚ x) :
    (fixedRealCode x hx).ValidFor x :=
  (Classical.choose_spec (exists_accepted_real_code x hx)).2.2

/-- Algebraicity of the actual real and imaginary coordinates is proved
before choosing their individual accepted codes. -/
def fixedComplexCode (z : ℂ) (hz : IsAlgebraic ℚ z) : ComplexCode :=
  ⟨fixedRealCode z.re (CollectiveConservation.algebraic_re hz),
    fixedRealCode z.im (CollectiveConservation.algebraic_im hz)⟩

theorem fixedComplexCode_accepted (z : ℂ) (hz : IsAlgebraic ℚ z) :
    acceptsComplex (fixedComplexCode z hz) = true := by
  simp only [acceptsComplex, fixedComplexCode, fixedRealCode_accepted, Bool.and_true]

theorem fixedComplexCode_describes (z : ℂ) (hz : IsAlgebraic ℚ z) :
    Describes (fixedComplexCode z hz) z :=
  ⟨fixedRealCode_describes z.re (CollectiveConservation.algebraic_re hz),
    fixedRealCode_describes z.im (CollectiveConservation.algebraic_im hz)⟩

theorem fixedComplexCode_valid (z : ℂ) (hz : IsAlgebraic ℚ z) :
    (fixedComplexCode z hz).ValidFor z :=
  ⟨fixedRealCode_valid z.re (CollectiveConservation.algebraic_re hz),
    fixedRealCode_valid z.im (CollectiveConservation.algebraic_im hz)⟩

theorem exists_accepted_complex_code (z : ℂ) (hz : IsAlgebraic ℚ z) :
    ∃ c : ComplexCode, acceptsComplex c = true ∧ Describes c z ∧ c.ValidFor z :=
  ⟨fixedComplexCode z hz, fixedComplexCode_accepted z hz,
    fixedComplexCode_describes z hz, fixedComplexCode_valid z hz⟩

/-- A fixed family of algebraic constants has one fixed code table. -/
def fixedTable {ι : Type*} (coordinates : ι → ℂ)
    (h : ∀ i, IsAlgebraic ℚ (coordinates i)) : ι → ComplexCode :=
  fun i => fixedComplexCode (coordinates i) (h i)

theorem fixedTable_accepted {ι : Type*} [Fintype ι] (coordinates : ι → ℂ)
    (h : ∀ i, IsAlgebraic ℚ (coordinates i)) :
    acceptsTable (fixedTable coordinates h) = true := by
  simp only [acceptsTable, decide_eq_true_eq]
  exact fun i => fixedComplexCode_accepted (coordinates i) (h i)

theorem fixedTable_describes {ι : Type*} (coordinates : ι → ℂ)
    (h : ∀ i, IsAlgebraic ℚ (coordinates i)) (i : ι) :
    Describes (fixedTable coordinates h i) (coordinates i) :=
  fixedComplexCode_describes (coordinates i) (h i)

/-- The existing executable bisection outputs approximate the actual fixed
algebraic table at every precision, using the same accepted rational data. -/
theorem fixedTable_error {ι : Type*} [Fintype ι] (coordinates : ι → ℂ)
    (h : ∀ i, IsAlgebraic ℚ (coordinates i)) :
    ∀ n i, ‖value (approximateTable (fixedTable coordinates h) n i) - coordinates i‖ ≤
      (widthBudget (fixedTable coordinates h) : ℝ) / (2 * 2 ^ n) :=
  fixed_table_error (fixedTable coordinates h) coordinates
    (fixedTable_accepted coordinates h) (fixedTable_describes coordinates h)

end
end AdditiveDichotomyRebuild.AlgebraicFixedRootCode
