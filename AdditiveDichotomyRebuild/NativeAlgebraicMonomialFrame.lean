import AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescent

/-! # An algebraic common monomial frame for arbitrary native gate arity

The original common monomial condition supplies a nonzero real point of
the literal ternary homogeneous quadratic system.  Its proved algebraic
descent, homogeneous normalization, and explicit Bloch eigenframe produce
one algebraic frame for the whole library. -/
namespace AdditiveDichotomyRebuild.NativeAlgebraicMonomialFrame
open GateSemantics CommonUnaryFrame GlobalCommonDiagonal
open OneSitePauliAlgebra hiding UnaryMatrix
open CollectiveConservation NativeFrameTowerTransport
open NativeAlgebraicMonomialAxisEquations NativeAlgebraicMonomialPolynomialSystem
open NativeAlgebraicMonomialDescent NativeAlgebraicMonomialDescentConic
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- The coefficient matrices live in the actual field of real algebraic
numbers, using the algebraicity of every native gate entry. -/
def algebraicQuadraticCoefficients (G : GateLibrary) (e : AxisEquationIndex G)
    (a b : Fin 3) : RealAlgebraic :=
  ⟨quadraticCoefficient G e a b,
    mem_algebraicClosure_iff.mpr (quadraticCoefficient_algebraic G e a b)⟩

theorem algebraicQuadraticCoefficients_real (G : GateLibrary) (e : AxisEquationIndex G)
    (v : Fin 3 → ℝ) :
    quadraticValue (algebraicQuadraticCoefficients G e) v =
      ∑ a, ∑ b, quadraticCoefficient G e a b * v a * v b := by
  simp [quadraticValue,algebraicQuadraticCoefficients]

/-- Algebraic descent applies simultaneously to the full site-commutation
system. Normalization preserves every homogeneous quadratic equation. -/
theorem exists_algebraic_monomial_axis_coordinates (G : GateLibrary)
    (hG : SatisfiesMonomialCondition G) :
    ∃ u : Coordinates, normSq u = 1 ∧ AlgebraicCoordinates u ∧
      LibraryAxisCommuting G (axis u) := by
  obtain ⟨v,hv,hQ⟩ := (satisfiesMonomialCondition_iff_quadratic G).mp hG
  have hv0 : v ≠ 0 := by
    intro hz
    have he := (coordinatesOf_eq_zero_iff v).mpr hz
    rw [he,normSq_zero] at hv
    norm_num at hv
  have hQ' (e : AxisEquationIndex G) :
      quadraticValue (algebraicQuadraticCoefficients G e) v = 0 := by
    rw [algebraicQuadraticCoefficients_real]
    exact hQ e
  obtain ⟨z,hz,hzQ⟩ := realAlgebraic_ternary_common_zero
    (algebraicQuadraticCoefficients G) hv0 hQ'
  let w : Fin 3 → ℝ := fun i => algebraMap RealAlgebraic ℝ (z i)
  have hw : w ≠ 0 := by
    intro he
    apply hz
    funext i
    apply Subtype.ext
    exact congrFun he i
  have hwa (i : Fin 3) : IsAlgebraic ℚ (w i) :=
    mem_algebraicClosure_iff.mp (z i).property
  have hwQ (e : AxisEquationIndex G) :
      quadraticValue (algebraicQuadraticCoefficients G e) w = 0 := by
    rw [quadraticValue_algebraMap,hzQ e,map_zero]
  let u := coordinatesOf w
  have hu : u ≠ zeroCoordinates := fun he => hw ((coordinatesOf_eq_zero_iff w).mp he)
  have hua : AlgebraicCoordinates u := ⟨hwa 0,hwa 1,hwa 2⟩
  refine ⟨normalizedCoordinates u,normSq_normalized hu,hua.normalized,?_⟩
  apply (equations_zero_iff_axisCommuting G _).mp
  intro e
  let r := (Real.sqrt (normSq u))⁻¹
  change equationBilinear G e
      (axis (coordinatesOf (fun i => r * w i)))
      (axis (coordinatesOf (fun i => r * w i))) = 0
  rw [equation_pauli_quadratic,← algebraicQuadraticCoefficients_real,
    quadraticValue_scale,hwQ e,mul_zero]

/-- The actual normalized observable has algebraic entries and satisfies
all original native site-commutation equations simultaneously. -/
theorem exists_algebraic_monomial_axis (G : GateLibrary)
    (hG : SatisfiesMonomialCondition G) :
    ∃ N : UnaryMatrix, IsUnaryAxis N ∧ AlgebraicMatrix N ∧ LibraryAxisCommuting G N := by
  obtain ⟨u,hu,hua,hcomm⟩ := exists_algebraic_monomial_axis_coordinates G hG
  exact ⟨axis u,(isUnaryAxis_iff _).mpr ⟨u,hu,rfl⟩,hua.axis,hcomm⟩

/-- Arbitrary native arities admit one common algebraic monomial frame
whenever the original common monomial condition holds. -/
theorem exists_algebraic_monomial_frame (G : GateLibrary)
    (hG : SatisfiesMonomialCondition G) :
    ∃ V : UnaryFrame, AlgebraicFrame V ∧
      ∀ g, IsMonomialUnitary (inFrame V (G.matrix g)) := by
  obtain ⟨u,hu,hua,hcomm⟩ := exists_algebraic_monomial_axis_coordinates G hG
  obtain ⟨V,hVa,hVN⟩ := exists_algebraic_axis_frame hu hua
  exact ⟨V,hVa,fun g =>
    (monomial_inFrame_iff_axisCommuting V hVN (G.unitary g)).mpr (hcomm g)⟩

theorem satisfiesMonomialCondition_iff_algebraic_frame (G : GateLibrary) :
    SatisfiesMonomialCondition G ↔
      ∃ V : UnaryFrame, AlgebraicFrame V ∧
        ∀ g, IsMonomialUnitary (inFrame V (G.matrix g)) := by
  constructor
  · exact exists_algebraic_monomial_frame G
  · rintro ⟨V,_,hV⟩
    exact ⟨V,hV⟩

end
end AdditiveDichotomyRebuild.NativeAlgebraicMonomialFrame
