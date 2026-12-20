import AdditiveDichotomyRebuild.NativeCyclicActualGauge
import AdditiveDichotomyRebuild.NativeCyclicWeilGoodWidths
import AdditiveDichotomyRebuild.NativeCyclicWeilActualWidthTwists

/-! The even cubic sectors of the original finite tower inherit the
proved moment dichotomy and have their exact physical dimensions. -/
namespace AdditiveDichotomyRebuild.NativeCyclicActualGauge

open GateSemantics ProjectiveTower Representation TensorSquareReduction
open HomogeneousRayReflection Filter
open NativeUnaryBootstrapAssembly NativeMultiplicityOccurrence
open NativeMultiplicitySliceRealization NativeIrreducibleSliceCoordinates
open NativeMultiplicityMoments NativeFullCommutantMultiplicity
open NativeFusionVisibility NativeDihedralSocleExtraction
open NativeCyclicChargeNormalizer NativeCanonicalWeilCenter

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
  (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)
  (hH : FramedCyclic G) (a : ℂ) (ha : IsPrimitiveRoot a 3)

abbrev cubicPhysicalMultiplicity (n : ℕ) (i : Fin 3) :=
  multiplicityAction (commutingAction (physicalWidthAction G n)
    (physicalWidthAction_commutes G hf hm he n)) (cubicGaugeTypes G hf hm hH a ha i)

/-- Actual coordinate representation and its fourth moment, together
with exact dimension and the original physical equivalence. -/
structure ActualCubicMoment (cutoff n : ℕ) [Fintype (widthGroup G n)] (i : Fin 3) where
  degree : ℕ
  above : max cutoff 3 ≤ degree
  action : widthGroup G n →* Matrix.unitaryGroup (Fin degree) ℂ
  equivariance : Representation.Equiv (cubicPhysicalMultiplicity G hf hm he hH a ha n i)
    (MultiplicityBellForms.representation action)
  degree_eq : (degree : ℝ) = cyclicDegree (decide (a^(i:ℕ) = 1)) n
  moment : FiniteMoment.fourthMoment (fun g => (action g).val) = 2 ∨
    (FiniteMoment.fourthMoment (fun g => (action g).val) = 3 ∧ NormalizedFiniteFormImage action)

theorem eventually_actual_cubic_moments (hfinite : ∀ n, Finite (widthGroup G n))
    (hp : ¬ SatisfiesProductCondition G) (hno : homogeneousRaySet G = ∅)
    (hsym : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g)))
    (cutoff : ℕ) :
    ∀ᶠ n in atTop, Even n →
      letI : Finite (widthGroup G n) := hfinite n
      letI : Fintype (widthGroup G n) := Fintype.ofFinite _
      ∀ i : Fin 3, Nonempty (ActualCubicMoment G hf hm he hH a ha cutoff n i) := by
  let κ := Real.log 2 / 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ₀ : 0 < κ := by dsimp [κ]; linarith
  have hκ : κ < Real.log 2 := by dsimp [κ]; linarith
  let τ := cubicGaugeTypes G hf hm hH a ha
  letI (i : Fin 3) : IsIrreducible (τ i) := chargeType_irreducible _ _ _ _ _ _
  obtain ⟨_,_,hI⟩ := native_uniform_allowed_types G hf hm he κ hκ₀ hκ τ
  filter_upwards [hI,actual_slice_moments_above G hf hfinite hp hm he κ hκ₀ cutoff,
    eventually_bulk_eq_top G hf hm he hno κ hκ] with n hn hM hB
  letI : Finite (widthGroup G n) := hfinite n
  letI : Fintype (widthGroup G n) := Fintype.ofFinite _
  intro hEven
  intro i
  let ζ := chargeRoot a ha i
  have hζ : ζ^3 = 1 := chargeRoot_cube a ha i
  have hζ' : (ζ : ℂ)^3 = 1 := by
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using
      congrArg (fun u : ℂˣ => (u : ℂ)) hζ
  have hζval : (ζ : ℂ) = a^(i : ℕ) := chargeRoot_coe a ha i
  letI : IsIrreducible (multiplicity G hf hm he κ (τ i) n) :=
    (hn.1 i (chargeType_allowed_even G hf hm hH ζ hζ hEven)).2
  let P := physicalSlice G hf hm he κ (τ i) n (1 : ℂ)
  letI : IsIrreducible P.toRepresentation :=
    physicalSlice_irreducible G hf hm he κ (τ i) n one_ne_zero
  obtain ⟨hd,hM⟩ := hM P (physicalSlice_le_bulk G hf hm he κ (τ i) n 1)
  let hC (g : widthGroup G n) : Commute (cubicChargeUnit n) g.val :=
    (native_collective_symmetry_commutes_widthGroup G canonicalCubicUnary
      canonicalCubicUnary_unitary hsym g).symm
  let D := (collectiveOperator canonicalCubicUnary n).eigenspace (ζ : ℂ)
  let e := (fullBulkMultiplicityEquiv G hf hm he κ (τ i) n hB).trans
    (multiplicityCoordinateEquiv G hf hm he κ (τ i) n one_ne_zero).symm
  let f := cubicMultiplicityEquiv G hf hm he hH hEven ζ hζ hC
  have hdE : Module.finrank ℂ P.toSubmodule = Module.finrank ℂ D := by
    calc
      _ = Module.finrank ℂ (IntertwiningMap (τ i) (bulkLift G hf hm he κ n)) :=
        (physicalSliceEquiv G hf hm he κ (τ i) n one_ne_zero).toLinearEquiv.finrank_eq.symm
      _ = Module.finrank ℂ (IntertwiningMap (τ i)
          (FiniteCharacterMultiplicity.physicalRepresentation (characterLift G hf hm) n)) :=
        (fullBulkMultiplicityEquiv G hf hm he κ (τ i) n hB).toLinearEquiv.finrank_eq.symm
      _ = _ := f.toLinearEquiv.finrank_eq
  refine ⟨⟨Module.finrank ℂ P.toSubmodule,by simpa [SliceIndex] using hd,
    nativeSliceRepresentation P,e,?_,hM⟩⟩
  rw [hdE]
  change (Module.finrank ℂ ((collectiveOperator canonicalCubicUnary n).eigenspace (ζ : ℂ)) : ℝ) =
    cyclicDegree (decide (a^(i:ℕ) = 1)) n
  by_cases h1 : a^(i:ℕ) = 1
  · rw [hζval,h1]
    simpa using identity_cubic_sector_degree_even hEven
  · simpa [ζ,h1] using nonreal_cubic_sector_degree_even hEven hζ'
      (by simpa [ζ] using h1)

end
end AdditiveDichotomyRebuild.NativeCyclicActualGauge
