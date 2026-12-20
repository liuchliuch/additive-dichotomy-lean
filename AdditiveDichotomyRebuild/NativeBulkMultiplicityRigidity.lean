import AdditiveDichotomyRebuild.NativeMultiplicitySliceRealization
import AdditiveDichotomyRebuild.NativeMultiplicityMoments
import AdditiveDichotomyRebuild.NativeProductRayCapture

/-!
# Native bulk multiplicity rigidity on the actual Hom spaces

The finite-lift multiplicity modules are realized by equivariant evaluation
inside the canonical physical bulk. Their matrix commutants and, for the
finite prepared tower, fourth moments therefore follow from the original
native hypotheses. No matrix coordinates or invariant slice is an input.
-/
namespace AdditiveDichotomyRebuild.NativeBulkMultiplicityRigidity

open GateSemantics ProjectiveTower TensorSquareReduction UnarySymmetryGroups
open NativeUnaryBootstrapAssembly NativeMultiplicityOccurrence
open NativeMultiplicitySliceRealization NativeIrreducibleSliceCoordinates
open NativeMultiplicityMoments NativeBellCharacterBridge NativeBellMultiplicityAdapter
open CanonicalNativeBulk DesignCommutantGenerators MultiplicitySliceCompression
open FiniteCharacterAsymptotics Representation Filter
open scoped Topology BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance physicalHilbertInner (n : ℕ) :
    InnerProductSpace ℂ (EuclideanSpace ℂ (Bits n)) :=
  PiLp.innerProductSpace (fun _ : Bits n => ℂ)

/-- The manuscript's equality of actual projective subgroups is precisely
the exact-character hypothesis used by the native assembly. -/
theorem exactOfH_eq_K {G : GateLibrary} (hHK : H G = K G) :
    HasExactUnaryCharacters G := by
  intro A hA
  apply (frame_mem_K_iff G A).mp
  rw [← hHK]
  exact (frame_mem_H_iff G A).mpr hA

theorem exact_iff_H_eq_K (G : GateLibrary) :
    HasExactUnaryCharacters G ↔ H G = K G :=
  ⟨H_eq_K_of_exact, exactOfH_eq_K⟩


/-- The exact character average, including its conjugated character and
native tensor-power trace, equals the actual bulk dimension plus the actual
discarded dimension. This holds at every width before any asymptotic limit. -/
theorem native_exact_character_formula
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (κ : ℝ) (τ : Representation ℂ (characterLift G hf hm) V) (n : ℕ) :
    (Module.finrank ℂ (IntertwiningMap τ (bulkLift G hf hm hexact κ n)) : ℂ) =
      (Fintype.card (characterLift G hf hm) : ℂ)⁻¹ *
        ∑ a : characterLift G hf hm,
          star (τ.character a) * Matrix.trace (FiniteCharacterAsymptotics.matrix a.val) ^ n -
        (discarded G hf hm hexact κ τ n : ℂ) := by
  change _ = characterAverage τ n - _
  rw [FiniteCharacterConjugation.characterAverage_eq_multiplicity,
    native_multiplicity_split G hf hm hexact κ τ n, Nat.cast_add]
  ring

/-- The exceptional and bulk spaces form an actual complementary pair in
the physical Hilbert space, with no externally chosen decomposition. -/
theorem native_canonical_decomposition (G : GateLibrary) (κ : ℝ) (n : ℕ) :
    IsCompl
      (ExceptionalThresholdStability.exceptionalAt (physicalRepresentation G) κ n).toSubmodule
      (bulk G κ n) := by
  exact Submodule.isCompl_orthogonal _

/-- The unitary-or-form tensor-square commutant applies to every allowed
actual finite-lift multiplicity module, realized in unitary coordinates.
The event is uniform over arbitrary families of irreducible types and all
nonzero evaluation vectors. -/
theorem native_multiplicity_dichotomy
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G)
    {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (κ : ℝ) (hκpos : 0 < κ) (hκ : κ < Real.log 2)
    (τ : ∀ i, Representation ℂ (characterLift G hf hm) (V i))
    [∀ i, IsIrreducible (τ i)] :
    ∀ᶠ n in atTop, ∀ i, AllowedAt (τ i) n → ∀ v : V i, v ≠ 0 →
      let P := physicalSlice G hf hm hexact κ (τ i) n v
      let hP := physicalSlice_le_bulk G hf hm hexact κ (τ i) n v
      ∃ ξ : widthGroup G n →* ℂˣ,
        pairCommutant (fun u => (nativeSliceRepresentation P u).val) = unitarySpan ∨
          ∃ C : NativeBellForm G, nativeSliceBell G κ n P hP C ≠ 0 ∧
            nativeSliceBell G κ n P hP C ∈
              MultiplicityBellForms.tensorSpace (nativeSliceRepresentation P) ξ ∧
            IsUnit (nativeSliceBell G κ n P hP C) ∧
            ((nativeSliceBell G κ n P hP C).transpose = nativeSliceBell G κ n P hP C ∨
              (nativeSliceBell G κ n P hP C).transpose = -nativeSliceBell G κ n P hP C) ∧
            (Matrix.toLin' (contraction (vec (nativeSliceBell G κ n P hP C)))).range =
              Submodule.span ℂ {vec (nativeSliceBell G κ n P hP C)} ∧
            pairCommutant (fun u => (nativeSliceRepresentation P u).val) =
              formSpan (vec (nativeSliceBell G κ n P hP C)) := by
  obtain ⟨_, _, ht⟩ := native_uniform_allowed_types G hf hm hexact κ hκpos hκ τ
  filter_upwards [ht, canonical_actual_irreducible_dichotomy G hf hp hm hexact κ hκpos]
    with n hn hd
  intro i ha v hv
  have := (hn.1 i ha).2
  have := physicalSlice_irreducible G hf hm hexact κ (τ i) n hv
  exact hd (physicalSlice G hf hm hexact κ (τ i) n v)
    (physicalSlice_le_bulk G hf hm hexact κ (τ i) n v)

/-- Finiteness of the prepared projective tower follows from the original
projective-width hypothesis. -/
theorem preparedFinite (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) :
    AllWidthsProjectivelyFinite (FiniteTowerPreparation.preparedLibrary G) :=
  (FiniteTowerPreparation.allWidthsProjectivelyFinite_preparedLibrary_iff G).mpr hf

theorem preparedNonmonomial (G : GateLibrary) (hm : ¬ SatisfiesMonomialCondition G) :
    ¬ SatisfiesMonomialCondition (FiniteTowerPreparation.preparedLibrary G) := by
  intro h
  exact hm ((TensorFrameReflection.satisfiesMonomialCondition_tensorSquareLibrary_iff G).mp
    ((NativePhaseReflection.satisfiesMonomialCondition_normalizedLibrary_iff _).mp h))

/-- Literal finite-group fourth moments of every allowed Hom-space
multiplicity module in the actual prepared tower. The coordinate realization
is constructed by `multiplicityCoordinateEquiv`; dimensions and occurrence
are conclusions, not premises. -/
theorem prepared_multiplicity_moments
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (κ : ℝ) (hκpos : 0 < κ) (hκ : κ < Real.log 2)
    (τ : ∀ i, Representation ℂ
      (characterLift (FiniteTowerPreparation.preparedLibrary G)
        (preparedFinite G hf) (preparedNonmonomial G hm)) (V i))
    [∀ i, IsIrreducible (τ i)] :
    ∀ᶠ n in atTop,
      letI : Finite (widthGroup (FiniteTowerPreparation.preparedLibrary G) n) :=
        FiniteTowerPreparation.prepared_widthGroup_finite G hf n
      letI : Fintype (widthGroup (FiniteTowerPreparation.preparedLibrary G) n) := Fintype.ofFinite _
      ∀ i, AllowedAt (τ i) n → ∀ v : V i, v ≠ 0 →
        let P := physicalSlice (FiniteTowerPreparation.preparedLibrary G)
          (preparedFinite G hf) (preparedNonmonomial G hm)
          (FiniteTowerPreparation.preparedLibrary_hasExactUnaryCharacters G) κ (τ i) n v
        3 ≤ Fintype.card (SliceIndex P) ∧
        (FiniteMoment.fourthMoment (fun g => (nativeSliceRepresentation P g).val) = 2 ∨
          (FiniteMoment.fourthMoment (fun g => (nativeSliceRepresentation P g).val) = 3 ∧
            NormalizedFiniteFormImage (nativeSliceRepresentation P))) := by
  obtain ⟨_, _, ht⟩ := native_uniform_allowed_types (FiniteTowerPreparation.preparedLibrary G)
    (preparedFinite G hf) (preparedNonmonomial G hm)
    (FiniteTowerPreparation.preparedLibrary_hasExactUnaryCharacters G) κ hκpos hκ τ
  filter_upwards [ht, prepared_actual_slice_moments G hf hp hm κ hκpos] with n hn hmoment
  have : Finite (widthGroup (FiniteTowerPreparation.preparedLibrary G) n) :=
    FiniteTowerPreparation.prepared_widthGroup_finite G hf n
  have : Fintype (widthGroup (FiniteTowerPreparation.preparedLibrary G) n) := Fintype.ofFinite _
  intro i ha v hv
  have := (hn.1 i ha).2
  have := physicalSlice_irreducible (FiniteTowerPreparation.preparedLibrary G)
    (preparedFinite G hf) (preparedNonmonomial G hm)
    (FiniteTowerPreparation.preparedLibrary_hasExactUnaryCharacters G) κ (τ i) n hv
  exact hmoment _ (physicalSlice_le_bulk (FiniteTowerPreparation.preparedLibrary G)
    (preparedFinite G hf) (preparedNonmonomial G hm)
    (FiniteTowerPreparation.preparedLibrary_hasExactUnaryCharacters G) κ (τ i) n v)

end
end AdditiveDichotomyRebuild.NativeBulkMultiplicityRigidity
