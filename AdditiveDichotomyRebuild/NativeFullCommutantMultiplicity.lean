import AdditiveDichotomyRebuild.NativeFullCommutantNoRays

/-! The full unary commutant identifies physical irreducible dimensions with
full finite-lift multiplicities and makes the exceptional space vanish. -/
namespace AdditiveDichotomyRebuild.NativeFullCommutantMultiplicity

open GateSemantics ProjectiveTower HomogeneousRayReflection TensorSquareReduction
open NativeUnaryBootstrapAssembly NativeFullCommutantNoRays
open FiniteMomentCommutant MutualCommutantMultiplicity CompleteMultiplicityTypes
open RestrictedBulkCommutant ActualUnaryBulkExclusion BulkUnaryOverlap
open BulkMultiplicityOccurrence ExceptionalThresholdStability
open FiniteCharacterAsymptotics UnaryBootstrapSpectralGap
open Representation Filter
open scoped MonoidAlgebra Topology Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem full_commutant_eq_actionSpan (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (h : homogeneousRaySet G = ∅) :
    ∀ᶠ n in atTop, commutant (CanonicalNativeBulk.physicalRepresentation G n) =
      actionSpan (ActualUnaryBootstrap.liftRepresentation (characterLift G hf hm) n) := by
  filter_upwards [full_first_commutant_eq G hf hm hexact h] with n hn
  let U := NativeUnaryBulkExclusion.widthRepresentation G n
  let E : QubitMatrix n ≃ₗ[ℂ] Module.End ℂ (EuclideanSpace ℂ (Bits n)) :=
    Matrix.toEuclideanLin
  have hmap : (compressedMatrixCommutant U 1).map E.toLinearMap =
      commutant (CanonicalNativeBulk.physicalRepresentation G n) := by
    ext T
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨A,ha,rfl⟩
      exact (matrix_commutes_iff U A).mp ((mem_compressedMatrixCommutant U 1 A).mp ha).1
    · intro ht
      refine ⟨E.symm T, ?_, E.apply_symm_apply T⟩
      rw [mem_compressedMatrixCommutant]
      refine ⟨(matrix_commutes_iff U (E.symm T)).mpr ?_, one_mul _, mul_one _⟩
      change E (E.symm T) ∈ _
      rwa [E.apply_symm_apply]
  rw [← hmap, hn, compressedMatrixRaySpan, Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, one_mul, mul_one, normalizedUnaryRay_matrixPower,
    LinearEquiv.coe_coe, map_smul]
  have hr (a : characterLift G hf hm) :
      E (GateSemantics.tensorPower (FiniteCharacterAsymptotics.matrix a.val) n) =
        ActualUnaryBootstrap.liftRepresentation (characterLift G hf hm) n a := rfl
  simp only [hr, span_nonzero_smul_range _ _
    (fun _ => pow_ne_zero n unaryNormalization_ne_zero), actionSpan]

theorem uniform_full_multiplicity_lower_bound (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (κ : ℝ) (hκ : κ < Real.log 2) :
    let L := characterLift G hf hm
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ T : Submodule ℂ[L] (ActualUnaryBootstrap.liftRepresentation L n).asModule,
        IsSimpleModule ℂ[L] T →
        c * (2 : ℝ) ^ n ≤ (Module.finrank ℂ (IntertwiningMap
          (Subrepresentation.ofSubmodule' T).toRepresentation
          (ActualUnaryBootstrap.liftRepresentation L n)) : ℝ) := by
  let L := characterLift G hf hm
  let σ := ActualUnaryBootstrap.liftRepresentation L
  let I := Σ n : ℕ, {T : Submodule ℂ[L] (σ n).asModule // IsSimpleModule ℂ[L] T}
  let Q (i : I) := Subrepresentation.ofSubmodule' i.2.val
  let τ (i : I) := (Q i).toRepresentation
  let (i : I) : IsIrreducible (τ i) := by
    let : IsSimpleModule ℂ[L] i.2.val := i.2.property
    exact irreducible_of_simple_submodule (σ i.1) i.2.val
  let source := sourceHypotheses G hf hm hexact
  obtain ⟨c,hc,he⟩ := source.uniform_allowed_bulk_lower_bound κ hκ τ
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with n hn
  intro T hT
  let i : I := ⟨n,T,hT⟩
  have hal : AllowedAt (σ n) n := by
    let e := (ActualUnaryBootstrap.physicalLiftEquiv L n).symm
    exact allowedAt_of_injective_intertwiner _ _
      (physicalRepresentation_allowedAt (L := L) n) e.toIntertwiningMap e.injective
  have hlow := hn i (allowedAt_subrepresentation (σ n) hal (Q i))
  refine hlow.trans ?_
  have hsplit := source.multiplicity_split κ (τ i) n
  rw [(intertwiningCongrRight (τ i) (ActualUnaryBootstrap.physicalLiftEquiv L n)).finrank_eq]
    at hsplit
  change Module.finrank ℂ (IntertwiningMap (τ i) (σ n)) =
    source.discardedMultiplicity κ (τ i) n +
      Module.finrank ℂ (IntertwiningMap (τ i) (source.liftBulk κ n).toRepresentation) at hsplit
  exact_mod_cast (show Module.finrank ℂ (IntertwiningMap (τ i)
      (source.liftBulk κ n).toRepresentation) ≤
      Module.finrank ℂ (IntertwiningMap (τ i) (σ n)) by omega)

theorem eventually_exceptional_eq_bot (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (h : homogeneousRaySet G = ∅) (κ : ℝ) (hκ : κ < Real.log 2) :
    ∀ᶠ n in atTop, exceptionalAt (CanonicalNativeBulk.physicalRepresentation G) κ n = ⊥ := by
  let L := characterLift G hf hm
  obtain ⟨c,hc,he⟩ := uniform_full_multiplicity_lower_bound G hf hm hexact κ hκ
  filter_upwards [full_commutant_eq_actionSpan G hf hm hexact h, he,
    exp_eventually_lt_mul_two_pow κ c hκ hc] with n hcomm hmult hlarge
  let ρ := CanonicalNativeBulk.physicalRepresentation G n
  let σ := ActualUnaryBootstrap.liftRepresentation L n
  let Γ := widthGroup G n
  have hρ := CanonicalNativeBulk.physicalRepresentation_isUnitary G n
  let := CanonicalExceptionalSpace.unitary_semisimple_asModule ρ hρ
  have hsmall (S : Submodule ℂ[Γ] ρ.asModule) (hS : IsSimpleModule ℂ[Γ] S) :
      ¬ Module.finrank ℂ S ≤ threshold κ n := by
    let := hS
    obtain ⟨T,hT,hdim⟩ := unitary_simple_submodule_finrank_eq_multiplicity
      ρ σ hρ (ActualUnaryBootstrap.liftRepresentation_isUnitary L n) hcomm S
    have hl := hmult T hT
    rw [← hdim] at hl
    intro hs
    exact (not_le_of_gt hlarge)
      (hl.trans ((Nat.cast_le.mpr hs).trans (threshold_cast_le κ n)))
  have hex : IsotypicDimensionBounds.exceptional ℂ[Γ] ρ.asModule (threshold κ n) = ⊥ := by
    unfold IsotypicDimensionBounds.exceptional
    apply le_antisymm _ bot_le
    refine iSup_le fun _ => iSup_le ?_
    rintro ⟨S,hS,_,hle⟩
    exact (hsmall S hS hle).elim
  change Subrepresentation.ofSubmodule'
    (IsotypicDimensionBounds.exceptional ℂ[Γ] ρ.asModule (threshold κ n)) = ⊥
  rw [hex]
  rfl

theorem eventually_bulk_eq_top (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (h : homogeneousRaySet G = ∅) (κ : ℝ) (hκ : κ < Real.log 2) :
    ∀ᶠ n in atTop, CanonicalNativeBulk.bulk G κ n = ⊤ := by
  filter_upwards [eventually_exceptional_eq_bot G hf hm hexact h κ hκ] with n hn
  change (exceptionalAt (CanonicalNativeBulk.physicalRepresentation G) κ n).toSubmoduleᗮ = ⊤
  rw [hn]
  exact Submodule.bot_orthogonal_eq_top

open CanonicalNativeBulk NativeIrreducibleSliceCoordinates NativeMultiplicityMoments
open FiniteTowerPreparation in
/-- For a residual tower without product eigenrays every physical irreducible
of the prepared finite tower has its actual fourth moment at large widths. -/
theorem prepared_full_slice_moments
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (h : homogeneousRaySet G = ∅) (κ : ℝ) (hκpos : 0 < κ) (hκ : κ < Real.log 2) :
    ∀ᶠ n in atTop,
      letI : Finite (widthGroup (preparedLibrary G) n) := prepared_widthGroup_finite G hf n
      letI : Fintype (widthGroup (preparedLibrary G) n) := Fintype.ofFinite _
      ∀ (P : Subrepresentation (physicalRepresentation (preparedLibrary G) n))
        [IsIrreducible P.toRepresentation],
        3 ≤ Fintype.card (SliceIndex P) ∧
        (FiniteMoment.fourthMoment (fun g => (nativeSliceRepresentation P g).val) = 2 ∨
          (FiniteMoment.fourthMoment (fun g => (nativeSliceRepresentation P g).val) = 3 ∧
            NormalizedFiniteFormImage (nativeSliceRepresentation P))) := by
  have hpf := (allWidthsProjectivelyFinite_preparedLibrary_iff G).mpr hf
  have hpm : ¬ SatisfiesMonomialCondition (preparedLibrary G) := by
    intro hm'
    exact hm ((TensorFrameReflection.satisfiesMonomialCondition_tensorSquareLibrary_iff G).mp
      ((NativePhaseReflection.satisfiesMonomialCondition_normalizedLibrary_iff _).mp hm'))
  have hray : homogeneousRaySet (preparedLibrary G) = ∅ :=
    (homogeneousRaySet_preparedLibrary G).trans h
  filter_upwards [prepared_actual_slice_moments G hf hp hm κ hκpos,
    eventually_bulk_eq_top (preparedLibrary G) hpf hpm
      (preparedLibrary_hasExactUnaryCharacters G) hray κ hκ] with n hn hb
  let : Finite (widthGroup (preparedLibrary G) n) := prepared_widthGroup_finite G hf n
  let : Fintype (widthGroup (preparedLibrary G) n) := Fintype.ofFinite _
  intro P hP
  apply hn P
  intro x hx
  change x ∈ bulk (preparedLibrary G) κ n
  rw [hb]
  exact Submodule.mem_top

end
end AdditiveDichotomyRebuild.NativeFullCommutantMultiplicity
