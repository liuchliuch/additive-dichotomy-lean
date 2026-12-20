import AdditiveDichotomyRebuild.NativeCyclicWeilActualGraph
import AdditiveDichotomyRebuild.NativeDihedralSectorCoordinates

/-! A classified ordinary doubled-width sector is transported to the
two physical tensor blocks, preserving its actual projective core. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilFusion

open GateSemantics ProjectiveTower TensorSquareReduction Representation
open NativeFusionVisibility NativeWeilFusionCapacity NativeDihedralSocleExtraction
open NativeUnaryBootstrapAssembly FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open NativeCFSGUnitaryModularDegrees (StandardSU)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {K : Type} [Field K] [Finite K] [CharP K 2]

private theorem projective_eq_one_iff_unit_scalar {Γ W : Type} [Group Γ]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ Γ W) (g : Γ) :
    projectivize ρ g = 1 ↔ ∃ z : ℂˣ, ρ g = (z:ℂ) • 1 := by
  change (↑(ρ.toHomUnits g) : MultiplicityProjective W) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨z,hz⟩
    have he := congrArg Units.val hz
    change algebraMap ℂ (Module.End ℂ W) (z:ℂ) = ρ g at he
    rw [Algebra.algebraMap_eq_smul_one] at he
    exact ⟨z,he.symm⟩
  · rintro ⟨z,hz⟩
    refine ⟨z,Units.ext ?_⟩
    change algebraMap ℂ (Module.End ℂ W) (z:ℂ) = ρ g
    rw [Algebra.algebraMap_eq_smul_one,hz]

private theorem scalar_action_transports {Γ W W' : Type} [Group Γ]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ Γ W} {σ : Representation ℂ Γ W'} (E : ρ.Equiv σ)
    {g : Γ} {z : ℂ} (h : ρ g = z • 1) : σ g = z • 1 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := E.toLinearEquiv.surjective y
  have hi := LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' g) x
  change E.toLinearEquiv (ρ g x) = σ g (E.toLinearEquiv x) at hi
  simpa only [h,LinearMap.smul_apply,Module.End.one_apply,map_smul] using hi.symm

/-- Equivariant coordinates give the exact same projective kernel, so
identify the actual two ranges over each element of the source group. -/
def projective_range_equiv_of_representation_equiv {Γ W W' : Type} [Group Γ]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ Γ W} {σ : Representation ℂ Γ W'} (E : ρ.Equiv σ) :
    (projectivize ρ).range ≃* (projectivize σ).range := by
  have hKer : (projectivize ρ).ker = (projectivize σ).ker := by
    ext g
    simp only [MonoidHom.mem_ker,projective_eq_one_iff_unit_scalar]
    exact ⟨fun ⟨z,hz⟩ => ⟨z,scalar_action_transports E hz⟩,
      fun ⟨z,hz⟩ => ⟨z,scalar_action_transports E.symm hz⟩⟩
  exact (QuotientGroup.quotientKerEquivRange (projectivize ρ)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hKer).trans (QuotientGroup.quotientKerEquivRange (projectivize σ)))

/-- Reindex the classified normal socle through an isomorphism of the
represented projective ranges. -/
def classifiedSector_of_projective_range_equiv {Γ M M' : Type} [Group Γ] [Group M] [Group M']
    {f : Γ →* M} {g : Γ →* M'} {r : ℕ} (C : ClassifiedSector K f r)
    (E : f.range ≃* g.range) : ClassifiedSector K g r := by
  let B := C.core.map E.toMonoidHom
  letI : C.core.Normal := C.normal
  letI : B.Normal := Subgroup.Normal.map C.normal E.toMonoidHom E.surjective
  let q := QuotientGroup.congr C.core B E rfl
  have hSolvable : Group.IsSolvable (g.range ⧸ B) :=
    @Group.isSolvable_of_surjective _ _ _ _ q.toMonoidHom q.surjective C.solvable
  exact ⟨B,inferInstance,hSolvable,(E.subgroupMap C.core).symm.trans C.unitaryEquiv⟩

/-- Transport classification along an exact linear intertwiner of the
ordinary source actions. -/
def classifiedSector_of_representation_equiv {Γ W W' : Type} [Group Γ]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ Γ W} {σ : Representation ℂ Γ W'} {r : ℕ}
    (C : ClassifiedSector K (projectivize ρ) r) (E : ρ.Equiv σ) :
    ClassifiedSector K (projectivize σ) r :=
  classifiedSector_of_projective_range_equiv C (projective_range_equiv_of_representation_equiv E)

/-- The same actual classified sector in the physically paired coordinates. -/
def native_paired_cubic_classification_of_width
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (he : HasExactUnaryCharacters G) (r : ℕ) (target : Rep ℂ (characterLift G hf hm))
    (C : ClassifiedSector K
      (sectorProjection (physicalWidthAction G (r+r)) (physicalWidthAction_commutes G hf hm he (r+r))
        target.ρ) (r+r)) :
    ClassifiedSector K
      (sectorProjection (physicalWidthActionTensor G r) (physicalWidthActionTensor_commutes G hf hm he r)
        target.ρ) (r+r) :=
  classifiedSector_of_representation_equiv C (pairedMultiplicityEquiv G hf hm he target.ρ r).symm

/-- Only the ordinary physical Hom models at the local and doubled
widths are needed to obtain the exact original terminal cover. -/
theorem native_cubic_residual_cover_of_width_classifications
    (hK : Nat.card K = 4) (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)
    {r : ℕ} [Finite (widthGroup G r)] (hr : 8 ≤ r) (hrEven : Even r)
    (τ : Fin 3 → Rep ℂ (characterLift G hf hm))
    (hτ : ListsConstituents (physicalRepresentation (characterLift G hf hm) r) (fun i => (τ i).ρ))
    (C : ∀ i, ClassifiedSector K
      (sectorProjection (physicalWidthAction G r) (physicalWidthAction_commutes G hf hm he r) (τ i).ρ) r)
    (hComplete : ContainsAll (scalarKernel (characterLift G hf hm)) 1
      (physicalRepresentation (characterLift G hf hm) r))
    (target : Rep ℂ (characterLift G hf hm)) [target.ρ.IsIrreducible]
    (hTarget : HasCharacter (scalarKernel (characterLift G hf hm)) 1 target.ρ)
    (C₂ : ClassifiedSector K
      (sectorProjection (physicalWidthAction G (r+r)) (physicalWidthAction_commutes G hf hm he (r+r))
        target.ρ) (r+r)) :
    ∃ (m : ℕ) (u : StandardSU K r →* WidthResidual (widthGroup G r))
      (E : Fin 3 → MulAut (BinaryProjectiveSU K r)),
      WidthResidual (widthGroup G r) = derivedSeries (widthGroup G r) m ∧
      Function.Surjective u ∧ ∀ i a, (C i).residualMap (u a) = E i (binaryUnitaryCover hK r a) :=
  native_cubic_residual_cover_of_paired_classifications hK G hf hm he hr hrEven τ hτ C hComplete
    target hTarget (native_paired_cubic_classification_of_width G hf hm he r target C₂)

/-- Viewed as a homomorphism of actual qubit matrices, the residual
cover has precisely the ordinary derived-series range. -/
def nativeAmbientResidualCover {G : GateLibrary} {r : ℕ}
    (u : StandardSU K r →* WidthResidual (widthGroup G r)) : StandardSU K r →* AmbientGroup r :=
  (widthGroup G r).subtype.comp ((WidthResidual (widthGroup G r)).subtype.comp u)

theorem nativeAmbientResidualCover_range {G : GateLibrary} {r m : ℕ}
    (u : StandardSU K r →* WidthResidual (widthGroup G r)) (hu : Function.Surjective u)
    (h : WidthResidual (widthGroup G r) = derivedSeries (widthGroup G r) m) :
    (nativeAmbientResidualCover u).range = (derivedSeries (widthGroup G r) m).map (widthGroup G r).subtype := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(u a).val,h ▸ (u a).property,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,ha⟩ := hu ⟨z,h.symm ▸ hz⟩
    exact ⟨a,congrArg (fun y : WidthResidual (widthGroup G r) => y.val.val) ha⟩

end
end AdditiveDichotomyRebuild.NativeCyclicWeilFusion
