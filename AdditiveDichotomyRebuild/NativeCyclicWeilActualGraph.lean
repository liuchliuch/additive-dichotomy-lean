import AdditiveDichotomyRebuild.NativeCyclicWeilFusionFromActualBlocks
import AdditiveDichotomyRebuild.NativeCanonicalWeilOrdinaryRecognition

/-! The forced common graph has an ordinary cover onto the actual
terminal derived subgroup. The native tensor placement and the gauge
occurrence supply its doubled-width comparison. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilFusion

open GateSemantics ProjectiveTower TensorSquareReduction Representation
open NativeFusionVisibility NativeWeilFusionCapacity NativeDihedralSocleExtraction
open NativeCanonicalWeilTypes NativeCyclicChargeNormalizer
open NativeCFSGUnitaryModularDegrees (StandardSU)
open NativeUnaryBootstrapAssembly FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open CFSG.LieType.Universal.Unitary

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] [Finite K] [CharP K 2]

/-- Finite terminal derived groups here are literally a finite derived
stage of the input group. -/
theorem exists_widthResidual_eq_derivedSeries (G : Type) [Group G] [Finite G] :
    ∃ m, WidthResidual G = derivedSeries G m := by
  have h (j : ℕ) : CFSG.Quasithin.derivedSeriesOf (⊤ : Subgroup G) j = derivedSeries G j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [CFSG.Quasithin.derivedSeriesOf_succ,derivedSeries_succ,ih]
  obtain ⟨m,hm⟩ := CFSG.Quasithin.exists_perfectCore_eq (⊤ : Subgroup G)
  exact ⟨m,(hm m le_rfl).trans (h m)⟩

section Generic

variable {L P H : Type} [Group L] [Finite L] [Group P] [Finite P] [AddCommGroup H] [Module ℂ H]
variable {V : Fin 3 → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
variable {r : ℕ}

/-- The common graph gives an actual ordinary action onto the entire
terminal derived group, with all three quotient maps still explicit. -/
theorem surjective_residual_SU_of_cubic_graph (hK : Nat.card K = 4) (he : Even r) (hr : 8 ≤ r)
    (ρ : Representation ℂ L H) (η : Representation ℂ P H) (hη : Function.Injective η)
    (hcomm : ∀ a l, Commute (η a) (ρ l))
    (τ : ∀ i, Representation ℂ L (V i)) (hτ : ListsConstituents ρ τ)
    (C : ∀ i, ClassifiedSector K (sectorProjection η hcomm (τ i)) r)
    (E : Fin 3 → MulAut (BinaryProjectiveSU K r))
    (hE : ∀ i x, E i ((C 0).residualMap x) = (C i).residualMap x) :
    ∃ u : StandardSU K r →* WidthResidual P, Function.Surjective u ∧
      ∀ i a, (C i).residualMap (u a) = E i (binaryUnitaryCover hK r a) := by
  let D := WidthResidual P
  let p := (C 0).residualMap
  have hp := (C 0).residualMap_surjective hK (by omega : 5 ≤ r)
  have hc : p.ker ≤ Subgroup.center D := by
    intro x hx
    have hP : x.val ∈ Subgroup.center P := by
      apply mem_center_of_sectorProjections_eq_one ρ η hη hcomm τ hτ
      intro i
      apply ((C i).residualMap_eq_one_iff x).mp
      rw [← hE i x,show (C 0).residualMap x = 1 from MonoidHom.mem_ker.mp hx,map_one]
    exact Subgroup.mem_center_iff.mpr (fun y => Subtype.ext (Subgroup.mem_center_iff.mp hP y.val))
  let q := binaryUnitaryCover hK r
  obtain ⟨u,hu⟩ := standardSU_lift_even hK he hr p hp hc q
  letI : Group.IsPerfect (StandardSU K r) := standardSU_isPerfect hK (by omega)
  letI : Group.IsPerfect u.range := Group.IsPerfect.range u
  letI : Group.IsPerfect (⊤ : Subgroup D) := Group.IsPerfect.ofSurjective
    (f := (Subgroup.topEquiv (G := D)).symm.toMonoidHom) (Subgroup.topEquiv (G := D)).symm.surjective
  have huTop : u.range = ⊤ := by
    apply perfect_subgroups_eq_of_same_central_image p hc
    rw [←MonoidHom.range_comp,hu,MonoidHom.range_eq_top.mpr (binaryUnitaryCover_surjective hK r),
      Subgroup.map_top_of_surjective p hp]
  refine ⟨u,MonoidHom.range_eq_top.mp huTop,fun i a => ?_⟩
  rw [← hE i (u a)]
  exact congrArg (E i) (DFunLike.congr_fun hu a)

end Generic

/-- Actual physical inputs for the coupling at one width. The target
at the doubled width is stated in the two-block coordinates of the
original width action. -/
theorem native_cubic_residual_cover_of_paired_classifications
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
      (sectorProjection (physicalWidthActionTensor G r) (physicalWidthActionTensor_commutes G hf hm he r)
        target.ρ) (r+r)) :
    ∃ (m : ℕ) (u : StandardSU K r →* WidthResidual (widthGroup G r))
      (E : Fin 3 → MulAut (BinaryProjectiveSU K r)),
      WidthResidual (widthGroup G r) = derivedSeries (widthGroup G r) m ∧
      Function.Surjective u ∧ ∀ i a, (C i).residualMap (u a) = E i (binaryUnitaryCover hK r a) := by
  let R := physicalRepresentation (characterLift G hf hm) r
  let η := physicalWidthAction G r
  let hcomm := physicalWidthAction_commutes G hf hm he r
  let η₂ := physicalWidthActionTensor G r
  let hcomm₂ := physicalWidthActionTensor_commutes G hf hm he r
  have hChar := physicalGaugeCharacter_even
    (fun a : characterLift G hf hm => a.property.1) hrEven
  obtain ⟨f,hf₀⟩ := hComplete target.ρ hTarget
  have hTensor : ContainsAll (scalarKernel (characterLift G hf hm))
      ((1 : scalarKernel (characterLift G hf hm) →* ℂˣ) * 1) (R.tprod R) :=
    containsAll_tprod hTarget f hf₀ hComplete
  have ht : HasCharacter (scalarKernel (characterLift G hf hm))
      ((1 : scalarKernel (characterLift G hf hm) →* ℂˣ) * 1) target.ρ := by
    intro z
    simpa only [MonoidHom.mul_apply,MonoidHom.one_apply,mul_one] using hTarget z
  obtain ⟨g,hg⟩ := hTensor target.ρ ht
  obtain ⟨E,hE⟩ := common_cubic_sector_graph_of_actual_blocks hK hrEven hr R η
    (physicalWidthAction_injective G r) hcomm (fun i => (τ i).ρ) hτ C hChar hComplete η₂ hcomm₂
    (physicalWidthActionTensor_contains G r) target.ρ g hg C₂
  obtain ⟨u,hu,huE⟩ := surjective_residual_SU_of_cubic_graph hK hrEven hr R η
    (physicalWidthAction_injective G r) hcomm (fun i => (τ i).ρ) hτ C E hE
  obtain ⟨m,hm⟩ := exists_widthResidual_eq_derivedSeries (widthGroup G r)
  exact ⟨m,u,E,hm,hu,huE⟩

end
end AdditiveDichotomyRebuild.NativeCyclicWeilFusion
