import AdditiveDichotomyRebuild.NativePhysicalV4ActualJointRepresentation
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! The two complementary odd blocks give a faithful product inside the
literal joint-sector projective group. Faithfulness uses only the already
proved local faithfulness of restriction and the scalar center of GL. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativePauliEvenToUnary
open NativeExtraspecialOperatorBasis NativePauliTwoBlockPhysicalPlacement
open NativeFiniteTowerCliffordAssemblyLocalAlgebras NativeFlowPlacementFamily
open scoped Matrix

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {k n : ℕ} {a b : Bit} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem placedOddLogicalMatAlgHom_injective (hk : Odd k) (hn : Even n)
    (p : Placement k n) {i : Fin n} (hi : i ∉ Set.range p)
    (B : Module.Basis ι ℂ (jointSector n a b)) :
    Function.Injective (placedOddLogicalMatAlgHom hk p B) := by
  intro A C h
  have hEq : placedOddLogicalRestriction hk p a b A = placedOddLogicalRestriction hk p a b C :=
    (Matrix.toLinAlgEquiv B).symm.injective h
  have hmem (M : Mat (parityLabels k 0)) : place p (oddLogicalLift hk M) ∈
      localSpace (Set.range p) := by
    rw [localSpace_range_placement]
    exact ⟨oddLogicalLift hk M,rfl⟩
  have hp := jointRestriction_injective_on_localSpace hn hi a b (hmem A) (hmem C)
    ((commutesWithGlobals_place_iff p _).mpr (oddLogicalLift_commutes hk A))
    ((commutesWithGlobals_place_iff p _).mpr (oddLogicalLift_commutes hk C)) hEq
  have hLift := placementLinear_injective p hp
  simpa only [oddLogicalLift_restriction] using congrArg (tensorZParityRestriction 0) hLift

theorem placedOddLogicalMat_unit_commute (hk : Odd k)
    (B : Module.Basis ι ℂ (jointSector (k+k) a b)) (u v : MatUnit (parityLabels k 0)) :
    Commute (Units.map (placedOddLogicalMatAlgHom hk (leftPlacement k) B).toMonoidHom u)
      (Units.map (placedOddLogicalMatAlgHom hk (rightPlacement k) B).toMonoidHom v) := by
  rw [placedOddLogicalMat_unit_apply,placedOddLogicalMat_unit_apply]
  apply Commute.map
  show _ * _ = _ * _
  apply Subtype.ext
  exact (placementUnitHom_left_right_commute (oddLogicalUnitHom hk u)
    (oddLogicalUnitHom hk v)).eq

theorem placedOddLogicalProjective_commute (hk : Odd k)
    (B : Module.Basis ι ℂ (jointSector (k+k) a b)) (u v : ProjectiveMatrixGroup (parityLabels k 0)) :
    Commute (placedOddLogicalProjective hk (leftPlacement k) B u)
      (placedOddLogicalProjective hk (rightPlacement k) B v) := by
  obtain ⟨U,rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup (ι := parityLabels k 0)) u
  obtain ⟨V,rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup (ι := parityLabels k 0)) v
  change Commute (placedOddLogicalProjective hk _ B (project U))
    (placedOddLogicalProjective hk _ B (project V))
  rw [placedOddLogicalProjective_project,placedOddLogicalProjective_project]
  exact (placedOddLogicalMat_unit_commute hk B U V).map project

private theorem scalar_left_of_commuting_scalar_product {j : Type*} [Fintype j] [DecidableEq j]
    [Nonempty j]
    (f g : MatUnit j →* MatUnit ι) (hf : Function.Injective f)
    (hc : ∀ u v, Commute (f u) (g v)) (u v : MatUnit j)
    (z : ℂˣ) (hz : f u * g v = scalarHom z) : project u = 1 := by
  have hu : u ∈ Subgroup.center (Matrix.GeneralLinearGroup j ℂ) := by
    apply Subgroup.mem_center_iff.mpr
    intro w
    have hscalar : (f u * g v) * f w = f w * (f u * g v) := by
      rw [hz]
      exact FormConventionBridge.scalarMatrixUnit_commute z (f w)
    apply hf
    simp only [map_mul]
    apply mul_right_cancel (b := g v)
    calc
      (f w * f u) * g v = f w * (f u * g v) := mul_assoc _ _ _
      _ = (f u * g v) * f w := hscalar.symm
      _ = (f u * f w) * g v := by rw [mul_assoc,mul_assoc,(hc w v).eq]
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hu
  obtain ⟨c,hc⟩ := hu
  have he : Matrix.GeneralLinearGroup.scalar j c = scalarHom c := by
    apply Units.ext
    change Matrix.scalar j (c : ℂ) = (c : ℂ) • (1 : Mat j)
    ext x y
    by_cases h : x = y <;> simp [Matrix.scalar_apply,h]
  rw [he] at hc
  rw [← hc,project_scalar]

/-- Independent projective actions of the two complementary actual
blocks, on the physical joint Hilbert sector. -/
def jointProjectiveTwoBlock (hk : Odd k) (B : Module.Basis ι ℂ (jointSector (k+k) a b)) :
    ProjectiveMatrixGroup (parityLabels k 0) × ProjectiveMatrixGroup (parityLabels k 0) →*
      ProjectiveMatrixGroup ι :=
  (placedOddLogicalProjective hk (leftPlacement k) B).noncommCoprod
    (placedOddLogicalProjective hk (rightPlacement k) B)
    (fun u v => (placedOddLogicalProjective_commute hk B u v).eq)

theorem jointProjectiveTwoBlock_injective [Nonempty ι] (hk : Odd k)
    (B : Module.Basis ι ℂ (jointSector (k+k) a b)) :
    Function.Injective (jointProjectiveTwoBlock hk B) := by
  classical
  let : Nonempty (parityLabels k 0) := ⟨⟨fun _ => 0, by simp [NumberConservingTower.weight]⟩⟩
  apply (injective_iff_map_eq_one (jointProjectiveTwoBlock hk B)).mpr
  rintro ⟨u,v⟩ h
  obtain ⟨U,rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup (ι := parityLabels k 0)) u
  obtain ⟨V,rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup (ι := parityLabels k 0)) v
  change placedOddLogicalProjective hk (leftPlacement k) B (project U) *
    placedOddLogicalProjective hk (rightPlacement k) B (project V) = 1 at h
  let f := Units.map (placedOddLogicalMatAlgHom hk (leftPlacement k) B).toMonoidHom
  let g := Units.map (placedOddLogicalMatAlgHom hk (rightPlacement k) B).toMonoidHom
  rw [placedOddLogicalProjective_project,placedOddLogicalProjective_project] at h
  change project (f U) * project (g V) = 1 at h
  rw [← map_mul] at h
  have h' : project (f U*g V) = project (1 : MatUnit ι) :=
    h.trans (map_one project).symm
  obtain ⟨z,hz⟩ := (project_eq_iff _ _).mp h'
  rw [mul_one] at hz
  have hkpos : 0 < k := by
    obtain ⟨d,hd⟩ := hk
    omega
  let i : Fin k := ⟨0,hkpos⟩
  let p : Placement (k+k) (k+k) := Function.Embedding.refl _
  have heven : Even (k+k) := ⟨k,rfl⟩
  have hf := placedOddLogicalMatAlgHom_injective hk heven (leftPlacement k)
    (TensorSquarePlacement.rightPorts_not_mem_leftPorts p i) B
  have hg := placedOddLogicalMatAlgHom_injective hk heven (rightPlacement k)
    (TensorSquarePlacement.leftPorts_not_mem_rightPorts p i) B
  have hf' : Function.Injective f := by
    intro x y hxy
    exact Units.ext (hf (congrArg Units.val hxy))
  have hg' : Function.Injective g := by
    intro x y hxy
    exact Units.ext (hg (congrArg Units.val hxy))
  have hc (x y : MatUnit (parityLabels k 0)) : Commute (f x) (g y) :=
    placedOddLogicalMat_unit_commute hk B x y
  exact Prod.ext
    (scalar_left_of_commuting_scalar_product f g hf' hc U V z hz)
    (scalar_left_of_commuting_scalar_product g f hg' (fun x y => (hc y x).symm) V U z
      ((hc U V).eq.symm.trans hz))

theorem placementUnitHom_mem_doubled_widthGroup (G : GateLibrary) (p : Placement k (k+k))
    {u : AmbientGroup k} (hu : u ∈ widthGroup G k) :
    placementUnitHom p u ∈ widthGroup G (k+k) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (leftPlacement k) p
    (leftPlacement k).injective p.injective
  have hp : relabelPlacement σ (leftPlacement k) = p := Function.Embedding.ext hσ
  rw [← hp,placementUnitHom_relabel]
  have hs := physicalPermutation_mem_widthGroup G σ
  exact (widthGroup G (k+k)).mul_mem
    ((widthGroup G (k+k)).mul_mem hs (placementUnitHom_left_mem_widthGroup hu))
    ((widthGroup G (k+k)).inv_mem hs)

theorem placedOddLogicalProjective_mem_jointWidthGroup (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) (hk : Odd k) (p : Placement k (k+k))
    (B : Module.Basis ι ℂ (jointSector (k+k) a b))
    {u : ProjectiveMatrixGroup (parityLabels k 0)} (hu : u ∈ oddLogicalProjectiveWidthGroup G hG k) :
    placedOddLogicalProjective hk p B u ∈ jointProjectiveWidthGroup G hG B := by
  obtain ⟨v,rfl⟩ := hu
  let W := parityWidthRepresentation G k 0 (widthGroup_preserves_evenParity G hG k) v
  change placedOddLogicalProjective hk p B (project W) ∈ _
  let v' : widthGroup G (k+k) :=
    ⟨placementUnitHom p v.val,placementUnitHom_mem_doubled_widthGroup G p v.property⟩
  refine ⟨v',?_⟩
  change project (jointWidthRepresentation G hG B v') =
    placedOddLogicalProjective hk p B (project W)
  rw [placedOddLogicalProjective_project,placedOddLogicalMat_unit_apply]
  congr 1
  apply congrArg (jointCommutingUnitRepresentation B)
  apply Subtype.ext
  change placementUnitHom p v.val = placementUnitHom p (oddLogicalUnitHom hk W)
  rw [oddLogicalUnitHom_parityWidthRepresentation hk G hG v]

/-- The actual odd logical width groups embed in the actual doubled
joint-sector projective image. -/
def jointWidthTwoBlockEmbedding (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (hk : Odd k) (B : Module.Basis ι ℂ (jointSector (k+k) a b)) :
    oddLogicalProjectiveWidthGroup G hG k × oddLogicalProjectiveWidthGroup G hG k →*
      jointProjectiveWidthGroup G hG B :=
  ((jointProjectiveTwoBlock hk B).comp
    ((oddLogicalProjectiveWidthGroup G hG k).subtype.prodMap
      (oddLogicalProjectiveWidthGroup G hG k).subtype)).codRestrict
    (jointProjectiveWidthGroup G hG B) (fun u =>
      (jointProjectiveWidthGroup G hG B).mul_mem
        (placedOddLogicalProjective_mem_jointWidthGroup G hG hk (leftPlacement k) B u.1.property)
        (placedOddLogicalProjective_mem_jointWidthGroup G hG hk (rightPlacement k) B u.2.property))

theorem jointWidthTwoBlockEmbedding_injective [Nonempty ι] (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) (hk : Odd k)
    (B : Module.Basis ι ℂ (jointSector (k+k) a b)) :
    Function.Injective (jointWidthTwoBlockEmbedding G hG hk B) := by
  intro u v h
  exact Prod.ext
    (Subtype.ext (congrArg Prod.fst (jointProjectiveTwoBlock_injective hk B (congrArg Subtype.val h))))
    (Subtype.ext (congrArg Prod.snd (jointProjectiveTwoBlock_injective hk B (congrArg Subtype.val h))))

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
