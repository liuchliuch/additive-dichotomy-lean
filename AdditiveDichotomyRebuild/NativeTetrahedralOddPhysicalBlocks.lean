import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeKernel
import AdditiveDichotomyRebuild.NativeCyclicBlockCenterTower
import AdditiveDichotomyRebuild.NativeTetrahedralPlacement
import AdditiveDichotomyRebuild.NativeDihedralWidthResidual
import Mathlib.GroupTheory.NoncommCoprod

/-! Three disjoint literal blocks in the odd physical width and their
embeddings into the ambient terminal derived group. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower TensorFrameReflection
open TensorMonomialReflection (leftIndex rightIndex)
open NativeFlowPlacementFamily NativeFreshAncillaComposition NativeInversePlacement
open NativePauliTwoBlockPhysicalPlacement NativeCyclicChargeNormalizer
open CFSG.RankThreeCoreUniqueness.Helpers
open NativeDihedralSocleExtraction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem oddBlock_placement_mem_widthGroup {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) {u : AmbientGroup k} (hu : u ∈ widthGroup G k) :
    placementUnitHom p u ∈ widthGroup G n := by
  have hle : widthGroup G k ≤ (widthGroup G n).comap (placementUnitHom p) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨a,rfl⟩ | ⟨σ,rfl⟩)
    · change placementUnitHom p (nativeGateUnit a) ∈ widthGroup G n
      rw [placementUnitHom_nativeGateUnit]
      exact nativeGateUnit_mem_widthGroup _
    · have h : placementUnitHom p (physicalPermutationHom k σ) =
          physicalPermutationHom n (σ.viaFintypeEmbedding p) :=
        Units.ext (place_physicalPermutation p σ)
      change placementUnitHom p (physicalPermutationHom k σ) ∈ widthGroup G n
      rw [h]
      exact physicalPermutation_mem_widthGroup _ _
  exact hle hu

def oddBlock_widthPlacement (G : GateLibrary) {k n : ℕ} (p : Placement k n) :
    widthGroup G k →* widthGroup G n :=
  ((placementUnitHom p).comp (widthGroup G k).subtype).codRestrict (widthGroup G n)
    (fun u => oddBlock_placement_mem_widthGroup p u.property)

theorem oddBlock_widthPlacement_injective (G : GateLibrary) {k n : ℕ} (p : Placement k n) :
    Function.Injective (oddBlock_widthPlacement G p) := by
  intro u v h
  apply Subtype.ext
  apply Units.ext
  apply place_injective p
  exact congrArg (fun a : widthGroup G n => (a.val : QubitMatrix n)) h

private def unionBlockPlacement {k n : ℕ} (p q : Placement k n)
    (hd : Disjoint (Set.range p) (Set.range q)) : Placement (k+k) n :=
  (blockIndexEquiv k k).symm.toEmbedding.trans
    { toFun := Sum.elim p q
      inj' := by
        intro x y h
        rcases x with x | x <;> rcases y with y | y
        · exact congrArg Sum.inl (p.injective h)
        · exact ((Set.disjoint_left.mp hd) ⟨x,rfl⟩ ⟨y,h.symm⟩).elim
        · exact ((Set.disjoint_left.mp hd) ⟨y,h.symm⟩ ⟨x,rfl⟩).elim
        · exact congrArg Sum.inr (q.injective h) }

private theorem placementUnitHom_trans {k n t : ℕ} (p : Placement k n) (q : Placement n t)
    (u : AmbientGroup k) :
    placementUnitHom (p.trans q) u = placementUnitHom q (placementUnitHom p u) :=
  Units.ext (place_trans p q _).symm

/-- Disjoint physical embeddings commute on literal ordinary matrices. -/
theorem oddBlock_disjoint_placement_commute {k n : ℕ} (p q : Placement k n)
    (hd : Disjoint (Set.range p) (Set.range q)) (u v : AmbientGroup k) :
    Commute (placementUnitHom p u) (placementUnitHom q v) := by
  let e := unionBlockPlacement p q hd
  have hp : (leftPlacement k).trans e = p := by
    apply Function.Embedding.ext
    intro i
    change Sum.elim p q (splitIndex (leftIndex i)) = p i
    rw [splitIndex_leftIndex]
    rfl
  have hq : (rightPlacement k).trans e = q := by
    apply Function.Embedding.ext
    intro i
    change Sum.elim p q (splitIndex (rightIndex i)) = q i
    rw [splitIndex_rightIndex]
    rfl
  rw [←hp,←hq,placementUnitHom_trans,placementUnitHom_trans]
  exact (placementUnitHom_left_right_commute u v).map (placementUnitHom e)

/-- Every perfect local subgroup is placed into the ambient residual
using the same ordered physical embedding. -/
def oddBlock_perfectPlacement (G : GateLibrary) {k n : ℕ} (p : Placement k n)
    {J : Type} [Group J] [Group.IsPerfect J] (f : J →* widthGroup G k) :
    J →* perfectResidual (widthGroup G n) :=
  ((oddBlock_widthPlacement G p).comp f).codRestrict (perfectResidual (widthGroup G n))
    (fun j => Subgroup.mem_iInf.mpr (fun r => perfect_image_mem_derivedSeries
      ((oddBlock_widthPlacement G p).comp f) r j))

theorem oddBlock_perfectPlacement_injective (G : GateLibrary) {k n : ℕ} (p : Placement k n)
    {J : Type} [Group J] [Group.IsPerfect J] (f : J →* widthGroup G k)
    (hf : Function.Injective f) :
    Function.Injective (oddBlock_perfectPlacement G p f) :=
  fun _ _ h => hf (oddBlock_widthPlacement_injective G p (congrArg Subtype.val h))

theorem oddBlock_disjoint_perfectPlacements_commute (G : GateLibrary) {k n : ℕ}
    (p q : Placement k n) (hd : Disjoint (Set.range p) (Set.range q))
    {J L : Type} [Group J] [Group L] [Group.IsPerfect J] [Group.IsPerfect L]
    (f : J →* widthGroup G k) (g : L →* widthGroup G k) (x : J) (y : L) :
    Commute (oddBlock_perfectPlacement G p f x) (oddBlock_perfectPlacement G q g y) :=
  Subtype.ext (Subtype.ext (oddBlock_disjoint_placement_commute p q hd (f x).val (g y).val).eq)

theorem widthResidual_eq_perfectResidual (Γ : Type) [Group Γ] :
    WidthResidual Γ = perfectResidual Γ := by
  unfold WidthResidual CFSG.Quasithin.perfectCore perfectResidual
  congr 1
  funext r
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [CFSG.Quasithin.derivedSeriesOf_succ,derivedSeries_succ,ih]

def oddBlock_residualPlacement (G : GateLibrary) {k n : ℕ} (p : Placement k n)
    {J : Type} [Group J] [Group.IsPerfect J] (f : J →* widthGroup G k) :
    J →* WidthResidual (widthGroup G n) :=
  (MulEquiv.subgroupCongr (widthResidual_eq_perfectResidual (widthGroup G n)).symm).toMonoidHom.comp
    (oddBlock_perfectPlacement G p f)

theorem oddBlock_disjoint_residualPlacements_commute (G : GateLibrary) {k n : ℕ}
    (p q : Placement k n) (hd : Disjoint (Set.range p) (Set.range q))
    {J L : Type} [Group J] [Group L] [Group.IsPerfect J] [Group.IsPerfect L]
    (f : J →* widthGroup G k) (g : L →* widthGroup G k) (x : J) (y : L) :
    Commute (oddBlock_residualPlacement G p f x) (oddBlock_residualPlacement G q g y) :=
  (oddBlock_disjoint_perfectPlacements_commute G p q hd f g x y).map
    (MulEquiv.subgroupCongr (widthResidual_eq_perfectResidual (widthGroup G n)).symm).toMonoidHom

/-- The j-th of the three consecutive copies of the same physical
width. This definition keeps the original wire order inside each copy. -/
def tetrahedralBlockPlacement (k : ℕ) (j : Fin 3) : Placement k (3*k) where
  toFun i := ⟨j.val*k+i.val,by fin_cases j <;> simp <;> omega⟩
  inj' := fun i i' h => Fin.ext (by
    have he := congrArg Fin.val h
    change j.val*k+i.val=j.val*k+i'.val at he
    omega)

theorem tetrahedralBlockPlacement_disjoint (k : ℕ) {j l : Fin 3} (hjl : j ≠ l) :
    Disjoint (Set.range (tetrahedralBlockPlacement k j)) (Set.range (tetrahedralBlockPlacement k l)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  have he := congrArg Fin.val h
  change l.val*k+y.val=j.val*k+x.val at he
  have hx := x.isLt
  have hy := y.isLt
  have hjl' : j.val ≠ l.val := fun h => hjl (Fin.ext h)
  rcases lt_or_gt_of_ne hjl' with hlt | hgt
  · have hmul := Nat.mul_le_mul_right k (show j.val+1 ≤ l.val by omega)
    rw [Nat.add_mul,one_mul] at hmul
    omega
  · have hmul := Nat.mul_le_mul_right k (show l.val+1 ≤ j.val by omega)
    rw [Nat.add_mul,one_mul] at hmul
    omega

end
end AdditiveDichotomyRebuild.NativeTetrahedral
