import AdditiveDichotomyRebuild.NativePhysicalV4BlockLabelAction

/-! Once the finite classification supplies the actual simple core of the
binary block quotient, every remaining module-obstruction input comes
from the original block and joint-sector actions. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower
open NativeParityTranspositionTrace NativePauliEvenToUnary
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliTwoBlockCoreInclusion NativePauliTwoBlockModuleBounds
open Representation

noncomputable section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false

local instance v4ActualCorePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The source Pauli block and ambient systems suffice, together with the
actual simple normal block core and its degree bounds, for the native
physical Clifford conclusion. The preimage, exact kernel, faithful
ambient action and ambient binary dimension are derived internally. -/
theorem library_clifford_of_actual_v4_normalCore (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) {d : ℕ} (hd : 2 ≤ d) (hk : Odd (d+1))
    (hwidth : ∀ g, G.arity g + 2 ≤ (d+1)+(d+1))
    [Finite (widthGroup G (d+1))]
    {a b : Bit} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Module.Basis ι ℂ (jointSector ((d+1)+(d+1)) a b))
    (s : System (Label (2*d)) ι) (t : System (Label d) (parityLabels (d+1) 0)) :
    let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
    let v := jointWidthRepresentation G hG B
    ∀ (_ht : ∀ p, labelProjective t p ∈ sectorImage u)
      (hnt : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
      (_hs : ∀ p, labelProjective s p ∈ sectorImage v)
      (_hns : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)),
      IsIrreducible (labelRepresentation (canonicalLabelQuotient t u hnt)) →
      ∀ (S : Subgroup (canonicalLabelQuotient t u hnt)) [S.Normal] [Finite S] [IsSimpleGroup S],
        Subgroup.center S = ⊥ → CoreDegreeBounds S (2*d) → SatisfiesCliffordCondition G := by
  dsimp only
  intro ht hnt hs hns hI S _ _ _ hcenter hDeg
  let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
  let v := jointWidthRepresentation G hG B
  let P := (projectivePauli t).subgroupOf (sectorImage u)
  let A := (projectivePauli s).subgroupOf (sectorImage v)
  let : A.Normal := projectivePauli_subgroupOf_normal s v hs hns
  let : Finite (oddLogicalProjectiveWidthGroup G hG (d+1)) := Finite.of_surjective (sectorProjection u)
    (project.comp u).rangeRestrict_surjective
  obtain ⟨f,hf,hker,_⟩ := exists_actual_label_projection t u ht hnt
  obtain ⟨T,hT,q,hq,hker,hp,hne⟩ := exists_normal_core_lift f hf P hker
    (projectivePauli_subgroupOf_isPGroup t u ht)
    (projectivePauli_subgroupOf_ne_bot t u ht (by omega)) S
  let : T.Normal := hT
  obtain ⟨ρ,labels,hIrred,hK,hρ⟩ := exists_actual_binary_block_action t u ht hnt hI
  let : IsIrreducible ρ := hIrred
  obtain ⟨ambient,ha,hFinrank⟩ := exists_faithful_actual_label_representation s v hs hns
  have ht' : projectivePauli t ≤ sectorImage u := by
    intro p hp
    change p ∈ (projectivePauli t : Set _) at hp
    rw [projectivePauli_eq_range] at hp
    obtain ⟨q,rfl⟩ := hp
    exact ht q
  have hs' : projectivePauli s ≤ sectorImage v := by
    intro p hp
    change p ∈ (projectivePauli s : Set _) at hp
    rw [projectivePauli_eq_range] at hp
    obtain ⟨q,rfl⟩ := hp
    exact hs q
  let : ((projectivePauli s).subgroupOf (jointProjectiveWidthGroup G hG B)).Normal :=
    (inferInstance : A.Normal)
  have hcoord := joint_coordinates_of_core_degrees G hG hk B s t ht' T
    (projectivePauli_subgroupOf_isPGroup s v hs) q hq hp hne hcenter hker
    labels ρ hK hρ ambient ha (show 0 < 2*d by omega) hDeg hFinrank.le
  have h2 (p : Label (2*d)) : p*p = 1 :=
    congrArg Multiplicative.ofAdd (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)
  exact library_clifford_of_coordinate_jointBlocks G hG (by omega) hwidth B s h2 hs' hcoord

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
