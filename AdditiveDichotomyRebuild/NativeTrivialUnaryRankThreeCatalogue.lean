import AdditiveDichotomyRebuild.NativeTrivialUnaryOrthogonal
import AdditiveDichotomyRebuild.NativePhysicalV4FullWidthUnitaryCore
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicCatalogue

/-! The full-width symmetric Bell case uses the same split binary
classification, with the literal alternating group on the full wires. -/
namespace AdditiveDichotomyRebuild.NativeTrivialUnaryRigidity

open GateSemantics ProjectiveTower NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeBellCharacterBridge NativeMultiplicityMoments
open NativeFullWidthProjectivePauli NativeFullWidthPauliCore
open NativePhysicalV4Sector NativePauliRankThreeCore
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsProjectiveOrderBound)
open CFSG.Blueprint CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The width cutoff is uniform across the finite simple
catalogue and independent of the gate library. -/
def fullWidthRankThreeCatalogueCutoff : ℕ :=
  max 996 (max sporadicProjectiveOrderBound titsProjectiveOrderBound+1)

/-- Recognition on the original full-width Pauli quotient of a
symmetric Bell source. The only catalogue input concerns abstract
finite simple groups, with the representation carried by the literal
wire action and the original moment condition. -/
theorem fullWidthRankThreeModels_of_catalogue
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (hF : Fintype.card F=4)
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N) :
    FullWidthRankThreeModels F fullWidthRankThreeCatalogueCutoff := by
  intro G d _ hd hPow D S hS hn A hA hO
  have hd' : 995 < d := by
    have h := (le_max_left (996:ℕ) (max sporadicProjectiveOrderBound titsProjectiveOrderBound+1)).trans hd
    omega
  have hBound : max sporadicProjectiveOrderBound titsProjectiveOrderBound < d := by
    have h := (le_max_right (996:ℕ) (max sporadicProjectiveOrderBound titsProjectiveOrderBound+1)).trans hd
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨a,ha⟩ := hPow
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by intro he; simp [he] at ha; omega : a ≠ 0)
  let σ := widthUnitaryRepresentation G (k+1)
  let u := physicalUnits G (k+1)
  let Q := PhysicalLabelQuotient G S hn
  have hU (g : widthGroup G (k+1)) : FiniteFormExtension.IsUnitaryMatrix (u g : Mat (Bits (k+1))) :=
    ⟨Matrix.mem_unitaryGroup_iff'.mp (σ g).property,Matrix.mem_unitaryGroup_iff.mp (σ g).property⟩
  have hT := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k)
    hA S u hn hO hU D.1
  let wireData (v : widthGroup G (k+1) →* MatUnit (Bits (k+1))) : Prop :=
    ∀ (hs : ∀ p, labelProjective S p ∈ sectorImage v)
      (hN : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective S).range : Set _)),
      let Q' := canonicalLabelQuotient S v hN
      ∃ (W : Equiv.Perm (Fin (k+1)) →* Q'), Function.Injective W ∧
        ∃ g : Q', g^2=1 ∧ Module.finrank (ZMod 2) (g.val.toLinearMap-LinearMap.id).range=2
  have hFull : wireData (fullWidthUnitRepresentation G (k+1)) := by
    intro hs hN Q'
    exact ⟨_,fullWire_label_permutation_injective (by omega) G S hs hN,
      fullWire_has_rank_two_label_involution (by omega) G S hN⟩
  have huEq : fullWidthUnitRepresentation G (k+1)=u := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    rfl
  have huData : wireData u := huEq ▸ hFull
  obtain ⟨W,hW,g,hg,hgRank⟩ := huData hS hn
  exact split_dyadic_alternatives_of_wire_action_catalogue hF classify ha (by omega : 994 < k+1) le_rfl
    hBound A hA Q hO hT W hW g hg hgRank

end
end AdditiveDichotomyRebuild.NativeTrivialUnaryRigidity
