import AdditiveDichotomyRebuild.NativeParityIndependentBlockProductCenter
import AdditiveDichotomyRebuild.NativeParityIndependentBlockProductGroup

/-! The joint extraspecial group in the actual total-even projective
width action, from the extraspecial group of one physical block. -/
namespace AdditiveDichotomyRebuild.NativeParityIndependentBlockProduct

open GateSemantics ProjectiveTower NumberConservingTower OneSitePauliAlgebra
open NativePauliEvenToUnary NativePauliTwoBlockPhysicalPlacement
open NativeFlowPlacementFamily NativeParityTranspositionTrace NativeExtraspecialOperatorBasis
open CFSG.FeitThompson
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (G : GateLibrary) {k r : ℕ}
    (hTotal : ∀ u : widthGroup G (k+k), PreservesPhysicalParity (u.val : QubitMatrix (k+k)))

/-- An extraspecial subgroup of the original block's projective width
group, whose central generator is the block parity ray, yields the
extraspecial central product of the two original placements in the total
plus sector. -/
theorem exists_original_complementary_extraspecial (hk : 0 < k)
    (E : Subgroup (projectiveWidthGroup G k))
    (hE : IsExtraspecial 2 E) (hCard : Nat.card E = 2^(2*r+1))
    {z : E} (hz : Subgroup.zpowers z = Subgroup.center E) (ho : orderOf z = 2)
    (U : widthGroup G k) (hUray : widthRay G k U = z.val) (c : ℂˣ)
    (hU : (U.val : QubitMatrix k) = (c : ℂ) • tensorPower pauliZ k) :
    ∃ (M : Subgroup (parityProjectiveWidthGroup G (k+k) 0 hTotal)) (w : M),
      IsExtraspecial 2 M ∧ Nat.card M = 2^(2*(2*r)+1) ∧
      Subgroup.zpowers w = Subgroup.center M ∧ orderOf w = 2 ∧
        w.val.val = project (sectorBlockZUnit 0 (Finset.univ.map (leftPlacement k))) := by
  let : Nonempty (parityLabels (k+k) 0) := ⟨⟨fun _ => 0,by simp [weight]⟩⟩
  let l := (leftSectorRay G hTotal 0).comp E.subtype
  let rm := (rightSectorRay G hTotal 0).comp E.subtype
  have hl : Function.Injective l := (leftSectorRay_injective G hTotal hk 0).comp Subtype.val_injective
  have hr : Function.Injective rm := (rightSectorRay_injective G hTotal hk 0).comp Subtype.val_injective
  have hComm (u v : E) : Commute (l u) (rm v) :=
    leftSectorRay_rightSectorRay_commute G hTotal 0 u.val v.val
  have hLeft : (l z).val = project (sectorBlockZUnit 0 (Finset.univ.map (leftPlacement k))) := by
    change (leftSectorRay G hTotal 0 z.val).val = _
    rw [← hUray]
    exact placedSectorRay_of_tensorZ G (leftPlacement k) _ 0 hTotal U c hU
  have hRight : (rm z).val = project (sectorBlockZUnit 0 (Finset.univ.map (rightPlacement k))) := by
    change (rightSectorRay G hTotal 0 z.val).val = _
    rw [← hUray]
    exact placedSectorRay_of_tensorZ G (rightPlacement k) _ 0 hTotal U c hU
  have hEq : l z = rm z := Subtype.ext
    (hLeft.trans ((congrArg project (sectorBlockZUnit_left_eq_right k)).trans hRight.symm))
  obtain ⟨M,w,hM,hMCard,hw,how,hew⟩ :=
    exists_extraspecial_central_product hE hCard hz ho l rm hl hr hComm hEq
  exact ⟨M,w,hM,hMCard,hw,how,(congrArg Subtype.val hew).trans hLeft⟩

end
end AdditiveDichotomyRebuild.NativeParityIndependentBlockProduct
