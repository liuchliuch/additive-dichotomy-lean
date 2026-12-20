import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOddSocle
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSuzuki

/-! The physical alternating wire subgroup excludes Suzuki models on the
actual rank-three Pauli quotient. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliTransitiveCore CFSG.Blueprint
open NativePauliEvenToUnary
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A Suzuki model cannot contain the original alternating wire subgroup. -/
theorem canonical_rank_three_no_suzuki_socle
    (G : GateLibrary) {d : ℕ} (hd : 5 ≤ d) {e : Bit}
    [Fintype (widthGroup G (d+1))]
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (N : Subgroup (canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn)) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N)))
    {p f : ℕ} : ¬ SuzukiModel N p f := by
  intro h
  let : IsCyclic (Outer N) :=
    (CFSG.LieType.Suzuki.Suzuki_model_and_perfect_cover_outer_cyclicity.{0} N p f h).1.1
  let : Group.IsSolvable (Outer N) :=
    Group.isSolvable_of_comm ((inferInstance : IsMulCommutative (Outer N)).is_comm.comm)
  let W := canonicalRankThreeWireAction G hP s hn
  have hW := canonicalRankThreeWireAction_injective G (by omega : 4 ≤ d) hP s hn
  let Alt := alternatingGroup (Fin (d+1))
  let : Group.IsPerfect Alt := ⟨commutator_alternatingGroup_eq_top (by rw [Nat.card_fin]; omega)⟩
  let w := W.comp Alt.subtype
  have hw := perfect_image_le_faithful_normal hfaith w
  let a := w.codRestrict N (fun x => hw ⟨x,rfl⟩)
  have ha : Function.Injective a := fun x y he => Alt.subtype_injective (hW (congrArg Subtype.val he))
  have hE := Subgroup.card_subgroup_dvd_card (CFSG.SectionRank.sylowThreeAlt (by omega : 6 ≤ d+1))
  rw [CFSG.SectionRank.card_sylowThreeAlt] at hE
  exact not_three_dvd_suzuki_model h
    ((by decide : 3 ∣ 3^2).trans (hE.trans (Subgroup.card_dvd_of_injective a ha)))

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
