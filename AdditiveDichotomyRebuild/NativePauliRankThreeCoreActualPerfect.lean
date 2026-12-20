import AdditiveDichotomyRebuild.NativePauliRankThreeCorePrimePerfectRestriction
import AdditiveDichotomyRebuild.NativeParityPrimeCoreActual
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreWireEmbedding
import CFSG.LocalAnalysis.RankThreeCoreUniqueness.CanonicalLocalObstruction

/-! The original physical wire permutation group forces a nontrivial
perfect normal subgroup of the actual rank-three label quotient. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open GateSemantics ProjectiveTower NumberConservingTower NativeBinaryGLCocycle
open NativeParityTranspositionTrace
open NativeParityOrthogonalGraph NativeParitySubdirect NativeParityPrimeCore
open NativePauliNormalizerTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliEvenToUnary NativePauliTransitiveCore
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.RankThreeCoreUniqueness.Helpers

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance binaryRankThreeLabel {d : ℕ} : Fact (∀ p : Label d, p*p=1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd
    (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

/-- Actual wire relabelings inject into the canonical original quotient. -/
theorem canonical_rank_three_wire_embeds {d : ℕ} (hd : 4 ≤ d) {e : Bit}
    (G : GateLibrary)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _)) :
    ∃ ρ : Equiv.Perm (Fin (d+1)) →*
        canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn,
      Function.Injective ρ := by
  let u := parityWidthRepresentation G (d+1) e hP
  let σ := paritySectorUnitary G (d+1) e hP
  let L := σ.range
  let hL := paritySectorUnitary_range_normalizes G hP s hn
  let hwire := parityWirePermutation_mem_sectorUnitary_range (e := e) G hP
  let f : Equiv.Perm (Fin (d+1)) →* widthGroup G (d+1) :=
    (physicalPermutationHom (d+1)).codRestrict _ (physicalPermutation_mem_widthGroup G)
  let ρ := (canonicalLabelProjection s u hn).comp f
  refine ⟨ρ,(injective_iff_map_eq_one ρ).mpr ?_⟩
  intro τ hτ
  have hEq : (⟨parityWirePermutation e τ,hwire τ⟩ : L) = σ.rangeRestrict (f τ) := by
    apply Subtype.ext
    apply Subtype.ext
    exact parityWirePermutation_val e τ
  have hU : Unitary.toUnits (σ.rangeRestrict (f τ)).val = u (f τ) :=
    paritySectorUnitary_toUnits G hP (f τ)
  have hAction : pauliAction s L hL (σ.rangeRestrict (f τ)) =
      labelAut (canonicalLabelProjection s u hn (f τ)) := by
    have hx : RealizesAction s (Unitary.toUnits (σ.rangeRestrict (f τ)).val)
        (pauliAction s L hL (σ.rangeRestrict (f τ))) := by
      rw [pauliAction_apply]
      exact labelActionOfNormalizer_realizes s _ _
    have hy : RealizesAction s (u (f τ)) (pauliAction s L hL (σ.rangeRestrict (f τ))) := hU ▸ hx
    apply MulEquiv.ext
    intro p
    apply projective_representatives_injective s
    exact (hy p).symm.trans (canonicalLabelProjection_realizes s u hn (f τ) p)
  have hA : pauliAction s L hL (σ.rangeRestrict (f τ)) = 1 := by
    have h := congrArg (fun q : canonicalLabelQuotient s u hn => q.val) hτ
    change (canonicalLabelProjection s u hn (f τ)).val = 1 at h
    rw [hAction,h]
    rfl
  apply (injective_iff_map_eq_one (wirePauliAction s L hL hwire)).mp
    (wirePauliAction_injective s L hL hwire hd) τ
  apply Subtype.ext
  change linearPauliAction s L hL ⟨parityWirePermutation e τ,hwire τ⟩ = 1
  rw [hEq]
  change labelLinearAction (pauliAction s L hL (σ.rangeRestrict (f τ))) = 1
  rw [hA,map_one]

/-- The original wire subgroup forces a nontrivial perfect normal
subgroup on the literal binary labels at every half-width at least four. -/
theorem canonical_physical_perfect_residual {d : ℕ} (hd : 3 < d)
    {e : Bit} (G : GateLibrary)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _)) :
    let Q := canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn
    ∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ Group.IsPerfect N := by
  intro Q
  let : Finite (HyperbolicSpace d) := Module.finite_of_finite (ZMod 2)
  let : Finite Q := Finite.of_injective (fun g : Q => (g.val : HyperbolicSpace d → HyperbolicSpace d))
    (fun _ _ h => Subtype.ext (LinearEquiv.ext (congrFun h)))
  obtain ⟨f,hf⟩ := canonical_rank_three_wire_embeds (by omega : 4 ≤ d) G hP s hn
  have hsol : ¬ Group.IsSolvable Q := by
    intro h
    let : Group.IsSolvable Q := h
    apply Equiv.Perm.not_isSolvable (Fin (d+1)) (by
      rw [Cardinal.mk_fin]
      exact_mod_cast (show 5 ≤ d+1 by omega))
    exact Group.isSolvable_of_isSolvable_injective hf
  let N := perfectResidual Q
  let : N.Characteristic := perfectResidual_characteristic
  let : Group.IsPerfect N := finite_perfectResidual_isPerfect
  have hN : N ≠ ⊥ := fun he => hsol (finite_perfectResidual_eq_bot_iff_solvable.mp he)
  exact ⟨N,inferInstance,hN,inferInstance⟩

/-- At prime half-width, the actual quadratic label quotient has a
nontrivial perfect normal subgroup acting irreducibly, supplied by the
literal wire permutation subgroup. -/
theorem canonical_rank_three_actual_perfect_normal {d : ℕ} (hd : 3 < d) (hp : d.Prime)
    {e : Bit} {ε : Bool} (G : GateLibrary)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace ε A d) :
    let Q := canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn
    Q ≤ TauCeti.QuadraticMap.orthogonalGroup A →
    (∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y) →
    ∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ Group.IsPerfect N ∧
      Representation.IsIrreducible ((labelRepresentation Q).comp N.subtype) := by
  intro Q hO hT
  obtain ⟨N,hN,hnN,hPerf⟩ := canonical_physical_perfect_residual hd G hP s hn
  let : N.Normal := hN
  let : Group.IsPerfect N := hPerf
  exact ⟨N,hN,hnN,hPerf,
    rank_three_prime_perfect_normal_restriction_irreducible hd hp A hA Q hO hT N hnN⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
