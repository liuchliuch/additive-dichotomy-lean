import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOddSocle
import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimitiveRank
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSporadic
import CFSG.Blueprint.LieModelAPI

/-! The actual rank-three primitive prime excludes the fixed catalogue
models beyond the uniform bounds on their automorphism groups. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open GateSemantics NativePauliTransitiveCore
open NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.Blueprint CFSG.Open CFSG.Timmesfeld CFSG.Blueprint.NativeSporadic
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsProjectiveOrderBound)

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The actual quadratic orbit forces the automorphism group order of
a faithfully acted-on normal subgroup to exceed twice the prime rank. -/
theorem canonical_rank_three_socle_aut_order_gt
    {k : ℕ} (hk : 4 ≤ k) (hp : (k+1).Prime) {ε : Bool}
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N))) :
    2*(k+1) < Nat.card (MulAut N) := by
  let Q := canonicalLabelQuotient s u hn
  let : Finite Q := Finite.of_surjective (canonicalLabelProjection s u hn)
    (canonicalLabelProjection_surjective s u hn)
  let : Finite N := Subtype.finite
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  have h6 : k+1 ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
  obtain ⟨r,hr,-,hord,hrAut⟩ := canonical_rank_three_socle_orbit_prime hk h6 A hA s u hn hO hU hm N hfaith
  have hro : 2*(k+1) < r := by
    have hOdd := hp.odd_of_ne_two (by omega)
    rcases hord with he | he
    · exact prime_gt_double_of_primitive_rank_order hOdd (by omega) dvd_rfl
        ⟨hr,Bang.primitive_of_orderOf he⟩
    · exact prime_gt_double_of_primitive_rank_order hOdd (by omega) (dvd_mul_left (k+1) 2)
        ⟨hr,Bang.primitive_of_orderOf he⟩
  exact hro.trans_le (Nat.le_of_dvd Nat.card_pos hrAut)

/-- Both fixed sporadic and Tits models are excluded on the same actual
rank-three normal subgroup above their catalogue cardinality cutoffs. -/
theorem canonical_rank_three_no_fixed_socles
    {k : ℕ} (hk : 4 ≤ k) (hp : (k+1).Prime) {ε : Bool}
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N)))
    (hlarge : max sporadicProjectiveOrderBound titsProjectiveOrderBound < k+1) :
    ¬ SporadicRep N ∧ ∀ n p f, ¬ LieModel N .Tits n p f := by
  let Q := canonicalLabelQuotient s u hn
  let : Finite Q := Finite.of_surjective (canonicalLabelProjection s u hn)
    (canonicalLabelProjection_surjective s u hn)
  let : Finite N := Subtype.finite
  have hAut := canonical_rank_three_socle_aut_order_gt hk hp A hA s u hn hO hU hm N hfaith
  obtain ⟨hSpor,hTits⟩ := max_lt_iff.mp hlarge
  exact ⟨fun h => (by have := autOrder_le_sporadic_bound h; omega), fun _ _ _ h => by
    have := autOrder_le_tits_bound (h.reeTitsModel (by decide)).2
    omega⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
