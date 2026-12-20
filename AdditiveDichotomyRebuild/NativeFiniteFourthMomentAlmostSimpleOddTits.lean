import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleProjective
import CFSG.Blueprint.Catalog
import CFSG.LieType.Ree.TitsGeneratorData

/-! A fourth-moment obstruction for the fixed Tits family using the actual
defining F4 model in the Axiom CFSG catalog. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple
open CFSG.Blueprint CFSG.Blueprint.Chevalley
open scoped BigOperators

noncomputable section

/-- Number of matrices in the defining (52)-dimensional (F_4) model
over the two-element field. -/
def titsDefiningMatrixBound : ℕ := 2 ^ (52 * 52)

/-- A uniform bound for every almost-simple group with the Tits socle. -/
def titsProjectiveOrderBound : ℕ :=
  Nat.card (Fin titsDefiningMatrixBound → Fin titsDefiningMatrixBound)

/-- Axiom's Tits model is a quotient of a subgroup of the actual
(52)-dimensional defining matrix group over the two-element field. -/
theorem card_tits_socle_le {K : Type} [Group K] [Finite K]
    {p f : ℕ} (h : ReeTitsModel K .Tits p f) :
    Nat.card K ≤ titsDefiningMatrixBound := by
  classical
  obtain ⟨⟨-, -, -, hp, hf1⟩, a, hfa, hmodel⟩ := h
  subst p
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := hmodel
  have hF2 : Nat.card F = 2 := by rw [hF, hf1, pow_one]
  let H := reeFixedGroup Tag.F4 F reeF4Perm
    (fun i => if i ∈ reeF4Long then 2 ^ a else 2 ^ (a + 1))
  let J := Label Tag.F4
  have hJ : Nat.card J = 52 := by
    rw [Nat.card_eq_fintype_card]
    exact CFSG.LieType.Ree.ReeTag.card_label_F4
  let b : Module.Basis J F (RootModule Tag.F4 F) := Finsupp.basisSingleOne
  let mat : ModGL Tag.F4 F → Matrix J J F := fun g =>
    LinearMap.toMatrix b b (g : Module.End F (RootModule Tag.F4 F))
  have hmat : Function.Injective mat := by
    intro g g' hgg'
    exact Units.ext ((LinearMap.toMatrix b b).injective hgg')
  let : Finite (ModGL Tag.F4 F) := Finite.of_injective mat hmat
  have hQ := Nat.card_le_card_of_surjective
    (QuotientGroup.mk' (Subgroup.center ↥⁅H, H⁆)) QuotientGroup.mk_surjective
  have hG := Nat.card_le_card_of_injective (⁅H, H⁆.subtype) (⁅H, H⁆.subtype_injective)
  have hM := Nat.card_le_card_of_injective mat hmat
  have hMatCard : Nat.card (Matrix J J F) = titsDefiningMatrixBound := by
    change Nat.card (J → J → F) = _
    rw [Nat.card_fun, Nat.card_fun, hJ, hF2, ← pow_mul]
    rfl
  change Nat.card (DerivedCentralQuotient H) ≤ Nat.card ↥⁅H, H⁆ at hQ
  rw [Nat.card_congr e.toEquiv]
  exact hQ.trans (hG.trans (hM.trans_eq hMatCard))

private theorem card_self_maps_le {K : Type} [Finite K] [Nonempty K] (B : ℕ)
    (h : Nat.card K ≤ B) : Nat.card (K → K) ≤ Nat.card (Fin B → Fin B) := by
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin]
  exact (Nat.pow_le_pow_right Nat.card_pos h).trans (Nat.pow_le_pow_left h _)

/-- Faithful conjugation in the actual socle gives a uniform bound on
the order of the projective group. -/
theorem projective_order_le_tits_bound {Q : Type*} [Group Q] [Finite Q]
    (A : AlmostSimpleData Q) {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {p f : ℕ} (h : ReeTitsModel K .Tits p f) :
    Nat.card Q ≤ titsProjectiveOrderBound := by
  let : Finite K := Finite.of_equiv A.simpleSubgroup e.toEquiv
  let c : Q →* MulAut K := (MulAut.congr e).toMonoidHom.comp
    (@MulAut.conjNormal Q _ A.simpleSubgroup A.minimalNormal.1)
  have hc : Function.Injective c := (MulAut.congr e).injective.comp A.conjugation_injective
  let : Finite (MulAut K) :=
    Finite.of_injective (fun g : MulAut K => (g : K → K)) DFunLike.coe_injective
  have hK := card_tits_socle_le h
  refine (Nat.card_le_card_of_injective c hc).trans ?_
  refine (Nat.card_le_card_of_injective (fun g : MulAut K => (g : K → K))
    DFunLike.coe_injective).trans ?_
  exact card_self_maps_le titsDefiningMatrixBound hK

/-- The Tits socle is excluded at every degree beyond one fixed
cutoff in either of the fourth-moment applications. -/
theorem no_tits_socle_of_small_fourth_moment {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : 4 * titsProjectiveOrderBound < Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K) {p f : ℕ}
    (h : ReeTitsModel K .Tits p f) : False := by
  have hdpos : 0 < Fintype.card ι := by omega
  let : Nonempty ι := Fintype.card_pos_iff.mp hdpos
  let Q := G ⧸ Subgroup.center G
  have hQpos : 0 < (Nat.card Q : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hstrict : Fintype.card ι ^ 4 < 4 * Nat.card Q := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hM).trans_lt
      (mul_lt_mul_of_pos_right hM hQpos)
  have hb := projective_order_le_tits_bound A e h
  have hp : Fintype.card ι ≤ Fintype.card ι ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hdpos (by decide : 1 ≤ 4)
  exact (not_lt_of_ge ((Nat.mul_le_mul_left 4 hb).trans (hd.le.trans hp))) hstrict

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
