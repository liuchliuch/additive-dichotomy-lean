import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleProjective
import CFSG.Blueprint.NativeSporadic

/-! At most the finite set of sporadic automorphism orders can occur
on an actual almost-simple sporadic projective image. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open CFSG.Blueprint.NativeSporadic
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A common bound constructed from Axiom CFSG's twenty-six concrete
sporadic group models. -/
def sporadicProjectiveOrderBound : ℕ :=
  ∑ s : TauCeti.SporadicName, Nat.card (MulAut (Carrier s))

/-- The actual projective group embeds in the automorphism group of
its stated sporadic simple model. -/
theorem projective_order_le_sporadic_bound {Q : Type*} [Group Q] [Finite Q]
    (A : AlmostSimpleData Q) {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    (h : SporadicRep K) :
    Nat.card Q ≤ sporadicProjectiveOrderBound := by
  classical
  obtain ⟨s, ⟨e'⟩⟩ := h
  let c : A.simpleSubgroup ≃* Carrier s := e.trans e'
  let a : Q →* MulAut (Carrier s) :=
    (MulAut.congr c).toMonoidHom.comp
      (@MulAut.conjNormal Q _ A.simpleSubgroup A.minimalNormal.1)
  have hi : Function.Injective a := (MulAut.congr c).injective.comp A.conjugation_injective
  let : Finite (Carrier s) := Finite.of_equiv A.simpleSubgroup c.toEquiv
  let : Finite (MulAut (Carrier s)) :=
    Finite.of_injective (fun f : MulAut (Carrier s) => (f : Carrier s → Carrier s)) DFunLike.coe_injective
  refine (Nat.card_le_card_of_injective a hi).trans ?_
  unfold sporadicProjectiveOrderBound
  exact Finset.single_le_sum (f := fun t : TauCeti.SporadicName => Nat.card (MulAut (Carrier t)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

/-- A single cutoff rules out every sporadic simple socle, for both
unitary and form-preserving fourth moments below four. -/
theorem no_sporadic_socle_of_small_fourth_moment
    {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : 4 * sporadicProjectiveOrderBound < Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K) (h : SporadicRep K) : False := by
  have hdpos : 0 < Fintype.card ι := by omega
  let : Nonempty ι := Fintype.card_pos_iff.mp hdpos
  let Q := G ⧸ Subgroup.center G
  have hQpos : 0 < (Nat.card Q : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hstrict : Fintype.card ι ^ 4 < 4 * Nat.card Q := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hM).trans_lt
      (mul_lt_mul_of_pos_right hM hQpos)
  have hb := projective_order_le_sporadic_bound A e h
  have hp : Fintype.card ι ≤ Fintype.card ι ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hdpos (by decide : 1 ≤ 4)
  exact (not_lt_of_ge ((Nat.mul_le_mul_left 4 hb).trans (hd.le.trans hp))) hstrict

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
