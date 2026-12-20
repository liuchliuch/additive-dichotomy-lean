import AdditiveDichotomyRebuild.NativeFiniteFourthMomentG2RootWeights
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUCover
import CFSG.LieType.Chevalley.ExceptionalG2F4ModelSchreier
import CFSG.LieType.Steinberg.CentralExt.G2Multiplier
import CFSG.LieType.SemisimpleCentralizers.HeldLangCoverLift

/-! The weight lower bound applies to the original finite unitary
representation, using Axiom Math's section of the actual (G_2) layer. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial CFSG.LieType.SemisimpleCentralizers.HeldLang
open NativeResidualAlmostSimple NativeResidualMultiTensorCoordinatesLiftProduct Module

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- A perfect central layer is the original (G_2) model when the field
size is at least five. The section projects to the specified model. -/
theorem g2_actual_lift_model {G : Type} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {p f : ℕ}
    (hq : 5 ≤ p^f) (h : LieModel A.simpleSubgroup .G2 0 p f) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p^f ∧
      ∃ (e : A.simpleSubgroup ≃* adjointGroup .G2 K)
        (B : adjointGroup .G2 K ≃* socleLift A),
        ∀ x, e (socleLiftProjection A (B x)) = x := by
  have hModel : UntwistedChevalleyModel A.simpleSubgroup .G2 (p^f) :=
    (h.chevalleyExceptionalModel (by decide)).2
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup .G2 hModel
  let π := e.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := e.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker = (socleLiftProjection A).ker := by
    ext x
    exact e.map_eq_one_iff
  have hC : π.ker ≤ Subgroup.center (socleLift A) := by
    rw [hker]
    exact socleLiftProjection_ker_central A
  have hqK : 5 ≤ Nat.card K := hK.symm ▸ hq
  obtain ⟨b,hb,hbs⟩ := exists_surjective_lift (MonoidHom.id _) π
    Function.surjective_id hπ hC (socleLift_perfect A)
    (fun _ _ _ φ hφ hc => CFSG.LieType.Steinberg.CentralExt.AdjointClosed.g2_exists_section_of_central
      hqK hφ hc)
  have hbi : Function.Injective b := fun x y he => by
    simpa only [hb,MonoidHom.id_apply] using congrArg π he
  exact ⟨K,inferInstance,inferInstance,hK,e,MulEquiv.ofBijective b ⟨hbi,hbs⟩,hb⟩

/-- At the actual projective socle in characteristic different from
three, the representation of the original almost-simple image has
degree at least (q^2(q-1)). -/
theorem degree_lower_actual_g2
    {G ι : Type} [Group G] [Finite G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {p f : ℕ}
    (hp3 : p ≠ 3) (hq : 5 ≤ p^f) (h : LieModel A.simpleSubgroup .G2 0 p f) :
    (p^f)^2*(p^f-1) ≤ Fintype.card ι := by
  obtain ⟨K,_,_,hK,e,B,hB⟩ := g2_actual_lift_model A hq h
  letI : CharP K p := finite_field_prime_power_characteristic h.admissible.1 h.admissible.2.1 hK
  have h3 : (3:K) ≠ 0 := by
    intro he
    have hd := (CharP.cast_eq_zero_iff K p 3).mp (by exact_mod_cast he)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq h.admissible.1 Nat.prime_three).mp hd)
  let σ := (MultiplicityBellForms.representation ρ).comp
    ((socleLift A).subtype.comp B.toMonoidHom)
  have hσ : Function.Injective σ := by
    intro x y he
    apply B.injective
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective he
  have hn : σ (g2Root 7 (1:K)) ≠ 1 := by
    intro he
    have hx := hσ (he.trans σ.map_one.symm)
    rw [← g2Root_zero 7] at hx
    exact one_ne_zero (g2Root_injective (by decide) hx)
  simpa only [hK,Module.finrank_fintype_fun_eq_card] using
    degree_lower_g2_of_nontrivial_highest_root h.admissible.1 h3 σ hn

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
