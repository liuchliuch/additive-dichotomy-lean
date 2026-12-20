import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRoot
import AdditiveDichotomyRebuild.NativeResidualAlmostSimpleOuter
import CFSG.LieType.Steinberg.CentralExt.PSpEvenMultiplier
import CFSG.RankThree.PerfectCover.HopfCentralCoversSetup

/-! The actual perfect lift of the indicated even symplectic socle
has trivial scalar kernel. Over the binary field the entire projective
group is the simple socle. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.Steinberg.CentralExt
open CFSG.RankThree.PerfectCover
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private theorem even_field_gcd {f : ℕ} (hf : 1 ≤ f) :
    Nat.gcd 2 (2^f-1) = 1 := by
  have he : Even ((2:ℕ)^f) := Nat.even_pow.2 ⟨even_two,by omega⟩
  exact Nat.coprime_two_left.mpr (Nat.Even.sub_odd Nat.one_le_two_pow he odd_one)

/-- Axiom Math's characteristic-two multiplier theorem applies to the
literal socle lift and the literal field of its natural symplectic model. -/
theorem psp_even_actual_perfect_lift
    {G : Type*} [Group G] (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {a f : ℕ} (ha : 2 ≤ a) (hf : 1 ≤ f) (hnf : a ≤ 3 → 2 ≤ f)
    (hK : LieModel K .PSp a 2 f) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 2^f ∧
      ∃ (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
        (b : StatedSp a F ≃* socleLift A),
        u.toMonoidHom.comp ((socleLiftProjection A).comp b.toMonoidHom) =
          QuotientGroup.mk' _ ∧
        Function.Injective (QuotientGroup.mk' (SymplecticHigher.spScalars a F)) := by
  obtain ⟨-,F,_,_,hF,⟨eF⟩⟩ := hK.statedClassicalModel (by decide)
  let u := e.trans eF
  let S := StatedSp a F
  let π := u.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := u.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker = (socleLiftProjection A).ker := by
    ext x
    exact u.map_eq_one_iff
  have hc : π.ker ≤ Subgroup.center (socleLift A) := by
    rw [hker]
    exact socleLiftProjection_ker_central A
  have : CharP F 2 := finite_field_prime_power_characteristic Nat.prime_two hf hF
  obtain ⟨-,⟨m⟩⟩ := SpClosed.psp_even_hopfMultiplier hF hf ha hnf
  have hM : Nat.card (griessHopfMultiplier (StatedProj S)) = 1 := by
    rw [Nat.card_congr m.toEquiv,hF,even_field_gcd hf]
    simpa only [Nat.card_zmod] using
      (Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 1) ≃ ZMod 1))
  have : Subsingleton (griessHopfMultiplier (StatedProj S)) :=
    (Nat.card_eq_one_iff_unique.mp hM).1
  have : Subsingleton (hopfMultiplier (StatedProj S)) := ⟨fun x y =>
    (hopfMultiplierEquivGriess (StatedProj S)).symm.injective (Subsingleton.elim _ _)⟩
  have : Group.IsPerfect (socleLift A) := socleLift_perfect A
  have hπbot : π.ker = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    apply Subgroup.mem_bot.mpr
    let y : π.ker := ⟨x,hx⟩
    obtain ⟨m₁,hm₁⟩ := hopfMultiplierToKer_surjective π hπ hc y
    obtain ⟨m₂,hm₂⟩ := hopfMultiplierToKer_surjective π hπ hc 1
    have he : y = 1 := hm₁.symm.trans ((congrArg _ (Subsingleton.elim m₁ m₂)).trans hm₂)
    exact congrArg Subtype.val he
  let p := MulEquiv.ofBijective π ⟨(MonoidHom.ker_eq_bot_iff π).mp hπbot,hπ⟩
  let q : S →* StatedProj S := QuotientGroup.mk' _
  have hZ : Nat.card (SymplecticHigher.spScalars a F) = 1 := by
    rw [card_spScalars_eq_gcd F (by omega),hF,even_field_gcd hf]
  have : Subsingleton (SymplecticHigher.spScalars a F) :=
    (Nat.card_eq_one_iff_unique.mp hZ).1
  have hqbot : q.ker = ⊥ := by
    rw [QuotientGroup.ker_mk']
    refine le_antisymm (fun x hx => ?_) bot_le
    apply Subgroup.mem_bot.mpr
    exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : SymplecticHigher.spScalars a F) 1)
  have hqinj : Function.Injective q := (MonoidHom.ker_eq_bot_iff q).mp hqbot
  let q₁ := MulEquiv.ofBijective q ⟨hqinj,QuotientGroup.mk'_surjective _⟩
  refine ⟨F,inferInstance,inferInstance,hF,u,q₁.trans p.symm,?_,hqinj⟩
  exact MonoidHom.ext fun x => p.apply_symm_apply (q₁ x)

/-- The original projective group of binary symplectic rank at least
three is its socle, by the Axiom outer-order bound. -/
theorem psp_binary_actual_projective_eq_socle
    {Q : Type} [Group Q] [Finite Q] (A : AlmostSimpleData Q)
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {a : ℕ} (ha : 3 ≤ a) (hK : LieModel K .PSp a 2 1) :
    A.simpleSubgroup = ⊤ := by
  obtain ⟨-, -, -, -, hout⟩ :=
    symplectic_model_outer_two_part_bound K a 2 1
      (hK.statedClassicalModel_of_ne_zero (by omega))
  have hout' := hout ha
  norm_num at hout'
  have hI : A.simpleSubgroup.index ∣ 1 := (index_dvd_card_outer A).trans (by
    change Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer A.simpleSubgroup) ∣ 1
    rw [Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv]
    exact Nat.dvd_one.mpr hout')
  exact Subgroup.index_eq_one.mp (Nat.dvd_one.mp hI)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
