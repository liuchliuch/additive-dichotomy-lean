import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicOuterBounds
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSporadic
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenF4
import CFSG.LieType.Chevalley.OrdinaryEOuterOrder
import CFSG.LieType.Chevalley.OddF4G2AutomorphismNormalForm
import CFSG.LieType.Chevalley.G2ThreeAutomorphismNormalForm
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogG2EvenAutomorphisms
import CFSG.LieType.Chevalley.TwistedE6NormalForm
import CFSG.LieType.Chevalley.GraphTwistedOuterTwoPart
import CFSG.LieType.Ree.SmallReeOuterThreeKernel
import CFSG.LieType.Ree.SmallReeModelSchreier
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogLargeReeModel
import CFSG.Blueprint.LieModelAPI

/-! The remaining intrinsic outer orders use the field quotients
of the actual pinned exceptional models. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.Assembly.LowTwoRank
open CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag
open CFSG.LocalAnalysis.ComponentInitial CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.UnbalancedCatalog
open NativePauliTransitiveCore CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open NativeFiniteFourthMomentAlmostSimple (titsProjectiveOrderBound)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private theorem card_outer_eq_card_of_normal_form {S X B : Type*} [Group S] [Group X] [Group B]
    (e : S ≃* X) (Θ : MulAut X →* B) (hS : Function.Surjective Θ)
    (hK : Θ.ker = inner X) : Nat.card (Outer S) = Nat.card B := by
  rw [Nat.card_congr (equivalence e).toEquiv]
  exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hK.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective Θ hS)).toEquiv

private theorem small_field_outer_dvd_six {m f : ℕ}
    (hm : m=f ∨ m=2*f ∨ m=3*f) : m ∣ 6*f := by
  rcases hm with rfl | rfl | rfl
  · exact dvd_mul_left _ _
  · exact Nat.mul_dvd_mul_right (by decide : 2 ∣ 6) _
  · exact Nat.mul_dvd_mul_right (by decide : 3 ∣ 6) _

private theorem card_outer_G2_dvd_six {S : Type} [Group S] {p f : ℕ}
    (h : ChevalleyExceptionalModel S .G2 p f) : Nat.card (Outer S) ∣ 6*f := by
  obtain ⟨⟨hp,hf,ha⟩,hM⟩ := h
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup .G2 hM
  apply small_field_outer_dvd_six
  rcases eq_or_ne p 3 with rfl | hp3
  · let : CharP K ReeTag.G2.prime := finite_field_prime_power_characteristic hp hf hK
    obtain ⟨-, -, ⟨Θ, -, hs, hker⟩, -⟩ := G2_three_exact_automorphism_normal_form hf K hK
    have he := card_outer_eq_card_of_normal_form e Θ hs hker
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod] at he
    exact Or.inr (Or.inl he)
  rcases eq_or_ne p 2 with rfl | hp2
  · have hf2 : 2 ≤ f := by
      by_contra hlt
      have he : f=1 := by omega
      subst f
      exact absurd ha.2 (by norm_num)
    obtain ⟨-,Θ,-,hs,hker,-⟩ := even_G2_exact_automorphism_normal_form hf2 K hK
    exact Or.inl ((card_outer_eq_card_of_normal_form e Θ hs hker).trans
      (card_ringAut_and_isCyclic hp K hK).1)
  · obtain ⟨-,Θ,-,hs,hker,-⟩ := odd_F4_and_nonexceptional_G2_automorphism_normal_form
      hp hp2 hf K hK .G2 (Or.inr ⟨rfl,hp3⟩)
    exact Or.inl ((card_outer_eq_card_of_normal_form e Θ hs hker).trans
      (card_ringAut_and_isCyclic hp K hK).1)

theorem card_odd_outer_F4_dvd_six {S : Type} [Group S] {p f : ℕ}
    (hp2 : p ≠ 2) (h : ChevalleyExceptionalModel S .F4 p f) :
    Nat.card (Outer S) ∣ 6*f := by
  obtain ⟨⟨hp,hf,-⟩,hM⟩ := h
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup .F4 hM
  obtain ⟨-,Θ,-,hs,hker,-⟩ := odd_F4_and_nonexceptional_G2_automorphism_normal_form
    hp hp2 hf K hK .F4 (Or.inl rfl)
  exact small_field_outer_dvd_six (Or.inl ((card_outer_eq_card_of_normal_form e Θ hs hker).trans
    (card_ringAut_and_isCyclic hp K hK).1))

private theorem even_outer_F4_excludes_nearSinger {S : Type} [Group S] {d f r : ℕ}
    (hd : 16 ≤ d) (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hLarge : 2*d < r)
    (h : ChevalleyExceptionalModel S .F4 2 f)
    (hSp : Nat.card S ∣ Nat.card (StatedSp d (ZMod 2))) :
    ¬ r ∣ Nat.card (Outer S) := by
  have hf := h.1.2.1
  have hCard := (card_chevalleyExceptionalModel_untwisted h).2.1 rfl
  obtain ⟨u,hu⟩ := exists_isPrimitivePrimeDivisor (k := 12*f) (by omega) (by omega)
  have hu' : u ∣ (2^f)^12-1 := by simpa only [←pow_mul,Nat.mul_comm f 12] using hu.dvd
  have huS : u ∣ Nat.card S := by
    rw [hCard,CFSG.Open.ordF4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hu' _) _) _) _
  have hfm := primitive_even_index_le (by omega) hu (huS.trans hSp)
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup .F4 h.2
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two hf hK
  rw [Nat.card_congr (equivalence e).toEquiv]
  intro hDiv
  rcases hr.prime.dvd_mul.mp (hDiv.trans (outer_F4_divides_rank_one_bound hK)) with h24 | hp
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 24) (by omega) h24
  · rcases hr.prime.dvd_mul.mp (hr.prime.dvd_of_dvd_pow hp) with hu' | hF
    · rcases hr.prime.dvd_mul.mp hu' with h₂ | hPer
      · exact hr.ne_two (by omega) ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
          (hr.prime.dvd_of_dvd_pow h₂))
      · have he := (hr.dvd_sub_one_iff (by omega) (f*2)).mp (by simpa only [pow_mul] using hPer)
        have := Nat.le_of_dvd (by omega : 0 < f*2) he
        omega
    · exact Nat.not_dvd_of_pos_of_lt hf (by omega) hF

theorem card_outer_ordinary_E_dvd_six {S : Type} [Group S] {p f : ℕ}
    {τ : Tag} (ht : τ = .E6 ∨ τ = .E7 ∨ τ = .E8)
    (hp : p.Prime) (hf : 1 ≤ f) (h : UntwistedChevalleyModel S τ (p^f)) :
    Nat.card (Outer S) ∣ 6*f := by
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup τ h
  rw [Nat.card_congr (equivalence e).toEquiv]
  rcases ht with rfl | rfl | rfl
  · exact (ordinary_E_outer_order_Cartan_divisor .E6 (by simp) hp hf K hK 3 2 (by simp)).1
  · exact ((ordinary_E_outer_order_Cartan_divisor .E7 (by simp) hp hf K hK 2 1 (by simp)).1).trans
      (Nat.mul_dvd_mul_right (by decide : 2*1 ∣ 6) f)
  · exact ((ordinary_E_outer_order_Cartan_divisor .E8 (by simp) hp hf K hK 1 1 (by simp)).1).trans
      (Nat.mul_dvd_mul_right (by decide : 1*1 ∣ 6) f)

private theorem twisted_E6_large_outer_prime_dvd_field {S : Type} [Group S] {p f r : ℕ}
    (hr : r.Prime) (hr3 : 3 < r) (h : ChevalleyExceptionalModel S .twistedE6 p f)
    (hDiv : r ∣ Nat.card (Outer S)) : r ∣ f := by
  have hp := h.1.1
  have hf := h.1.2.1
  obtain ⟨K,_,_,σ,hK,hσ,⟨e⟩⟩ := exists_mulEquiv_graphFixedRootGroup_card .E6 hp hf h.2
  classical
  change Nat.card K = (p^f)^2 at hK
  have hK' : Nat.card K = p ^ (2 * f) := by rw [hK, ← pow_mul, Nat.mul_comm f 2]
  obtain ⟨hcardA, -⟩ := card_ringAut_and_isCyclic hp K hK'
  obtain ⟨-, -, -, -, -, -, -, -, ⟨Θ, -, hsurj, hker, -, hcube, -⟩, -⟩ :=
    twisted_E6_all_characteristic_exact_automorphism_normal_form hp hf K hK σ hσ
  have hle : CFSG.ComponentClassification.OuterAutomorphisms.inner
      (twistedE6RootGroup K σ) ≤ Θ.ker := by
    rw [hker]
    exact le_sup_left
  let Φ : Outer (twistedE6RootGroup K σ) →* RingAut K :=
    QuotientGroup.lift (CFSG.ComponentClassification.OuterAutomorphisms.inner
      (twistedE6RootGroup K σ)) Θ hle
  have hΦsurj : Function.Surjective Φ := fun y => by
    obtain ⟨α, rfl⟩ := hsurj y
    exact ⟨α, QuotientGroup.lift_mk _ hle α⟩
  have hcube' : ∀ x ∈ Φ.ker, x ^ 3 = 1 := by
    intro x hx
    rw [QuotientGroup.ker_lift, hker] at hx
    obtain ⟨α, hα, rfl⟩ := hx
    have h3 := hcube (QuotientGroup.mk ⟨α, hα⟩)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.coe_pow] at h3
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact h3
  have : Finite (Outer (twistedE6RootGroup K σ)) := by
    have : Finite (MulAut (twistedE6RootGroup K σ)) := MulEquiv.finite_left
    infer_instance
  have hcard : Nat.card (Outer (twistedE6RootGroup K σ)) = Nat.card Φ.ker * (2*f) := by
    rw [← Subgroup.card_mul_index Φ.ker,Subgroup.index_ker,MonoidHom.range_eq_top.2 hΦsurj,
      Subgroup.card_top,hcardA]
  rw [Nat.card_congr (equivalence e).toEquiv,hcard] at hDiv
  rcases hr.dvd_mul.mp hDiv with hP | hP
  · let : Fact r.Prime := ⟨hr⟩
    obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := Φ.ker) r hP
    have hPow : a^3=1 := Subtype.ext (by simpa using hcube' a a.property)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hr3 (ha ▸ orderOf_dvd_of_pow_eq_one hPow)).elim
  · exact (hr.dvd_mul.mp hP).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

private theorem card_outer_triality_dvd_six {S : Type} [Group S] {p f : ℕ}
    (h : ChevalleyExceptionalModel S .trialityD4 p f) : Nat.card (Outer S) ∣ 6*f := by
  have hp := h.1.1
  have hf := h.1.2.1
  obtain ⟨K,_,_,σ,hK,hσ,⟨e⟩⟩ := exists_mulEquiv_graphFixedRootGroup_card .D4 hp hf h.2
  apply small_field_outer_dvd_six
  refine Or.inr (Or.inr ?_)
  rcases eq_or_ne p 2 with rfl | hp2
  · obtain ⟨-, -, ⟨Θ, -, hs, hk, -⟩, -, hCard, -⟩ :=
      even_triality_exact_automorphism_normal_form hf K hK σ hσ
    exact (card_outer_eq_card_of_normal_form e Θ hs hk).trans hCard
  · obtain ⟨-, -, ⟨Θ, -, hs, hk, -⟩, -, hCard, -⟩ :=
      odd_triality_exact_automorphism_normal_form hp hp2 hf K hK σ hσ
    exact (card_outer_eq_card_of_normal_form e Θ hs hk).trans hCard

private theorem small_ree_outer_prime_dvd_field {S : Type} [Group S] [Finite S]
    {p f r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (h : ReeTitsModel S .twistedG2 p f)
    (hDiv : r ∣ Nat.card (Outer S)) : r ∣ f := by
  have hh := small_Ree_model_Schreier S p f h
  have hp := hh.2.2.1
  obtain ⟨hadm,a,hfa,K,_,_,hK,hE⟩ := h
  subst p
  have ha : 1 ≤ a := by have := hadm.2.2.2.2.2; omega
  let : CharP K ReeTag.G2.prime :=
    finite_field_prime_power_characteristic Nat.prime_three (by omega) hK
  obtain ⟨e⟩ := hh.2.2.2.2 a K hfa hK hE
  have hK' : Nat.card K = 3^(2*a+1) := hfa ▸ hK
  obtain ⟨-, -, -, ⟨R,χ,hR,hχ,-,hThree,-⟩, -, -⟩ :=
    small_Ree_outer_three_kernel_field_complement a ha K hK'
  have hSurj : Function.Surjective χ := fun s => ⟨_,hχ s⟩
  have hCard := Subgroup.card_mul_index χ.ker
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hSurj,Subgroup.card_top,
    (card_ringAut_and_isCyclic Nat.prime_three K hK).1,hR] at hCard
  rw [Nat.card_congr (equivalence e).toEquiv,←hCard] at hDiv
  rcases hr.dvd_mul.mp hDiv with hBad | hGood
  · obtain ⟨u,hu⟩ := isPGroup_iff_card_dvd_pow.mp hThree
    have he := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow (hBad.trans hu))
    omega
  · exact hGood

/-- A prime greater than twice the binary half-rank cannot occur as
an outer prime of any concrete exceptional factor. -/
theorem intrinsic_exceptional_outer_excludes_large_prime {S : Type} [Group S] [Finite S]
    {t : StatedLieTag} {n p f d r : ℕ}
    (hd : 16 ≤ d) (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hrd : 2*d < r)
    (hTits : titsProjectiveOrderBound < d)
    (m : LieModel S t n p f) (ht : t ∉ classicalTags)
    (hSp : Nat.card S ∣ Nat.card (StatedSp d (ZMod 2))) :
    ¬ r ∣ Nat.card (Outer S) := by
  have hf : f ≤ 2*d := by
    by_cases he : p=2
    · subst p
      exact even_intrinsic_field_bound (by omega) m hSp
    · exact odd_intrinsic_field_bound he m hSp
  have hf0 := m.admissible.2.1
  have noF := Nat.not_dvd_of_pos_of_lt hf0 (show f < r by omega)
  have noSix (h : Nat.card (Outer S) ∣ 6*f) : ¬ r ∣ Nat.card (Outer S) := by
    intro hD
    rcases hr.prime.dvd_mul.mp (hD.trans h) with h6 | hF
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 6) (by omega) h6
    · exact noF hF
  cases t with
  | PSL | PSU | PSp | POmegaOdd | POmegaPlus | POmegaMinus => exact (ht (by decide)).elim
  | G2 => exact noSix (card_outer_G2_dvd_six (m.chevalleyExceptionalModel (by decide)))
  | F4 =>
    by_cases hp : p=2
    · subst p
      exact even_outer_F4_excludes_nearSinger hd hr hrd (m.chevalleyExceptionalModel (by decide)) hSp
    · exact noSix (card_odd_outer_F4_dvd_six hp (m.chevalleyExceptionalModel (by decide)))
  | E6 => exact noSix (card_outer_ordinary_E_dvd_six (Or.inl rfl)
      m.admissible.1 hf0 (m.chevalleyExceptionalModel (by decide)).2)
  | E7 => exact noSix (card_outer_ordinary_E_dvd_six (Or.inr (Or.inl rfl))
      m.admissible.1 hf0 (m.chevalleyExceptionalModel (by decide)).2)
  | E8 => exact noSix (card_outer_ordinary_E_dvd_six (Or.inr (Or.inr rfl))
      m.admissible.1 hf0 (m.chevalleyExceptionalModel (by decide)).2)
  | twistedE6 => exact fun h => noF (twisted_E6_large_outer_prime_dvd_field hr.prime (by omega)
      (m.chevalleyExceptionalModel (by decide)) h)
  | trialityD4 => exact noSix (card_outer_triality_dvd_six (m.chevalleyExceptionalModel (by decide)))
  | twistedB2 => exact fun h => noF (h.trans
      (CFSG.LieType.Suzuki.Suzuki_model_and_perfect_cover_outer_cyclicity.{0} S p f m.suzukiModel.2).1.2.1)
  | twistedF4 =>
    obtain ⟨-, -, -, -, hOuter, -, -⟩ :=
      large_Ree_model_field_outer_group_and_inner_involutions S p f (m.reeTitsModel (by decide)).2
    rw [hOuter]
    exact noF
  | twistedG2 => exact fun h => noF (small_ree_outer_prime_dvd_field hr.prime (by omega)
      (m.reeTitsModel (by decide)).2 h)
  | Tits =>
    let : Finite (MulAut S) := Finite.of_injective
      (fun a : MulAut S => (a : S → S)) DFunLike.coe_injective
    have he := autOrder_le_tits_bound ((m.reeTitsModel (by decide)).2)
    have hO : Nat.card (Outer S) ≤ Nat.card (MulAut S) :=
      Nat.card_le_card_of_surjective
        (QuotientGroup.mk' (CFSG.ComponentClassification.OuterAutomorphisms.inner S))
        (QuotientGroup.mk'_surjective _)
    exact Nat.not_dvd_of_pos_of_lt Nat.card_pos (by omega : Nat.card (Outer S) < r)

theorem intrinsic_lie_outer_excludes_large_prime {S : Type} [Group S] [Finite S]
    {t : StatedLieTag} {n p f d r : ℕ}
    (hd : 16 ≤ d) (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hrd : 2*d < r)
    (hTits : titsProjectiveOrderBound < d)
    (m : LieModel S t n p f) (hSp : Nat.card S ∣ Nat.card (StatedSp d (ZMod 2))) :
    ¬ r ∣ Nat.card (Outer S) := by
  by_cases ht : t ∈ classicalTags
  · exact intrinsic_classical_outer_excludes_large_prime (by omega) hr.prime hrd m ht hSp
  · exact intrinsic_exceptional_outer_excludes_large_prime hd hr hrd hTits m ht hSp

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
