import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpThreeMomentTwo
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpThreeRootInversion
import AdditiveDichotomyRebuild.NativeResidualAlmostSimpleOuter
import CFSG.LocalAnalysis.ComponentInitial.SymplecticPerfectCoverOuterPrime

/-! The actual prime-three moment-two projective action has no outer
extension of its symplectic socle. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.RankThree.Classical
open CFSG.RankThree.PartOne.KCSpFull CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open Representation Module
open scoped Matrix
noncomputable section
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

private theorem degree_lt_two_root_degree {a d : ℕ} (ha : 3 ≤ a)
    (h : 2*(d : ℤ)=(3 : ℤ)^a+1 ∨ 2*(d : ℤ)=(3 : ℤ)^a-1) :
    d < 2*3^(a-1) := by
  have hq : (1 : ℤ) < (3 : ℤ)^(a-1) := by
    exact_mod_cast (show 1 < (3 : ℕ)^(a-1) from
      Nat.one_lt_pow (by omega) (by decide))
  have hp : (3 : ℤ)^a = 3*(3 : ℤ)^(a-1) := by
    conv_lhs => rw [show a = (a-1)+1 by omega]
    rw [pow_succ']
  have hd : (d : ℤ) < 2*(3 : ℤ)^(a-1) := by
    rcases h with h|h <;> rw [hp] at h <;> omega
  exact_mod_cast hd

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The actual projective group of a rank-at-least-three prime-three
symplectic socle at fourth moment two equals its simple socle. -/
theorem psp_three_moment_two_socle_eq_top
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a : ℕ} (ha : 3 ≤ a)
    (hK : LieModel K .PSp a 3 1) : A.simpleSubgroup = ⊤ := by
  classical
  have hdeg : Fintype.card ι < 2*3^(a-1) :=
    degree_lt_two_root_degree ha (psp_three_moment_two_exact_degree ρ hρ hd hm A e ha hK)
  have : NeZero a := ⟨by omega⟩
  have : A.simpleSubgroup.Normal := A.minimalNormal.1
  obtain ⟨F, _, _, hF, u, b, _, hb, _, _, htr⟩ :=
    psp_original_long_root_transport_with_action A e ha (Or.inl rfl) hK
  let : Fintype F := Fintype.ofFinite F
  have hFc : Fintype.card F = 3 := Fintype.card_eq_nat_card.trans hF
  have : CharP F 3 := finite_field_prime_power_characteristic (by decide : Nat.Prime 3)
    (k := 1) le_rfl (by simpa using hF)
  let i : Fin a ⊕ Fin a := Sum.inl ⟨0, by omega⟩
  let v : LongRootSpace a F := Pi.single i 1
  have hv : v ≠ 0 := by
    intro h
    have he := congrFun h i
    simp [v] at he
  obtain ⟨P,_,_,hP,hPcard,f,c,_,_,hvc⟩ :=
    statedSp_point_radical_center_parameter (by omega : 2 ≤ a)
      (by decide : Nat.Prime 3) (by decide) hF hv
  let β := (socleLift A).subtype.comp b
  let α := β.comp f
  let z := c 1
  let x := β (spTransvection v 1)
  have hx : α z.val = x := by
    change β (f (c 1).val) = _
    rw [hvc]
  let R := MultiplicityBellForms.representation ρ
  have hzc : R (α z.val) ≠ 1 := by
    rw [hx]
    intro he
    have hm' : (ρ x).val = 1 := by
      apply Matrix.toLin'.injective
      change R x = Matrix.toLin' (1 : Matrix ι ι ℂ)
      rw [Matrix.toLin'_one, ← Module.End.one_eq_id]
      exact he
    have hx1 : x=1 := hρ (Subtype.ext (by rw [map_one]; exact hm'))
    have hnon := odd_long_root_noncentral (by decide : Nat.Prime 3) (by decide)
      (by omega) A u b hb hv
    apply hnon
    change x ∈ Subgroup.center G
    rw [hx1]
    exact Subgroup.one_mem _
  apply top_unique
  intro q _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
  obtain ⟨D,hact,hD⟩ := htr g
  let m := (multiplier a F D)⁻¹
  have hsquare : IsSquare (multiplier a F D : F) := by
    have hm2 : (m : F)^2=1 := by
      simpa only [hFc, show 3-1=2 by decide] using
        FiniteField.pow_card_sub_one_eq_one (m : F) m.ne_zero
    have hcase : (m : F)=1 ∨ (m : F)=-1 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [one_pow] using hm2)
    rcases hcase with hm1|hm1
    · have he : multiplier a F D = 1 := inv_eq_one.mp (Units.ext hm1 : m = 1)
      refine ⟨(1 : F), ?_⟩
      simp [he]
    · exfalso
      let w := gspNatural D v
      have hw : w≠0 := by
        intro h
        exact hv ((gspNatural D).injective (h.trans (map_zero _).symm))
      obtain ⟨s,hs⟩ := exists_smul_eq_point (SpPoint.ofVec w hw) (SpPoint.ofVec v hv)
      have hmem : spAct s w ∈ Submodule.span F {v} := by
        change spAct s w ∈ (SpPoint.ofVec v hv).line
        rw [← hs]
        exact Submodule.mem_map_of_mem (show w ∈ (SpPoint.ofVec w hw).line from
          (line_ofVec w hw).symm ▸ Submodule.mem_span_singleton_self _)
      obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hmem
      have hk0 : k≠0 := by
        intro h
        apply hw (spAct_injective s ?_)
        rw [map_zero, ← hk, h, zero_smul]
      have hk2 : k*k=1 := by
        simpa only [hFc, show 3-1=2 by decide, pow_two] using
          FiniteField.pow_card_sub_one_eq_one k hk0
      have hsconj :
          β s * β (spTransvection w (-1)) * (β s)⁻¹ = β (spTransvection v (-1)) := by
        have he := congrArg β (CFSG.RankThree.PartOne.CTP.spTransvection_conj s w (-1))
        rw [map_mul,map_mul,map_inv,
          show spEnd s w = spAct s w from rfl, ← hk,
          CFSG.RankThree.PartOne.CTP.spTransvection_smul,hk2,one_mul] at he
        exact he
      have hgconj : g*x*g⁻¹ = β (spTransvection w (-1)) := by
        have he := hD v 1
        change g*x*g⁻¹ = β (spTransvection w ((m : F)*1)) at he
        simpa only [mul_one,hm1] using he
      have hinv : (β s*g)*x*(β s*g)⁻¹ = x⁻¹ := by
        calc
          _ = β s*(g*x*g⁻¹)*(β s)⁻¹ := by group
          _ = β (spTransvection v (-1)) := by rw [hgconj,hsconj]
          _ = x⁻¹ := by simp only [x, ← spTransvection_inv, map_inv]
      have hbound := three_extraspecial_inversion_degree_lower_bound hP hPcard R α z hzc
        (g := β s*g) (by simpa only [hx] using hinv)
      have ht : 2*3^(a-1) ≤ Fintype.card ι := by
        simpa only [Module.finrank_fintype_fun_eq_card] using hbound
      exact hdeg.not_ge ht
  have hinner := conjAut_mem_inner_of_isSquare hsquare
  have hactual :
      MulAut.conjNormal (H := A.simpleSubgroup) (QuotientGroup.mk' (Subgroup.center G) g) ∈
        NativeResidualAlmostSimpleOuter.Inner A.simpleSubgroup := by
    obtain ⟨t,ht⟩ := hinner
    refine ⟨u.symm t, ?_⟩
    apply MulEquiv.ext
    intro y
    apply u.injective
    have he := congrArg (fun A' : MulAut (StatedProj (StatedSp a F)) => A' (u y))
      (ht.trans hact.symm)
    simp only [MulEquiv.trans_apply,MulEquiv.symm_apply_apply] at he
    change u (u.symm t * y * (u.symm t)⁻¹) = _
    rw [map_mul,map_mul,map_inv,u.apply_symm_apply]
    exact he
  have hh : (QuotientGroup.mk' (Subgroup.center G) g) ∈
      (NativeResidualAlmostSimpleOuter.Inner A.simpleSubgroup).comap (MulAut.conjNormal (H := A.simpleSubgroup)) := hactual
  rwa [conjugation_comap_inner A] at hh

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
