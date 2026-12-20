import AdditiveDichotomyRebuild.NativeCFSGAlternatingSpinGenerators
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingActualSplit
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRootBound

/-! The signed double-transposition orbit in the actual perfect lift. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv Equiv.Perm Module Representation
open NativeResidualAlmostSimple NativeResidualMultiTensorCoordinatesLiftProduct
open NativeMultiplicityMoments NativePauliMomentOrbits SmallMomentIrreducibility
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open NativeCFSGAlternatingLargeCover CFSG.Alternating.Multipliers
open CFSG.ComponentClassification.CatalogueSchreierAlternating
open CFSG.GH74.Uniqueness.SU.SU13.TA

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev SpinTuple (n : ℕ) := {v : Fin 4 → Fin n // Function.Injective v}

private def doubleTransposition {n : ℕ} (v : SpinTuple n) : AltGroup n :=
  ⟨swap (v.val 0) (v.val 1)*swap (v.val 2) (v.val 3),
    swap_mul_swap_mem_alternatingGroup (v.property.ne (by decide)) (v.property.ne (by decide))⟩

private theorem doubleTransposition_type {n : ℕ} (v : SpinTuple n) :
    (doubleTransposition v).val.cycleType = {2,2} := by
  apply cycleType_swap_mul_swap_of_nodup
  have hd : ([0,1,2,3] : List (Fin 4)).Nodup := by decide
  exact hd.map v.property

private theorem doubleTransposition_ne_one {n : ℕ} (v : SpinTuple n) :
    doubleTransposition v ≠ 1 := by
  intro h
  have ht := doubleTransposition_type v
  rw [h] at ht
  change (1 : Perm (Fin n)).cycleType = _ at ht
  simp at ht

private def SpinTuple.conjugate {n : ℕ} (p : Perm (Fin n)) (v : SpinTuple n) :
    SpinTuple n := ⟨p ∘ v.val,p.injective.comp v.property⟩

private theorem doubleTransposition_conjugate {n : ℕ} (p : Perm (Fin n)) (v : SpinTuple n) :
    MulAut.conjNormal (H := AltGroup n) p (doubleTransposition v) =
      doubleTransposition (v.conjugate p) := by
  apply Subtype.ext
  change p*(swap (v.val 0) (v.val 1)*swap (v.val 2) (v.val 3))*p⁻¹ =
    swap (p (v.val 0)) (p (v.val 1))*swap (p (v.val 2)) (p (v.val 3))
  exact conj_swap_mul_swap' _ _ _ _ _

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem spin_kernel_involution_acts_as_neg_one
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) (hz2 : z^2 = 1) :
    (ρ z).val = -(1 : Mat ι) := by
  let R := MultiplicityBellForms.representation ρ
  have hr : Function.Injective R := fun _ _ h => hf (Subtype.ext (Matrix.toLin'.injective h))
  let : IsIrreducible R := isIrreducible_of_fourthMoment_lt_four (matrixUnits ρ)
    (fun g => (ρ g).property.1) hm
  obtain ⟨c,hc⟩ := irreducible_center_scalar R ⟨z,hz⟩
  have hs : R z * R z = 1 := by rw [← map_mul,← pow_two,hz2,map_one]
  have hc2 : c*c = 1 := by
    apply smul_left_injective ℂ (one_ne_zero : (1 : Module.End ℂ (ι → ℂ)) ≠ 0)
    rw [hc,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul] at hs
    simpa only [one_smul] using hs
  have hc1 : c ≠ 1 := by
    intro h
    apply hz1
    apply hr
    rw [hc,h,one_smul,map_one]
  have hneg : c = -1 := (mul_self_eq_one_iff.mp hc2).resolve_left hc1
  apply Matrix.toLin'.injective
  change R z = Matrix.toLin' (-(1 : Mat ι))
  rw [hc,hneg,map_neg,Matrix.toLin'_one]
  exact neg_one_smul ℂ (1 : Module.End ℂ (ι → ℂ))

structure SpinOrbitSource (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (n : ℕ) (e : A.simpleSubgroup ≃* AltGroup n) where
  vector : SpinTuple n → Mat ι
  vector_ne_zero : ∀ a, vector a ≠ 0
  vector_ne_scalar : ∀ a (c : ℂ), vector a ≠ c • 1
  signed_conjugation : ∀ g a, ∃ b, conjugationRepresentation (matrixUnitHom ρ) g (vector a) =
    vector b ∨ conjugationRepresentation (matrixUnitHom ρ) g (vector a) = -vector b
  inverse_neg : ∀ (B : MatUnit ι)
    (_hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι)) a,
      formAdjoint B (vector a) = -vector a

theorem nonempty_spinOrbitSource
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (hn : 8 ≤ n) (e : A.simpleSubgroup ≃* AltGroup n)
    (hp : TwoCover (e.toMonoidHom.comp (socleLiftProjection A))) :
    Nonempty (SpinOrbitSource ρ A n e) := by
  let E := socleLift A
  let q := e.toMonoidHom.comp (socleLiftProjection A)
  let π := QuotientGroup.mk' (Subgroup.center G)
  let : A.simpleSubgroup.Normal := A.minimalNormal.1
  let : E.Normal := inferInstanceAs ((socleLift A).Normal)
  obtain ⟨z,hz1,hzK,hz2,hker,_,_,_⟩ := spin_generators hn (k := 0) (by omega) q hp
  have hcen : (z : G) ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff (z:G)).mp
    exact congrArg Subtype.val (e.map_eq_one_iff.mp hzK)
  have hzG1 : (z:G) ≠ 1 := fun h => hz1 (Subtype.ext h)
  have hzG2 : (z:G)^2 = 1 := congrArg Subtype.val hz2
  have hzR := spin_kernel_involution_acts_as_neg_one ρ hf hm hcen hzG1 hzG2
  let u := matrixUnitHom ρ
  have hRu : (u (z:G) : Mat ι) = -1 := hzR
  choose lift hlift using fun a : SpinTuple n => hp.surj (doubleTransposition a)
  let V (a : SpinTuple n) := (ρ (lift a : G)).val
  let act : Perm (Fin n) →* MulAut (AltGroup n) := MulAut.conjNormal
  let aut : Perm (Fin n) ≃* MulAut (AltGroup n) := MulEquiv.ofBijective act
    ⟨CFSG.GroupTheory.AutAlternating.conjNormal_injective_alternatingGroup n (by omega),
      conjugation_surjective (Or.inr (by omega))⟩
  let C : G →* MulAut (AltGroup n) := (MulAut.congr e).toMonoidHom.comp
    ((MulAut.conjNormal (H := A.simpleSubgroup)).comp π)
  let c : G →* Perm (Fin n) := aut.symm.toMonoidHom.comp C
  have hconj (g : G) (x : E) :
      act (c g) (q x) = q (MulAut.conjNormal (H := E) g x) := by
    have h := aut.apply_symm_apply (C g)
    change act (c g) = C g at h
    rw [h]
    change e (MulAut.conjNormal (H := A.simpleSubgroup) (π g)
      (e.symm (e ((socleLiftProjection A) x)))) =
      e ((socleLiftProjection A) (MulAut.conjNormal (H := E) g x))
    rw [e.symm_apply_apply]
    apply congrArg e
    apply Subtype.ext
    change π g * π (x:G) * (π g)⁻¹ = π (g * (x:G) * g⁻¹)
    rw [map_mul,map_mul,map_inv]
  have hscalar (x : E) (hsc : ∃ c : ℂ, (ρ (x:G)).val = c • (1 : Mat ι)) :
      q x = 1 := by
    obtain ⟨r,hr⟩ := hsc
    have hG : (x:G) ∈ Subgroup.center G := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      apply hf
      apply Subtype.ext
      simp only [map_mul,Matrix.UnitaryGroup.mul_val,hr,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_one,Matrix.one_mul]
    apply e.map_eq_one_iff.mpr
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff _).mpr hG
  have hs (x y : E) (h : q x = q y) : x = y ∨ x = z*y := by
    have hK : x*y⁻¹ ∈ q.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]
    rcases hker _ hK with h₁ | h₂
    · exact Or.inl (mul_inv_eq_one.mp h₁)
    · exact Or.inr (mul_inv_eq_iff_eq_mul.mp h₂)
  refine ⟨⟨V,?_,?_,?_,?_⟩⟩
  · exact fun a => (u (lift a : G)).ne_zero
  · intro a t ht
    have h := hscalar (lift a) ⟨t,ht⟩
    exact doubleTransposition_ne_one a ((hlift a).symm.trans h)
  · intro g a
    let b := a.conjugate (c g)
    let x := MulAut.conjNormal (H := E) g (lift a)
    have hq : q x = q (lift b) := by
      rw [← hconj,hlift,hlift]
      exact doubleTransposition_conjugate _ _
    refine ⟨b,?_⟩
    have he : conjugationRepresentation u g (V a) = (ρ (x:G)).val := by
      change (u g : Mat ι)*(u (lift a : G) : Mat ι)*(↑(u g)⁻¹ : Mat ι) =
        (u (g*(lift a:G)*g⁻¹) : Mat ι)
      simp only [map_mul,map_inv,Units.val_mul]
    rw [he]
    rcases hs x (lift b) hq with h | h
    · exact Or.inl (h ▸ rfl)
    · exact Or.inr (by
        rw [h]
        change (u ((z:G)*(lift b:G)) : Mat ι) = -V b
        rw [map_mul,Units.val_mul,hRu,neg_mul,one_mul]
        change -(u (lift b : G) : Mat ι) = -V b
        rfl)
  · intro B hB a
    let x := lift a
    have hxq : (q x).val.cycleType = {2,2} := by
      rw [hlift]
      exact doubleTransposition_type _
    have hxK := TwoCover.sq_mem_ker_ne_one_of_cycleType_two_two hp (by omega) hxq
    have hx2 : x^2 = z := (hker _ hxK.1).resolve_left hxK.2
    have hzx : Commute z x := (Subgroup.mem_center_iff.mp (hp.ker_le_center hzK) x).symm
    have hinv : x⁻¹ = z*x := by
      apply inv_eq_of_mul_eq_one_right
      rw [← mul_assoc,hzx.eq.symm,mul_assoc,← pow_two,hx2,← pow_two,hz2]
    change formAdjoint B (u (x:G) : Mat ι) = -V a
    rw [formAdjoint_representation u B hB]
    change (u (((x⁻¹ : E) : G)) : Mat ι) = -V a
    rw [hinv,Subgroup.coe_mul,map_mul,Units.val_mul,hRu,neg_mul,one_mul]
    rfl

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
