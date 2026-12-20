import AdditiveDichotomyRebuild.NativeParityExtraspecialBlockAlignment
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Frattini.Core

/-! Extract the extraspecial group from the actual binary-label extension.
A section of the two-torsion of the abelian quotient replaces word
collection in a chosen basis. -/
namespace AdditiveDichotomyRebuild.NativeParityIndependentLocalExtraspecial

open CFSG.FeitThompson
open scoped commutatorElement

noncomputable section

variable {F V : Type*} [Group F] [Finite F]
  [AddCommGroup V] [Module (ZMod 2) V] [Finite V] [Nontrivial V]

/-- Central changes to the lifts which put their squares in the
central involution suffice to realize the whole binary label space
in an extraspecial subgroup. The central involution and its embedding
are retained in the conclusion. -/
theorem exists_extraspecial_of_square_adjustment
    (π : F →* Multiplicative V) (hπ : Function.Surjective π)
    (z : F) (hz : orderOf z = 2) (hzC : z ∈ Subgroup.center F)
    (hzπ : π z = 1)
    (B : LinearMap.BilinForm (ZMod 2) V) (hB : B.SeparatingLeft)
    (hcomm : ∀ x y : F, ⁅x,y⁆ = z ^ (B (π x).toAdd (π y).toAdd).val)
    (hSquare : ∀ x : F, ∃ c ∈ π.ker, (x*c)^2 ∈ Subgroup.zpowers z) :
    ∃ (E : Subgroup F) (hzE : z ∈ E),
      Nat.card E = 2 ^ (Module.finrank (ZMod 2) V + 1) ∧
      IsExtraspecial 2 E ∧
      Subgroup.zpowers (⟨z,hzE⟩ : E) = Subgroup.center E ∧
      Function.Surjective (π.comp E.subtype) := by
  classical
  have hz1 : z ≠ 1 := fun h => by simp [h] at hz
  let J := Subgroup.zpowers z
  have hJZ : J ≤ Subgroup.center F := Subgroup.zpowers_le.mpr hzC
  have hJπ : J ≤ π.ker := Subgroup.zpowers_le.mpr hzπ
  let _ : J.Normal := Subgroup.normal_of_le_center hJZ
  have hCJ : commutator F ≤ J := by
    rw [commutator_def,Subgroup.commutator_le]
    intro x _ y _
    rw [hcomm]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  let A := F ⧸ J
  let _ : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := isMulCommutative_iff.mp
        (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hCJ) }
  let f : A →* Multiplicative V := QuotientGroup.lift J π hJπ
  let T := (powMonoidHom (α := A) 2).ker
  let fT : T →* Multiplicative V := f.comp T.subtype
  have hfT : Function.Surjective fT := by
    intro v
    obtain ⟨x,rfl⟩ := hπ v
    obtain ⟨c,hc,hx⟩ := hSquare x
    have ht : QuotientGroup.mk' J (x*c) ∈ T := by
      change (QuotientGroup.mk' J (x*c)) ^ 2 = 1
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hx
    refine ⟨⟨_,ht⟩,?_⟩
    change π (x*c) = π x
    rw [map_mul,MonoidHom.mem_ker.mp hc,mul_one]
  let _ : Module (ZMod 2) (Additive T) := AddCommGroup.zmodModule fun u => by
    change u.toMul ^ 2 = 1
    exact Subtype.ext u.toMul.property
  let L : Additive T →ₗ[ZMod 2] V := fT.toAdditiveLeft.toZModLinearMap 2
  have hL : Function.Surjective L := fun v => by
    obtain ⟨x,hx⟩ := hfT (Multiplicative.ofAdd v)
    exact ⟨Additive.ofMul x,congrArg Multiplicative.toAdd hx⟩
  obtain ⟨j,hj⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  let s : Multiplicative V →* A := T.subtype.comp j.toAddMonoidHom.toMultiplicativeLeft
  have hs (v : Multiplicative V) : f (s v) = v := by
    exact congrArg Multiplicative.ofAdd (LinearMap.congr_fun hj v.toAdd)
  let E := s.range.comap (QuotientGroup.mk' J)
  have hJE : J ≤ E := fun x hx => by
    change QuotientGroup.mk' J x ∈ s.range
    rw [show QuotientGroup.mk' J x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact s.range.one_mem
  have hzE : z ∈ E := hJE (Subgroup.mem_zpowers _)
  let zE : E := ⟨z,hzE⟩
  let K := J.subgroupOf E
  have hK : K = Subgroup.zpowers zE := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (show x.val ∈ J from hx)
      exact Subgroup.mem_zpowers_iff.mpr ⟨k,Subtype.ext (by simpa [zE] using hk)⟩
    · intro hx
      exact (Subgroup.zpowers_le.mpr (show zE ∈ K from Subgroup.mem_zpowers z)) hx
  have hKcard : Nat.card K = 2 := by
    rw [hK,Nat.card_zpowers]
    change orderOf (⟨z,hzE⟩ : E) = 2
    rw [Subgroup.orderOf_mk]
    exact hz
  let πE := π.comp E.subtype
  have hπE : Function.Surjective πE := fun v => by
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective J (s v)
    refine ⟨⟨x,show QuotientGroup.mk' J x ∈ s.range from ⟨v,hx.symm⟩⟩,?_⟩
    exact (congrArg f hx).trans (hs v)
  have hker : πE.ker = K := by
    apply le_antisymm
    · intro x hx
      obtain ⟨v,hv⟩ := (show QuotientGroup.mk' J x.val ∈ s.range from x.property)
      have he : v = 1 := (hs v).symm.trans ((congrArg f hv).trans hx)
      rw [he,map_one] at hv
      exact (QuotientGroup.eq_one_iff x.val).mp hv.symm
    · exact fun x hx => hJπ (show x.val ∈ J from hx)
  have hcenter : Subgroup.center E = K := by
    refine le_antisymm ?_ (fun x hx => Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (Subgroup.mem_center_iff.mp (hJZ hx) y.val))
    intro x hx
    have hb (y : V) : B (πE x).toAdd y = 0 := by
      obtain ⟨a,ha⟩ := hπE (Multiplicative.ofAdd y)
      have hca : (⁅x.val,a.val⁆ : F) = 1 :=
        commutatorElement_eq_one_iff_mul_comm.mpr
          (congrArg Subtype.val (Subgroup.mem_center_iff.mp hx a).symm)
      rw [hcomm,show π a.val = Multiplicative.ofAdd y from ha] at hca
      change z ^ (B (πE x).toAdd y).val = 1 at hca
      rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (B (πE x).toAdd y) with hb | hb
      · exact hb
      · rw [hb,show (1 : ZMod 2).val = 1 from rfl,pow_one] at hca
        exact (hz1 hca).elim
    have hx0 : (πE x).toAdd = 0 := hB _ hb
    exact hker ▸ (show x ∈ πE.ker from congrArg Multiplicative.ofAdd hx0)
  have hCb : commutator E ≤ K := by
    rw [commutator_def,Subgroup.commutator_le]
    intro x _ y _
    change ⁅x.val,y.val⁆ ∈ J
    exact hCJ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have hCE : commutator E = K := by
    apply le_antisymm hCb
    rw [hK,Subgroup.zpowers_le]
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    obtain ⟨w,hw⟩ : ∃ w, B v w ≠ 0 := by
      by_contra! hn
      exact hv (hB _ hn)
    obtain ⟨x,hx⟩ := hπE (Multiplicative.ofAdd v)
    obtain ⟨y,hy⟩ := hπE (Multiplicative.ofAdd w)
    have hc : (⁅x,y⁆ : E) = zE := by
      apply Subtype.ext
      change ⁅x.val,y.val⁆ = z
      rw [hcomm,show π x.val = Multiplicative.ofAdd v from hx,
        show π y.val = Multiplicative.ofAdd w from hy]
      have he : B v w = 1 := ((show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) _).resolve_left hw
      change z ^ (B v w).val = z
      rw [he,show (1 : ZMod 2).val = 1 from rfl,pow_one]
    rw [← hc,commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have hcard : Nat.card E = 2 ^ (Module.finrank (ZMod 2) V + 1) := by
    rw [← Subgroup.card_ker_mul_card_range πE, hker, hKcard,
      πE.range_eq_top_of_surjective hπE,Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod,pow_succ,mul_comm]
  have hP : IsPGroup 2 E := IsPGroup.of_card hcard
  let _ : Fact (IsPGroup 2 E) := ⟨hP⟩
  have hfr : frattini E = K := by
    refine le_antisymm ?_ (hCE ▸ CFSG.commutator_le_frattini_of_isPGroup (R := E) (p := 2))
    rw [CFSG.frattini_eq_closure_commutator_union_powers (p := 2),Subgroup.closure_le]
    rintro _ (hg | ⟨x,rfl⟩)
    · exact hCb hg
    · change x^2 ∈ K
      rw [← hker,MonoidHom.mem_ker,map_pow]
      change Multiplicative.ofAdd ((2 : ℕ) • (πE x).toAdd) = 1
      apply congrArg Multiplicative.ofAdd
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2),show ((2 : ℕ) : ZMod 2) = 0 by decide,zero_smul]
  exact ⟨E,hzE,hcard,⟨Nat.prime_two,inferInstance,hP,hcenter.trans hCE.symm,
    hCE.trans hfr.symm,hcenter ▸ hKcard⟩,hK.symm.trans hcenter.symm,hπE⟩

end
end AdditiveDichotomyRebuild.NativeParityIndependentLocalExtraspecial
