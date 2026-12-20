import AdditiveDichotomyRebuild.NativeExtraspecialSymplecticOrbit
import CFSG.Assembly.OrderReductions.FrattiniElementary
import CFSG.LocalAnalysis.SectionRank.Ccomm.PGroupBasics
import Mathlib.GroupTheory.NoncommCoprod

/-! The two faithful commuting block representations have an extraspecial
image when they identify their nontrivial central involutions. -/
namespace AdditiveDichotomyRebuild.NativeParityIndependentBlockProduct

open CFSG.FeitThompson NativeExtraspecialSymplecticOrbit
open scoped commutatorElement
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {A X : Type*} [Group A] [Group X]

/-- The image of the multiplication map of two commuting copies is the
central product along their common central involution. -/
theorem exists_extraspecial_central_product {r : ℕ}
    (hA : IsExtraspecial 2 A) (hCard : Nat.card A = 2^(2*r+1))
    {z : A} (hz : Subgroup.zpowers z = Subgroup.center A) (ho : orderOf z = 2)
    (l rmap : A →* X) (hl : Function.Injective l) (hr : Function.Injective rmap)
    (hc : ∀ a b : A, Commute (l a) (rmap b)) (hzEq : l z = rmap z) :
    ∃ (M : Subgroup X) (w : M), IsExtraspecial 2 M ∧ Nat.card M = 2^(2*(2*r)+1) ∧
      Subgroup.zpowers w = Subgroup.center M ∧ orderOf w = 2 ∧ w.val = l z := by
  let : Finite A := hA.finite
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ := l.noncommCoprod rmap (fun a b => (hc a b).eq)
  let M := φ.range
  let P : A × A →* M := φ.rangeRestrict
  have hs : Function.Surjective P := φ.rangeRestrict_surjective
  let : Finite M := Finite.of_surjective P hs
  let w := P (z,1)
  have hleft (a : A) : (P (a,1)).val = l a := by
    change l a * rmap 1 = l a
    rw [map_one,mul_one]
  have hright (b : A) : (P (1,b)).val = rmap b := by
    change l 1 * rmap b = rmap b
    rw [map_one,one_mul]
  have hPair (a b : A) : P (a,b) = P (a,1) * P (1,b) := by
    rw [← map_mul]
    simp
  have hPone : P (1,1) = 1 := P.map_one
  have hCenter (a b : A) (h : P (a,b) ∈ Subgroup.center M) :
      a ∈ Subgroup.center A ∧ b ∈ Subgroup.center A := by
    constructor
    · apply Subgroup.mem_center_iff.mpr
      intro t
      have he := commutatorElement_eq_one_iff_mul_comm.mpr
        ((Subgroup.mem_center_iff.mp h) (P (t,1)))
      rw [← map_commutatorElement] at he
      have hp : ⁅((t,1) : A × A),(a,b)⁆ = (⁅t,a⁆,1) :=
        Prod.ext rfl (by simp [commutatorElement_def])
      rw [hp] at he
      have he' := congrArg Subtype.val he
      rw [hleft] at he'
      exact commutatorElement_eq_one_iff_mul_comm.mp (hl (he'.trans l.map_one.symm))
    · apply Subgroup.mem_center_iff.mpr
      intro t
      have he := commutatorElement_eq_one_iff_mul_comm.mpr
        ((Subgroup.mem_center_iff.mp h) (P (1,t)))
      rw [← map_commutatorElement] at he
      have hp : ⁅((1,t) : A × A),(a,b)⁆ = (1,⁅t,b⁆) :=
        Prod.ext (by simp [commutatorElement_def]) rfl
      rw [hp] at he
      have he' := congrArg Subtype.val he
      rw [hright] at he'
      exact commutatorElement_eq_one_iff_mul_comm.mp (hr (he'.trans rmap.map_one.symm))
  have hMapCenter (a b : A) (ha : a ∈ Subgroup.center A) (hb : b ∈ Subgroup.center A) :
      P (a,b) ∈ Subgroup.center M := by
    apply Subgroup.mem_center_iff.mpr
    intro t
    obtain ⟨⟨u,v⟩,rfl⟩ := hs t
    rw [← map_mul,← map_mul]
    exact congrArg P (Prod.ext ((Subgroup.mem_center_iff.mp ha) u)
      ((Subgroup.mem_center_iff.mp hb) v))
  have hzC : z ∈ Subgroup.center A := hz ▸ Subgroup.mem_zpowers z
  have hwC : w ∈ Subgroup.center M := hMapCenter z 1 hzC (Subgroup.one_mem _)
  have hz1 : z ≠ 1 := by intro he; simp [he] at ho
  have hw1 : w ≠ 1 := fun he => hz1 (hl ((hleft z).symm.trans
    ((congrArg Subtype.val he).trans l.map_one.symm)))
  have hz2 : z^2 = 1 := ho ▸ pow_orderOf_eq_one z
  have hw2 : w^2 = 1 := by
    change P (z,1)^2 = 1
    rw [← map_pow]
    change P (z^2,(1:A)^2) = 1
    rw [hz2,one_pow,hPone]
  have hoW : orderOf w = 2 := orderOf_eq_prime hw2 hw1
  have hrightZ : P (1,z) = w := Subtype.ext ((hright z).trans (hzEq.symm.trans (hleft z).symm))
  have hMatch : P (z,z) = 1 := by
    rw [hPair,hrightZ]
    exact (show w*w=1 by simpa only [pow_two] using hw2)
  have hCenterEq : Subgroup.zpowers w = Subgroup.center M := by
    apply le_antisymm (Subgroup.zpowers_le.mpr hwC)
    intro t ht
    obtain ⟨⟨a,b⟩,rfl⟩ := hs t
    obtain ⟨ha,hb⟩ := hCenter a b ht
    rcases center_elem_eq_one_or_generator hz ho ha with rfl | rfl <;>
      rcases center_elem_eq_one_or_generator hz ho hb with rfl | rfl
    · rw [hPone]; exact Subgroup.one_mem _
    · rw [hrightZ]; exact Subgroup.mem_zpowers _
    · exact Subgroup.mem_zpowers _
    · rw [hMatch]; exact Subgroup.one_mem _
  have hk : P.ker = Subgroup.zpowers (z,z) := by
    apply le_antisymm ?_ (Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr hMatch))
    rintro ⟨a,b⟩ hab
    have he : P (a,b) = 1 := MonoidHom.mem_ker.mp hab
    obtain ⟨ha,hb⟩ := hCenter a b (he.symm ▸ Subgroup.one_mem (Subgroup.center M))
    rcases center_elem_eq_one_or_generator hz ho ha with rfl | rfl <;>
      rcases center_elem_eq_one_or_generator hz ho hb with rfl | rfl
    · exact Subgroup.one_mem _
    · rw [hrightZ] at he; exact (hw1 he).elim
    · exact (hw1 he).elim
    · exact Subgroup.mem_zpowers _
  have hpairOrder : orderOf ((z,z) : A × A) = 2 := by
    apply orderOf_eq_prime
    · change (z^2,z^2) = (1,1)
      rw [hz2]
    · exact fun he => hz1 (congrArg Prod.fst he)
  have hkerCard : Nat.card P.ker = 2 := by rw [hk,Nat.card_zpowers,hpairOrder]
  have hMcard : Nat.card M = 2^(2*(2*r)+1) := by
    have he := Subgroup.card_eq_card_quotient_mul_card_subgroup P.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective P hs).toEquiv,
      hkerCard,Nat.card_prod,hCard,← pow_add,
      show 2*r+1+(2*r+1)=2*(2*r)+1+1 by omega,pow_succ] at he
    omega
  have hPgroup : IsPGroup 2 M := IsPGroup.of_card hMcard
  have hComm (a b : M) : ⁅a,b⁆ ∈ Subgroup.center M := by
    obtain ⟨⟨x,y⟩,rfl⟩ := hs a
    obtain ⟨⟨u,v⟩,rfl⟩ := hs b
    rw [← map_commutatorElement]
    exact hMapCenter _ _ (hA.commutatorElement_mem_center x u) (hA.commutatorElement_mem_center y v)
  have hCommEq : Subgroup.center M = commutator M := by
    apply le_antisymm
    · rw [← hCenterEq,Subgroup.zpowers_le]
      let f := P.comp (MonoidHom.inl A A)
      have hf : (commutator A).map f ≤ commutator M := by
        rw [map_commutator_eq,commutator_def]
        exact Subgroup.commutator_mono le_top le_top
      exact hf (Subgroup.mem_map_of_mem f (hA.center_eq_commutator ▸ hzC))
    · rw [commutator_def,Subgroup.commutator_le]
      exact fun a _ b _ => hComm a b
  have hSquare (a : M) : a^2 ∈ Subgroup.center M := by
    obtain ⟨⟨x,y⟩,rfl⟩ := hs a
    rw [← map_pow]
    change P (x^2,y^2) ∈ Subgroup.center M
    have hpow (a : A) : a^2 ∈ Subgroup.center A := hA.center_eq_frattini.symm ▸
      CFSG.OrderReductions.FrattiniElementary.pow_mem_frattini 2 hA.isPGroup a
    exact hMapCenter _ _ (hpow x) (hpow y)
  have hFrat : commutator M = frattini M := le_antisymm
    (CFSG.OrderReductions.FrattiniElementary.commutator_le_frattini 2 hPgroup)
    (hCommEq ▸ CFSG.SectionRank.Ccomm.frattini_le_of_commutator_pow_mem
      (Subgroup.center M) hComm hSquare)
  refine ⟨M,w,⟨Nat.prime_two,inferInstance,hPgroup,hCommEq,hFrat,?_⟩,
    hMcard,hCenterEq,hoW,hleft z⟩
  rw [← hCenterEq,Nat.card_zpowers,hoW]

end
end AdditiveDichotomyRebuild.NativeParityIndependentBlockProduct
