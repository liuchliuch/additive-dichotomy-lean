import AdditiveDichotomyRebuild.NativeFiniteFittingScalars
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Actual central commutators in nonabelian finite p-subgroups.  The pair
is selected inside the original group by Cauchy's theorem in the center
of its quotient by the center; no extraspecial presentation is assumed. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFittingCommutator
open NativeFiniteFittingScalars NativeCharacteristicPCore
open scoped commutatorElement
noncomputable section
set_option maxHeartbeats 1000000

section Groups
variable {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]

/-- A nontrivial finite p-group has an actual central element of order p. -/
theorem pGroup_center_prime_order [Nontrivial P] (hP : IsPGroup p P) :
    ∃ z : Subgroup.center P, orderOf z = p := by
  have : Nontrivial (Subgroup.center P) := hP.center_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (1 : Subgroup.center P)
  exact exists_prime_orderOf_dvd_card' p
    (((hP.to_subgroup (Subgroup.center P)).dvd_orderOf hz).trans (orderOf_dvd_natCard z))

/-- Every nonabelian finite p-group contains an actual central commutator
of order p, whose first input has central p-th power. -/
theorem pGroup_central_commutator (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) :
    ∃ a b : P, ⁅a,b⁆ ∈ Subgroup.center P ∧ orderOf ⁅a,b⁆ = p ∧
      a ^ p ∈ Subgroup.center P := by
  let Q := P ⧸ Subgroup.center P
  let q : P →* Q := QuotientGroup.mk' (Subgroup.center P)
  have : Nontrivial Q := QuotientGroup.nontrivial_iff.mpr
    (fun h => hn (Subgroup.center_eq_top_iff.mp h))
  obtain ⟨z,hz⟩ := pGroup_center_prime_order (hP.to_quotient (Subgroup.center P))
  have hz_ne : z ≠ 1 := by
    intro h
    have hp := (Fact.out : p.Prime).ne_one
    apply hp
    simpa [h] using hz.symm
  obtain ⟨a,ha⟩ := (QuotientGroup.mk'_surjective (Subgroup.center P)) z.val
  change q a = z.val at ha
  have ha_nc : a ∉ Subgroup.center P := by
    intro hac
    apply hz_ne
    apply Subtype.ext
    exact ha.symm.trans ((QuotientGroup.eq_one_iff a).mpr hac)
  have hap : a ^ p ∈ Subgroup.center P := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (a ^ p) = 1
    rw [map_pow,ha]
    exact congrArg Subtype.val (hz ▸ pow_orderOf_eq_one z)
  have hb_exists : ∃ b : P, a*b ≠ b*a := by
    by_contra! h
    exact ha_nc (Subgroup.mem_center_iff.mpr fun b => (h b).symm)
  obtain ⟨b,hb⟩ := hb_exists
  have hc : ⁅a,b⁆ ∈ Subgroup.center P := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅a,b⁆ = 1
    rw [map_commutatorElement,ha,commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp z.property (q b)).symm
  have hc_ne : ⁅a,b⁆ ≠ 1 :=
    fun h => hb (commutatorElement_eq_one_iff_mul_comm.mp h)
  have hc_pow : ⁅a,b⁆ ^ p = 1 := by
    rw [(show Commute a ⁅a,b⁆ from Subgroup.mem_center_iff.mp hc a).commutatorElement_pow_left]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hap b).symm
  have hc_order : orderOf ⁅a,b⁆ = p := by
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp
      (orderOf_dvd_of_pow_eq_one hc_pow) with h | h
    · exact False.elim (hc_ne (orderOf_eq_one_iff.mp h))
    · exact h
  exact ⟨a,b,hc,hc_order,hap⟩

end Groups

section Representations
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
variable {p : ℕ} [Fact p.Prime]

private theorem scalar_commutator_from_center
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (P : Subgroup G)
    (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P)
    (χ : Subgroup.center P →* ℂ) (hi : Function.Injective χ)
    (hχ : ∀ z : Subgroup.center P,
      (ρ z.val.val).val = χ z • (1 : Matrix ι ι ℂ))
    (hc : (Subgroup.center P).map P.subtype = P ⊓ Subgroup.center G) :
    ∃ a b : P, ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧
      (ρ ⁅a.val,b.val⁆).val = ζ • (1 : Matrix ι ι ℂ) ∧
      ⁅a.val,b.val⁆ ∈ Subgroup.center G ∧ a.val ^ p ∈ Subgroup.center G := by
  obtain ⟨a,b,hab,ho,hap⟩ := pGroup_central_commutator hP hn
  let z : Subgroup.center P := ⟨⁅a,b⁆,hab⟩
  have hz : orderOf z = p := by
    rw [← orderOf_injective (Subgroup.center P).subtype Subtype.val_injective z]
    exact ho
  have hr : IsPrimitiveRoot (χ z) p := by
    rw [IsPrimitiveRoot.iff_orderOf,orderOf_injective χ hi]
    exact hz
  have hcentral : ∀ w : Subgroup.center P, w.val.val ∈ Subgroup.center G := by
    intro w
    have hw : w.val.val ∈ (Subgroup.center P).map P.subtype := ⟨w.val,w.property,rfl⟩
    rw [hc] at hw
    exact hw.2
  exact ⟨a,b,χ z,hr,hχ z,hcentral z,hcentral ⟨a^p,hap⟩⟩

/-- The actual lifts and primitive scalar commutator are derived directly
from a nonabelian normal p-subgroup of a faithful moment-two representation. -/
theorem moment_two_normal_p_scalar_commutator
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P) :
    ∃ a b : P, ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧
      (ρ ⁅a.val,b.val⁆).val = ζ • (1 : Matrix ι ι ℂ) ∧
      ⁅a.val,b.val⁆ ∈ Subgroup.center G ∧ a.val ^ p ∈ Subgroup.center G := by
  obtain ⟨χ,hi,hχ,hc,_⟩ := moment_two_normal_center ρ hf hd hm P
  exact scalar_commutator_from_center ρ P hP hn χ hi hχ hc

/-- The corresponding actual witness for the preserved-form moment-three branch. -/
theorem moment_three_normal_p_scalar_commutator
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P) :
    ∃ a b : P, ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧
      (ρ ⁅a.val,b.val⁆).val = ζ • (1 : Matrix ι ι ℂ) ∧
      ⁅a.val,b.val⁆ ∈ Subgroup.center G ∧ a.val ^ p ∈ Subgroup.center G := by
  obtain ⟨χ,hi,hχ,hc,_⟩ := moment_three_normal_center ρ hf hd B hBn hB hm P
  exact scalar_commutator_from_center ρ P hP hn χ hi hχ hc

omit [Fintype G] [Fact p.Prime] in
/-- Taking determinants of the actual scalar commutation relation forces
its primitive-root order to divide the represented dimension. -/
theorem scalar_commutator_dimension_dvd
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (a b : G) (ζ : ℂ)
    (hr : IsPrimitiveRoot ζ p)
    (h : (ρ ⁅a,b⁆).val = ζ • (1 : Matrix ι ι ℂ)) : p ∣ Fintype.card ι := by
  apply hr.dvd_of_pow_eq_one
  have hab : a*b = ⁅a,b⁆*b*a := by
    simp [commutatorElement_def,mul_assoc]
  have hm := congrArg (fun g => (ρ g).val) hab
  simp only [map_mul] at hm
  change (ρ a).val * (ρ b).val = (ρ ⁅a,b⁆).val * (ρ b).val * (ρ a).val at hm
  rw [h] at hm
  have hd := congrArg Matrix.det hm
  simp only [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at hd
  have hn : (ρ a).val.det * (ρ b).val.det ≠ 0 :=
    mul_ne_zero (Matrix.UnitaryGroup.det_isUnit (ρ a)).ne_zero
      (Matrix.UnitaryGroup.det_isUnit (ρ b)).ne_zero
  apply mul_right_cancel₀ hn
  calc
    ζ ^ Fintype.card ι * ((ρ a).val.det * (ρ b).val.det) =
        (ρ a).val.det * (ρ b).val.det := by
      calc
        _ = ζ ^ Fintype.card ι * (ρ b).val.det * (ρ a).val.det := by ring
        _ = _ := hd.symm
    _ = 1 * ((ρ a).val.det * (ρ b).val.det) := (one_mul _).symm

theorem moment_two_normal_p_prime_dvd_dimension
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P) :
    p ∣ Fintype.card ι := by
  obtain ⟨a,b,ζ,hr,h,_⟩ := moment_two_normal_p_scalar_commutator ρ hf hd hm P hP hn
  exact scalar_commutator_dimension_dvd ρ a.val b.val ζ hr h

theorem moment_three_normal_p_prime_dvd_dimension
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (hn : ¬ IsMulCommutative P) :
    p ∣ Fintype.card ι := by
  obtain ⟨a,b,ζ,hr,h,_⟩ := moment_three_normal_p_scalar_commutator
    ρ hf hd B hBn hB hm P hP hn
  exact scalar_commutator_dimension_dvd ρ a.val b.val ζ hr h

end Representations
end
end AdditiveDichotomyRebuild.NativeFiniteFittingCommutator
