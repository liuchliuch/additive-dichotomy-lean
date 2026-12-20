import AdditiveDichotomyRebuild.NativeFiniteFittingSymplecticElementary
import AdditiveDichotomyRebuild.NativeFiniteFittingSymplecticPowers
import AdditiveDichotomyRebuild.NativeFiniteFittingPCore

/-! The literal class-two relation is derived for actual normal nilpotent
subgroups of faithful finite unitary moment-two/three groups.  In the form
branch all their squares are also proved central. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFittingSymplectic
open NativeFiniteFittingScalars NativeFiniteFittingPCore NativeCharacteristicPCore
open NativeFiniteFittingSymplecticElementary NativeFiniteFittingSymplecticPowers
open scoped commutatorElement
noncomputable section
set_option maxHeartbeats 1000000

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

omit [Fintype G] in
private theorem subgroup_central_of_map_central (P : Subgroup G) (H : Subgroup P)
    (hH : H.map P.subtype ≤ Subgroup.center G) : H ≤ Subgroup.center P :=
  (Subgroup.map_le_iff_le_comap.mp hH).trans
    (Subgroup.comap_center_le_center (f := P.subtype) Subtype.val_injective)

/-- The actual moment-two hypotheses supply the characteristic-subgroup
property required in the lower-central-series descent. -/
theorem moment_two_characteristic_abelian_le_center
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] :
    ∀ H : Subgroup P, H.Characteristic →
      (∀ a b : H, a*b=b*a) → H ≤ Subgroup.center P := by
  intro H hH ha
  have : H.Characteristic := hH
  obtain ⟨χ,hi,hs,hc,_⟩ := moment_two_characteristic_abelian ρ hf hd hm P H ha
  exact subgroup_central_of_map_central P H hc

theorem moment_three_characteristic_abelian_le_center
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] :
    ∀ H : Subgroup P, H.Characteristic →
      (∀ a b : H, a*b=b*a) → H ≤ Subgroup.center P := by
  intro H hH ha
  have : H.Characteristic := hH
  obtain ⟨χ,hi,hs,hc,_⟩ := moment_three_characteristic_abelian ρ hf hd B hBn hB hm P H ha
  exact subgroup_central_of_map_central P H hc

/-- Class two is a conclusion for every actual normal nilpotent subgroup;
it is no longer supplied as an extraspecial/operator-system premise. -/
theorem moment_two_normal_nilpotent_class_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] [Group.IsNilpotent P] :
    ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P :=
  commutator_mem_center_of_characteristic_abelian
    (moment_two_characteristic_abelian_le_center ρ hf hd hm P)

theorem moment_three_normal_nilpotent_class_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] [Group.IsNilpotent P] :
    ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P :=
  commutator_mem_center_of_characteristic_abelian
    (moment_three_characteristic_abelian_le_center ρ hf hd B hBn hB hm P)

theorem moment_two_normal_p_class_two {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) :
    ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P := by
  have := hP.isNilpotent
  exact moment_two_normal_nilpotent_class_two ρ hf hd hm P

theorem moment_three_normal_p_class_two {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) :
    ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P := by
  have := hP.isNilpotent
  exact moment_three_normal_nilpotent_class_two ρ hf hd B hBn hB hm P

/-- In the form branch every central element of every actual normal
subgroup has square one, by its faithful scalar character. -/
theorem moment_three_normal_center_square_eq_one
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] (z : Subgroup.center P) : z ^ 2 = 1 := by
  obtain ⟨χ,hi,hχ,_,_⟩ := moment_three_normal_center ρ hf hd B hBn hB hm P
  apply hi
  rw [map_pow,map_one]
  apply scalar_preserving_form_sq (χ z) B hBn
  have h := hB z.val.val
  rwa [hχ z] at h

/-- Class two and the now-proved exponent-two center imply that every
square is central in the actual normal nilpotent subgroup. -/
theorem moment_three_normal_nilpotent_squares_central
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] [Group.IsNilpotent P] (a : P) :
    a ^ 2 ∈ Subgroup.center P := by
  have hc := moment_three_normal_nilpotent_class_two ρ hf hd B hBn hB hm P
  rw [Subgroup.mem_center_iff]
  intro b
  have hz := moment_three_normal_center_square_eq_one ρ hf hd B hBn hB hm P ⟨⁅a,b⁆,hc a b⟩
  have hp : ⁅a,b⁆ ^ 2 = 1 := congrArg Subtype.val hz
  have hab : Commute a ⁅a,b⁆ := Subgroup.mem_center_iff.mp (hc a b) a
  apply Eq.symm
  apply commutatorElement_eq_one_iff_mul_comm.mp
  exact (hab.commutatorElement_pow_left 2).symm.trans hp

theorem moment_two_pCore_class_two {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    ∀ a b : pCore p G, ⁅a,b⁆ ∈ Subgroup.center (pCore p G) :=
  moment_two_normal_p_class_two ρ hf hd hm (pCore p G) (pCore_isPGroup p G)

theorem moment_three_pCore_class_two {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    ∀ a b : pCore p G, ⁅a,b⁆ ∈ Subgroup.center (pCore p G) :=
  moment_three_normal_p_class_two ρ hf hd B hBn hB hm
    (pCore p G) (pCore_isPGroup p G)

/-- The same source hypotheses force all p-th powers of a normal p-group
into its actual center. In particular p = 2 gives central squares in the
moment-two branch as well as the form branch. -/
theorem moment_two_normal_p_power_central {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (a : P) :
    a ^ p ∈ Subgroup.center P :=
  pow_mem_center_of_characteristic_abelian
    (moment_two_characteristic_abelian_le_center ρ hf hd hm P) hP a

theorem moment_three_normal_p_power_central {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (a : P) :
    a ^ p ∈ Subgroup.center P :=
  pow_mem_center_of_characteristic_abelian
    (moment_three_characteristic_abelian_le_center ρ hf hd B hBn hB hm P) hP a

theorem moment_two_pCore_power_central {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) (a : pCore p G) :
    a ^ p ∈ Subgroup.center (pCore p G) :=
  moment_two_normal_p_power_central ρ hf hd hm (pCore p G) (pCore_isPGroup p G) a

theorem moment_three_pCore_power_central {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) (a : pCore p G) :
    a ^ p ∈ Subgroup.center (pCore p G) :=
  moment_three_normal_p_power_central ρ hf hd B hBn hB hm
    (pCore p G) (pCore_isPGroup p G) a

omit [Fintype G] in
private theorem quotient_pow_eq_one_of_central_powers {p : ℕ}
    (P : Subgroup G) (h : ∀ a : P, a ^ p ∈ Subgroup.center P)
    (q : P ⧸ Subgroup.center P) : q ^ p = 1 := by
  induction q using QuotientGroup.induction_on with | H a =>
    change (QuotientGroup.mk' (Subgroup.center P) a) ^ p = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (h a)

/-- The actual central quotient has exponent dividing p. Together with
the already-derived class-two relation this is the elementary abelian
projective group required by the symplectic construction. -/
theorem moment_two_normal_p_quotient_pow_eq_one {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (q : P ⧸ Subgroup.center P) :
    q ^ p = 1 :=
  quotient_pow_eq_one_of_central_powers P
    (moment_two_normal_p_power_central ρ hf hd hm P hP) q

theorem moment_three_normal_p_quotient_pow_eq_one {p : ℕ} [Fact p.Prime]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (q : P ⧸ Subgroup.center P) :
    q ^ p = 1 :=
  quotient_pow_eq_one_of_central_powers P
    (moment_three_normal_p_power_central ρ hf hd B hBn hB hm P hP) q

end
end AdditiveDichotomyRebuild.NativeFiniteFittingSymplectic
