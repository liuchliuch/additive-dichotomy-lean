import AdditiveDichotomyRebuild.NativeTensorAlgebraNormalizerRestriction
import AdditiveDichotomyRebuild.NativeNormalClassTwoCliffordFrame
import AdditiveDichotomyRebuild.NativeFiniteFittingSymplectic

/-! Original fourth-moment hypotheses force a common actual Clifford frame
whenever a normal two-subgroup is nonabelian. Class two, central squares,
and irreducibility of the restriction are all derived internally.
-/
namespace AdditiveDichotomyRebuild.NativeMomentTwoCoreClifford

open GateSemantics NativeFiniteFittingSymplectic NativeTensorAlgebraNormalizerRestriction
  NativeNormalPRestrictionIsotypic NativeNormalClassTwoCliffordFrame
  NativeCharacteristicPCore NativeNormalAbelianScalars
open scoped commutatorElement
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {G : Type*} [Group G] [Fintype G] {n : ℕ}
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem moment_two_normal_two_clifford_frame
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup 2 P)
    (hn : ¬ IsMulCommutative P) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
      ∀ g : G, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  classical
  let : Representation.IsIrreducible (MultiplicityBellForms.representation (ρ.comp P.subtype)) :=
    moment_two_nonabelian_normal_p_restriction_irreducible ρ hf hd hm P hP hn
  have hc := moment_two_normal_p_class_two ρ hf hd hm P hP
  have hs : ∀ a : P, a * a ∈ Subgroup.center P := by
    intro a
    simpa only [pow_two] using moment_two_normal_p_power_central ρ hf hd hm P hP a
  obtain ⟨W,_e,_hframe,hW⟩ := normal_class_two_clifford_frame P ρ hf hc hs
  exact ⟨W,hW⟩

theorem moment_three_normal_two_clifford_frame
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup 2 P)
    (hn : ¬ IsMulCommutative P) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
      ∀ g : G, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  classical
  let : Representation.IsIrreducible (MultiplicityBellForms.representation (ρ.comp P.subtype)) :=
    moment_three_nonabelian_normal_p_restriction_irreducible ρ hf hd B hBn hB hm P hP hn
  have hc := moment_three_normal_p_class_two ρ hf hd B hBn hB hm P hP
  have hs : ∀ a : P, a * a ∈ Subgroup.center P := by
    intro a
    simpa only [pow_two] using moment_three_normal_p_power_central ρ hf hd B hBn hB hm P hP a
  obtain ⟨W,_e,_hframe,hW⟩ := normal_class_two_clifford_frame P ρ hf hc hs
  exact ⟨W,hW⟩

/-- The actual two-core either acts centrally or produces one physical
Clifford frame for the entire original group. -/
theorem moment_two_twoCore_central_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    pCore 2 G ≤ Subgroup.center G ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g : G, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  classical
  by_cases hc : pCore 2 G ≤ Subgroup.center G
  · exact Or.inl hc
  · apply Or.inr
    apply moment_two_normal_two_clifford_frame ρ hf hd hm (pCore 2 G) (pCore_isPGroup 2 G)
    intro ha
    let : IsMulCommutative (pCore 2 G) := ha
    exact hc (moment_two_normal_abelian_central ρ hf hd hm (pCore 2 G) (fun a b => mul_comm' a b))

theorem moment_three_twoCore_central_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    pCore 2 G ≤ Subgroup.center G ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g : G, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  classical
  by_cases hc : pCore 2 G ≤ Subgroup.center G
  · exact Or.inl hc
  · apply Or.inr
    apply moment_three_normal_two_clifford_frame ρ hf hd B hBn hB hm (pCore 2 G) (pCore_isPGroup 2 G)
    intro ha
    let : IsMulCommutative (pCore 2 G) := ha
    exact hc (moment_three_normal_abelian_central ρ hf hd B hBn hB hm (pCore 2 G)
      (fun a b => mul_comm' a b))

/-- On an actual qubit space, odd primes cannot divide the dimension.
Thus the remaining non-Clifford alternative has every prime core central. -/
theorem moment_two_prime_cores_central_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    (∀ p : ℕ, p.Prime → pCore p G ≤ Subgroup.center G) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g : G, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  classical
  rcases moment_two_twoCore_central_or_clifford ρ hf hd hm with htwo | hC
  · apply Or.inl
    intro p hp
    by_cases hp2 : p = 2
    · simpa only [hp2] using htwo
    let : Fact p.Prime := ⟨hp⟩
    have hcard : Fintype.card (Bits n) = 2 ^ n := by
      simp [Bits,Bit]
    have hnd : ¬ p ∣ Fintype.card (Bits n) := by
      intro hdiv
      rw [hcard] at hdiv
      have hdp : p ∣ 2 := hp.dvd_of_dvd_pow hdiv
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hdp).resolve_left hp.ne_one)
    exact (NativeFiniteFittingPCore.moment_two_pCore_central_cyclic_of_not_dvd
      ρ hf hd hm hnd).1
  · exact Or.inr hC

theorem moment_three_prime_cores_central_or_clifford
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    (∀ p : ℕ, p.Prime → pCore p G ≤ Subgroup.center G) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g : G, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  classical
  rcases moment_three_twoCore_central_or_clifford ρ hf hd B hBn hB hm with htwo | hC
  · apply Or.inl
    intro p hp
    by_cases hp2 : p = 2
    · simpa only [hp2] using htwo
    let : Fact p.Prime := ⟨hp⟩
    rw [NativeFiniteFittingPCore.moment_three_odd_pCore_eq_bot ρ hf hd B hBn hB hm hp2]
    exact bot_le
  · exact Or.inr hC

end
end AdditiveDichotomyRebuild.NativeMomentTwoCoreClifford
