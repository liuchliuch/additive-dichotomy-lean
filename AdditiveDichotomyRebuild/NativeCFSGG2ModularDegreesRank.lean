import AdditiveDichotomyRebuild.NativeCFSGG2ModularDegreesPrime
import AdditiveDichotomyRebuild.NativeCFSGSymplecticModularDegreesRank

/-! Full F₂ dimension bounds for actual G₂(2^s) actions.  The generic
binary p-rank estimate is reused from the symplectic argument; no
absolute-degree or field-of-definition certificate is assumed. -/
namespace AdditiveDichotomyRebuild.NativeCFSGG2ModularDegrees
open CFSG.Open Module
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [Finite F] {s : ℕ}
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

/-- Every faithful binary action of actual G₂(2^s) has dimension ≥ 6s. -/
theorem faithful_finrank_ge_six_mul (hF : Nat.card F = 2 ^ s) (hs : 2 ≤ s)
    (ρ : G2 F →* (V ≃ₗ[ZMod 2] V)) (hf : Function.Injective ρ) :
    6 * s ≤ finrank (ZMod 2) V := by
  obtain ⟨p, hp, hp2, hord, hdvd⟩ := exists_dimension_prime hF hs
  have hlow : 1 ≤ CFSG.pRank p (G2 F) := by
    rw [CFSG.SectionRank.pRank_eq_open_pRank_top]
    exact CFSG.one_le_pRank_of_dvd_card hp hdvd
  have hbound := hlow.trans
    (NativeCFSGSymplecticModularDegrees.faithful_binary_rank_bound hp hp2 ρ hf)
  rw [hord] at hbound
  simpa only [one_mul] using (Nat.le_div_iff_mul_le (by omega : 0 < 6 * s)).mp hbound

/-- Nontriviality, rather than supplied faithfulness, suffices. -/
theorem nontrivial_finrank_ge_six_mul
    (hF : Nat.card F = 2 ^ s) (hs : 2 ≤ s)
    (ρ : G2 F →* (V ≃ₗ[ZMod 2] V)) (hnt : ρ ≠ 1) :
    6 * s ≤ finrank (ZMod 2) V :=
  faithful_finrank_ge_six_mul hF hs ρ (action_injective_of_ne_one hF hs ρ hnt)

/-- Direct-product p-ranks give the sum of the full binary degrees. -/
theorem faithful_pi_finrank_ge {ι : Type} [Fintype ι]
    (hF : Nat.card F = 2 ^ s) (hs : 2 ≤ s)
    (ρ : (ι → G2 F) →* (V ≃ₗ[ZMod 2] V)) (hf : Function.Injective ρ) :
    Fintype.card ι * (6 * s) ≤ finrank (ZMod 2) V := by
  obtain ⟨p, hp, hp2, hord, hdvd⟩ := exists_dimension_prime hF hs
  have hlow : 1 ≤ CFSG.pRank p (G2 F) := by
    rw [CFSG.SectionRank.pRank_eq_open_pRank_top]
    exact CFSG.one_le_pRank_of_dvd_card hp hdvd
  have hprod : Fintype.card ι ≤ CFSG.pRank p (ι → G2 F) := by
    rw [CFSG.Quasithin.H13.NQBlock.pRank_pi_eq (fun _ : ι => G2 F) hp]
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
      (Finset.sum_le_sum (s := Finset.univ) (fun (_ : ι) _ => hlow))
  have hbound := hprod.trans
    (NativeCFSGSymplecticModularDegrees.faithful_binary_rank_bound hp hp2 ρ hf)
  rw [hord] at hbound
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 6 * s)).mp hbound

end
end AdditiveDichotomyRebuild.NativeCFSGG2ModularDegrees
