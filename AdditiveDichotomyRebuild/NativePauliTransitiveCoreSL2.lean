import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.SL2ModulesInternal

/-! In the rank-one field-linear candidate, every nontrivial irreducible
binary module has half-dimensional involution displacement. This uses
the existing Frobenius descent and fixed-space count for Steinberg's
tensor factors. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open CFSG.QuasithinUnique.Setup.SL2Modules
open Module
open scoped MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000

variable {F W : Type*} [Field F] [Fintype F]
variable [AddCommGroup W] [Module (ZMod 2) W] [Finite W]

/-- No identification with the natural field-linear module is required.
Each nontrivial involution has displacement rank half the binary dimension. -/
theorem sl2_involution_binary_displacement_half {s : ℕ} (hs : 1 ≤ s)
    (hF : Fintype.card F = 2^s) (ρ : Representation (ZMod 2) SL(2,F) W)
    (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1)
    (a : SL(2,F)) (ha1 : a ≠ 1) (ha2 : a*a = 1) :
    2 * finrank (ZMod 2) (ρ a - LinearMap.id).range = finrank (ZMod 2) W := by
  classical
  have : CharP F 2 := charP_two_of_card_eq hF
  have : Fact ρ.IsIrreducible := ⟨hirr⟩
  have : Finite (EndRing ρ) := finite_endRing ρ
  have : FiniteDimensional (ZMod 2) (EndRing ρ) := Module.Finite.of_finite
  have : FiniteDimensional (EndRing ρ) W := Module.Finite.of_finite
  have : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨e,_,hE,hdescent⟩ := binary_SL2_irreducible_Frobenius_descent hs hF ρ hnt
  let b := Module.finBasis (EndRing ρ) W
  obtain ⟨K,_,_,_,ιF,ιD,J,hJ,_,⟨φ⟩,_,hW⟩ := hdescent b
  have hfix := natCard_fixW_involution ρ b ιF ιD J hJ φ a ha1 ha2
  let D : W →ₗ[ZMod 2] W := ρ a - LinearMap.id
  have hfix_ker : Nat.card {w : W // ρ a w = w} = Nat.card D.ker := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun w => ?_
    change ρ a w = w ↔ w ∈ D.ker
    rw [LinearMap.mem_ker]
    change ρ a w = w ↔ ρ a w - w = 0
    exact sub_eq_zero.symm
  have he : finrank (ZMod 2) (EndRing ρ) = e := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := EndRing ρ)
    rw [hE,Nat.card_zmod] at h
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2) h).symm
  have hker : finrank (ZMod 2) D.ker = e * 2^(J.card-1) := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := D.ker)
    rw [← hfix_ker,hfix,hE,← pow_mul,Nat.card_zmod] at h
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2) h).symm
  have hdim : finrank (ZMod 2) W = 2 * (e * 2^(J.card-1)) := by
    calc
      _ = e * 2^J.card := by rw [← Module.finrank_mul_finrank (ZMod 2) (EndRing ρ) W,he,hW]
      _ = _ := by
        have hj := Finset.card_pos.mpr hJ
        conv_lhs => rw [show J.card = J.card-1+1 by omega,pow_succ]
        ring
  have ht := D.finrank_range_add_finrank_ker
  change 2 * finrank (ZMod 2) D.range = finrank (ZMod 2) W
  omega

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
