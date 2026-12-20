import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOrder
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SemidirectProduct

/-! The one-dimensional semilinear group uses the actual finite field,
its multiplicative units, and its binary field automorphisms. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

noncomputable section

private def automorphismUnits (K : Type) [Field K] [Algebra (ZMod 2) K] :
    (K ≃ₐ[ZMod 2] K) →* MulAut Kˣ where
  toFun σ := Units.mapEquiv σ.toRingEquiv.toMulEquiv
  map_one' := by ext x; rfl
  map_mul' σ τ := by ext x; rfl

/-- In one dimension a semilinear map is a nonzero scalar followed by
one binary field automorphism. -/
abbrev gammaL1 (n : ℕ) :=
  (GaloisField 2 n)ˣ ⋊[automorphismUnits (GaloisField 2 n)]
    (GaloisField 2 n ≃ₐ[ZMod 2] GaloisField 2 n)

theorem gammaL1_card {n : ℕ} (hn : n ≠ 0) :
    Nat.card (gammaL1 n) = ((2:ℕ)^n-1)*n := by
  rw [gammaL1,SemidirectProduct.card,Nat.card_units,GaloisField.card 2 n hn,
    IsGalois.card_aut_eq_finrank,GaloisField.finrank 2 hn]

theorem dvd_semilinear_order_of_injective {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    (ρ : G →* gammaL1 n) (hρ : Function.Injective ρ) :
    Nat.card G ∣ ((2:ℕ)^n-1)*n := by
  rw [← gammaL1_card hn]
  exact Subgroup.card_dvd_of_injective ρ hρ

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
