import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSemilinear
import CFSG.Foundations.Basic
import Mathlib.LinearAlgebra.Determinant

/-! A physical rank-two swap rules out semilinear extraspecial models
with scalar commutators in the prime-rank affine rank-three case. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliTransitiveCore NativeParityPrimeCore NativePauliNormalizerTrace
open Module
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P F : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)]
  [Field F] [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F]
  [Module F (Additive P)] [FiniteDimensional F (Additive P)] [IsScalarTower (ZMod 2) F (Additive P)]
  {d : ℕ} {e : Bit}

variable (s : System P (parityLabels (d+1) e))
    (L : Subgroup (SectorUnitary d e))
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation e τ ∈ L)

include hperm in
/-- The original wire transposition bounds the scalar field by four.
In the four-element field, a nontrivial scalar commutator would force
three to divide the original logical rank via its determinant. -/
theorem no_scalar_commutator_of_semilinear_rank_three
    (hd : 2 < d) (h3 : ¬ 3 ∣ d)
    (hsem : ∀ g : PauliQuotient s L hN, ∃ σ : F ≃+* F,
      ∀ (c : F) (x : Additive P), binaryAction g.val (c • x) = σ c • binaryAction g.val x)
    (a b : Additive P ≃ₗ[F] Additive P) (c : Fˣ) (hc : c ≠ 1)
    (hcomm : (⁅a,b⁆ : Additive P ≃ₗ[F] Additive P).toLinearMap =
      (c : F) • LinearMap.id) : False := by
  let : Finite F := Module.finite_of_finite (ZMod 2)
  have hfield := field_degree_dvd_two_of_semilinear_quotient s L hN hperm hd hsem
  have hcard : Nat.card F = 2 ^ finrank (ZMod 2) F := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
  rcases (Nat.dvd_prime Nat.prime_two).mp hfield with h₁ | h₂
  · have hu : Nat.card Fˣ = 1 := by rw [Nat.card_units,hcard,h₁]; decide
    have ho := orderOf_dvd_natCard c
    rw [hu] at ho
    exact hc (orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho))
  · have hu : Nat.card Fˣ = 3 := by rw [Nat.card_units,hcard,h₂]; decide
    have ho := orderOf_dvd_natCard c
    rw [hu] at ho
    have hc3 : orderOf c = 3 := ((Nat.dvd_prime Nat.prime_three).mp ho).resolve_left
      (fun h => hc (orderOf_eq_one_iff.mp h))
    have hdim := Module.finrank_mul_finrank (ZMod 2) F (Additive P)
    rw [h₂,physical_label_dimension s] at hdim
    have he : finrank F (Additive P) = d := by omega
    have hdet : LinearEquiv.det ⁅a,b⁆ = 1 := by
      rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
      exact Commute.all _ _
    have hraw : LinearMap.det (⁅a,b⁆ : Additive P ≃ₗ[F] Additive P).toLinearMap = 1 :=
      by simpa only [LinearEquiv.coe_det,Units.val_one] using congrArg Units.val hdet
    rw [hcomm,LinearMap.det_smul,LinearMap.det_id,mul_one,he] at hraw
    have hp : c^d = 1 := Units.ext hraw
    exact h3 (hc3 ▸ orderOf_dvd_iff_pow_eq_one.mpr hp)

include hperm in
/-- In particular, an extraspecial model whose center acts faithfully by
scalars on the normalizer's extension field is impossible in the original
rank-three sector when the logical rank is prime and at least five. -/
theorem no_scalar_center_extraspecial_semilinear_rank_three
    (hd : 2 < d) (h3 : ¬ 3 ∣ d)
    (hsem : ∀ g : PauliQuotient s L hN, ∃ σ : F ≃+* F,
      ∀ (c : F) (x : Additive P), binaryAction g.val (c • x) = σ c • binaryAction g.val x)
    {E : Type*} [Group E] [Finite E] {p : ℕ} (hp : p.Prime)
    (hE : CFSG.IsExtraspecialPGroup p E)
    (f : E →* (Additive P ≃ₗ[F] Additive P)) (hf : Function.Injective f)
    (hscalar : ∀ z : Subgroup.center E, ∃ c : Fˣ,
      (f z.val).toLinearMap = (c : F) • LinearMap.id) : False := by
  obtain ⟨x,y,hxy⟩ : ∃ x y : E, ⁅x,y⁆ ≠ 1 := by
    by_contra! h
    have hbot : commutator E = ⊥ := by
      apply eq_bot_iff.mpr
      rw [commutator_def,Subgroup.commutator_le]
      intro x _ y _
      exact Subgroup.mem_bot.mpr (h x y)
    have hc : Subgroup.center E = ⊥ := hE.2.1.symm.trans hbot
    have he : Nat.card (Subgroup.center E) = p := hE.2.2.2
    rw [hc] at he
    exact hp.ne_one (by simpa using he.symm)
  have hz : ⁅x,y⁆ ∈ Subgroup.center E := by
    rw [← hE.2.1,commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  obtain ⟨c,hcz⟩ := hscalar ⟨⁅x,y⁆,hz⟩
  have hc : c ≠ 1 := by
    intro h
    apply hxy
    apply hf
    rw [map_one]
    apply LinearEquiv.toLinearMap_injective
    simpa [h] using hcz
  exact no_scalar_commutator_of_semilinear_rank_three s L hN hperm hd h3 hsem
    (f x) (f y) c hc (by rw [← map_commutatorElement]; exact hcz)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
