import AdditiveDichotomyRebuild.NativeCyclicChargeNormalizerCollective
import AdditiveDichotomyRebuild.NativeLocalFrameDescent

/-! A cyclic block normalizer and the chargewise Clifford action yield the
original gate-library Clifford condition. The common-core and block
alignment hypotheses enter as the literal local-centralizer action. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics NumberConservingTower ProjectiveTower
open NativeLocalFrameDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem chargePhases_commutes_permutation {n : ℕ} (t : Fin 3 → ℂ)
    (σ : Equiv.Perm (Fin n)) :
    Commute (chargePhases t) (physicalPermutation σ) := by
  have h : PreservesCharge (physicalPermutation σ) := by
    intro y x hq
    exact physicalPermutation_preservesWeight σ y x (fun hw => hq (congrArg (· % 3) hw))
  exact (chargePhases_commutes t h).symm

/-- A chargewise phase is a permutation-invariant Clifford twist. -/
theorem twist_of_chargePhases {n : ℕ} {A W : QubitMatrix n}
    (t : Fin 3 → ℂ) (hW : IsCliffordUnitary W) (hA : A = chargePhases t * W) :
    PermInvariantCliffordTwist A :=
  ⟨chargePhases t,W,hA,hW,chargePhases_commutes_permutation t⟩

/-- The cyclic untwisting implication for the original ordered placements
and original gate library. -/
theorem cyclicClifford_of_blockNormalizer (G : GateLibrary) {n k : ℕ}
    (hk₃ : 3 ≤ k) (hk : k < n) (hwidth : ∀ g, G.arity g < n)
    (a ω : ℂ) (ha : a ≠ 0) (hω : IsPrimitiveRoot ω 3)
    (C : QubitMatrix n) (hC : IsUnitary C)
    (alignment : ∀ J : Finset (Fin n), J.card = k → ∀ A,
      LiteralBlock (unaryCharge a ω) J A →
        LiteralBlock (unaryCharge a ω) J (C * A * C.conjTranspose))
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower (unaryCharge a ω) (G.arity g)))
    (hgate : ∀ q : GateApplication G n, PermInvariantCliffordTwist
      (C * place q.placement (G.matrix q.gate) * C.conjTranspose))
    (hswap : ∀ i j : Fin n, i ≠ j → PermInvariantCliffordTwist
      (C * physicalPermutation (Equiv.swap i j) * C.conjTranspose)) :
    SatisfiesCliffordCondition G := by
  classical
  obtain ⟨b,z,hz,t,ht,hfac,_⟩ := chargeNetNormalizer_collective a ω ha hω hC hk₃ hk alignment
  let anchor : Fin n := ⟨0, by omega⟩
  have connected (i : Fin n) : Relation.ReflTransGen (· ≠ ·) anchor i := by
    by_cases hi : i = anchor
    · subst i
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (fun h => hi h.symm)
  apply libraryClifford_of_localFrameDescent G (by omega) hwidth (· ≠ ·) anchor connected
    (fun i => unaryPhase b (z i)) (fun i => unaryPhase_unitary b (z i) (hz i))
    C (chargePhases t) (chargePhases_unitary t ht) hfac
  · intro q
    have h := (preservesCharge_iff_commutes_collective a ω ha hω _).mpr (symmetry q.gate).eq
    exact (chargePhases_commutes t ((preservesCharge_place_iff q.placement _).mpr h)).symm
  · intro i j _
    exact chargePhases_commutes_permutation t (Equiv.swap i j)
  · exact hgate
  · exact hswap

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
