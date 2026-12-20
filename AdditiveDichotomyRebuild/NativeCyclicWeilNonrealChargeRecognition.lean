import AdditiveDichotomyRebuild.NativeCyclicWeilFinalRecognition
import AdditiveDichotomyRebuild.NativeCanonicalWeilChargeDual

/-! Transport the literal nonreal source action through its actual
Jordan coordinates, including the contragredient alternative. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilFusion

open GateSemantics Matrix ProjectiveTower Representation
open NativeDihedralSocleExtraction NativeCyclicChargeNormalizer
open NativeCanonicalWeilOrbits NativeCanonicalPauliFrame NativePauliNormalizerTrace
open NativeExtraspecialOperatorBasis
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The actual nonreal socle gives an ordinary match using one
parameterization of the whole original derived core. -/
theorem native_moment_two_reindexed_cubic_match
    (hF : Nat.card F = 4) (G : GateLibrary) {n d : ℕ} [Fintype (widthGroup G n)]
    (he : Even n) (A : widthGroup G n →* Matrix.unitaryGroup (Fin d) ℂ)
    (M : CyclicMomentTwoSocle A n) (u : StandardSU F n →* WidthResidual (widthGroup G n))
    (hu : Function.Surjective u) (a : ℂ) (ha : IsPrimitiveRoot a 3)
    (hQ : ∀ g : widthGroup G n, Commute (cubicChargeUnit n) g.val)
    (E : Representation.Equiv (actualCubicChargeAction (widthGroup G n).subtype hQ a)
      (MultiplicityBellForms.representation A))
    (w : Fˣ) (hw : w≠1) (R : GL (Fin n) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
    (ρ : StandardSU F n →* AmbientGroup n) (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hρU : FiniteMomentCommutant.IsUnitary ρ)
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g)) :
    ReindexedCubicChargeMatch (nativeAmbientResidualCover u) ρ (fun g => hQ (u g).val) hρ a := by
  let σ := nativeAmbientResidualCover u
  let hσ (g : StandardSU F n) : Commute (cubicChargeUnit n) (σ g) := hQ (u g).val
  let A₀ := A.comp ((WidthResidual (widthGroup G n)).subtype.comp u)
  let E₀ : Representation.Equiv (actualCubicChargeAction σ hσ a)
      (MultiplicityBellForms.representation A₀) :=
    Representation.Equiv.mk E.toLinearEquiv
      (fun g => E.toIntertwiningMap.isIntertwining' (u g).val)
  obtain ⟨α,b,D,hComp⟩ := native_moment_two_given_charge_jordan hF G he A M u hu a ha.pow_eq_one
    (ha.ne_one (by decide)) w hw (conjEquiv R hR) ρ hρ hAct
  obtain ⟨β,C,hC⟩ := actual_charge_match_of_jordan_coordinates hF (by have := M.rank_ge; omega)
    w hw (conjEquiv R hR) σ ρ hσ hρ hρU hAct a ha.pow_eq_one A₀ E₀ b D α hComp
  obtain ⟨L,hL⟩ := ordinary_charge_match_reindexed σ ρ hσ hρ a C β hC
  exact ⟨β,L,hL⟩

end
end AdditiveDichotomyRebuild.NativeCyclicWeilFusion
