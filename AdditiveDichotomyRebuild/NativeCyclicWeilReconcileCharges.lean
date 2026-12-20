import AdditiveDichotomyRebuild.NativeCyclicWeilBellChargeMatch
import AdditiveDichotomyRebuild.NativeCyclicWeilFieldChange
import AdditiveDichotomyRebuild.NativeCyclicWeilNonrealCoreMatch
import AdditiveDichotomyRebuild.NativeCyclicWeilBellExists

/-! The first nonreal charge fixes the parameterization of the common
ordinary core. The identity charge is invariant under the remaining
canonical reparameterization, and Bell gives the conjugate charge. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilFusion

open GateSemantics Matrix ProjectiveTower Representation UnaryCharacterExactification
open TensorSquareReduction (HasExactUnaryCharacters)
open NativeDihedralSocleExtraction NativeCyclicActualGauge NativeCyclicWeilBellExchange
open NativeCyclicChargeNormalizer NativeCanonicalWeilOrbits NativeCanonicalPauliFrame
open NativePauliNormalizerTrace NativeExtraspecialOperatorBasis NativeBellCharacterBridge
open NativeFiniteTowerActualC3Reduction
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Ordinary matching of one charge, with parameters determined by an
individual genuine socle comparison. -/
def ReindexedCubicChargeMatch {n : ℕ} (σ ρ : StandardSU F n →* AmbientGroup n)
    (hσ : ∀ g, Commute (cubicChargeUnit n) (σ g))
    (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g)) (ζ : ℂ) : Prop :=
  ∃ (β : MulAut (StandardSU F n)) (E : cubicChargeEigenspace n ζ ≃ₗ[ℂ] cubicChargeEigenspace n ζ),
    ∀ g x, E (actualCubicChargeAction σ hσ ζ g x) = actualCubicChargeAction ρ hρ ζ (β g) (E x)

/-- Two exact individual charge matches need not start with the same
parameterization. One global reparameterization suffices for all charges. -/
theorem cubicGraphWeilMatch_of_two_reindexed_charges
    (hF : Nat.card F = 4) (G : GateLibrary) (hexact : HasExactUnaryCharacters G)
    (B : NativeBellForm G) (hH : FramedCyclic G)
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g)))
    {n m d : ℕ} [Fintype (widthGroup G n)] (hn : 8 ≤ n) (he : Even n) (h₃ : 3 ∣ n)
    (a : ℂ) (ha : IsPrimitiveRoot a 3)
    (u : StandardSU F n →* WidthResidual (widthGroup G n)) (hu : Function.Surjective u)
    (hm : WidthResidual (widthGroup G n) = derivedSeries (widthGroup G n) m)
    (hWidth : ∀ g : widthGroup G n, Commute (cubicChargeUnit n) g.val)
    (A : widthGroup G n →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 3 ≤ d)
    (eA : Representation.Equiv (actualCubicChargeAction (widthGroup G n).subtype hWidth a)
      (MultiplicityBellForms.representation A))
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (w : Fˣ) (hw : w ≠ 1) (R : GL (Fin n) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
    (ρ : StandardSU F n →* AmbientGroup n) (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hId : ReindexedCubicChargeMatch (nativeAmbientResidualCover u) ρ (fun g => hWidth (u g).val) hρ 1)
    (hNonreal : ReindexedCubicChargeMatch (nativeAmbientResidualCover u) ρ
      (fun g => hWidth (u g).val) hρ a) : Nonempty (CubicGraphWeilMatch G n a ρ hρ) := by
  obtain ⟨β₀,E₀,hE₀⟩ := hId
  obtain ⟨β₁,E₁,hE₁⟩ := hNonreal
  let v := u.comp β₁.symm.toMonoidHom
  let V := (WidthResidual (widthGroup G n)).subtype.comp v
  have hv : Function.Surjective v := hu.comp β₁.symm.surjective
  have hvRange := nativeAmbientResidualCover_range v hv hm
  let α := β₁.symm.trans β₀
  obtain ⟨T⟩ := canonical_identity_charge_equiv_of_automorphism hF (by omega) h₃ w hw R hR ρ hAct hρ α
  refine cubicGraphWeilMatch_of_bell_and_two_charges hF G hexact B hH symmetry hn he a ha V hvRange
    hWidth (by simpa only [Fintype.card_fin] using hd) A eA hM
    w hw (conjEquiv R hR) ρ hρ hAct ?_ ?_
  · refine ⟨E₀.trans T.toLinearEquiv.symm,fun g => ⟨1,fun x => ?_⟩⟩
    change T.symm (E₀ (actualCubicChargeAction (nativeAmbientResidualCover u)
      (fun j => hWidth (u j).val) 1 (β₁.symm g) x)) =
      ((1:ℂˣ):ℂ) • actualCubicChargeAction ρ hρ 1 g (T.symm (E₀ x))
    rw [hE₀,Units.val_one,one_smul]
    exact LinearMap.congr_fun (T.symm.toIntertwiningMap.isIntertwining' g) (E₀ x)
  · refine ⟨E₁,fun g => ⟨1,fun x => ?_⟩⟩
    change E₁ (actualCubicChargeAction (nativeAmbientResidualCover u)
      (fun j => hWidth (u j).val) a (β₁.symm g) x) =
      ((1:ℂˣ):ℂ) • actualCubicChargeAction ρ hρ a g (E₁ x)
    rw [hE₁,β₁.apply_symm_apply,Units.val_one,one_smul]

end
end AdditiveDichotomyRebuild.NativeCyclicWeilFusion
