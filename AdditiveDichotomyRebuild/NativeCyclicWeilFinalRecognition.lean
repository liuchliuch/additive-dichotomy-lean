import AdditiveDichotomyRebuild.NativeCyclicWeilReconcileCharges
import AdditiveDichotomyRebuild.NativeCyclicActualChargeClassification

/-! The actual good-width socles and the original Bell form combine
individual charge recognition into the prepared cubic rigidity input. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilFusion

open GateSemantics Matrix ProjectiveTower Representation UnaryCharacterExactification
open HomogeneousRayReflection Filter SparseWidthSeparation SparseDensityLimits
open NativeDihedralSocleExtraction NativeCyclicActualGauge NativeCyclicChargeNormalizer
open NativeCanonicalWeilOrbits NativeCanonicalPauliFrame NativePauliNormalizerTrace
open NativeExtraspecialOperatorBasis NativeFiniteTowerActualC3Reduction NativeBellCharacterBridge
open NativeFiniteLocalMomentDegreesWithPairing NativeMultiplicityMoments
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The individual recognizers take the actual faithful socles from the
finite moment proof and the supplied ordinary physical residual cover. -/
structure CubicIndividualChargeRecognizers (hF : Nat.card F = 4) : Prop where
  identity : ∀ (G : GateLibrary) {n d : ℕ} [Fintype (widthGroup G n)] (he : Even n) (h₃ : 3 ∣ n)
    (A : widthGroup G n →* Matrix.unitaryGroup (Fin d) ℂ) (M : CyclicMomentThreeSocle A n)
    (u : StandardSU F n →* WidthResidual (widthGroup G n)), Function.Surjective u →
    ∀ (hQ : ∀ g : widthGroup G n, Commute (cubicChargeUnit n) g.val),
    Representation.Equiv (actualCubicChargeAction (widthGroup G n).subtype hQ 1)
      (MultiplicityBellForms.representation A) →
    ∀ (w : Fˣ) (hw : w≠1) (R : GL (Fin n) F)
      (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
      (ρ : StandardSU F n →* AmbientGroup n)
      (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g)),
      FiniteMomentCommutant.IsUnitary ρ →
      (∀ g, RealizesAction (standardSystem n) (ρ g)
        (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g)) →
      ReindexedCubicChargeMatch (nativeAmbientResidualCover u) ρ (fun g => hQ (u g).val) hρ 1
  nonreal : ∀ (G : GateLibrary) {n d : ℕ} [Fintype (widthGroup G n)] (he : Even n) (h₃ : 3 ∣ n)
    (A : widthGroup G n →* Matrix.unitaryGroup (Fin d) ℂ) (M : CyclicMomentTwoSocle A n)
    (u : StandardSU F n →* WidthResidual (widthGroup G n)), Function.Surjective u →
    ∀ (a : ℂ), IsPrimitiveRoot a 3 →
    ∀ (hQ : ∀ g : widthGroup G n, Commute (cubicChargeUnit n) g.val),
    Representation.Equiv (actualCubicChargeAction (widthGroup G n).subtype hQ a)
      (MultiplicityBellForms.representation A) →
    ∀ (w : Fˣ) (hw : w≠1) (R : GL (Fin n) F)
      (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
      (ρ : StandardSU F n →* AmbientGroup n)
      (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g)),
      FiniteMomentCommutant.IsUnitary ρ →
      (∀ g, RealizesAction (standardSystem n) (ρ g)
        (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g)) →
      ReindexedCubicChargeMatch (nativeAmbientResidualCover u) ρ (fun g => hQ (u g).val) hρ a

/-- The prepared cubic input follows from the finite local moment
classification and the two individual Weil recognition theorems. -/
theorem cubicGraphWeilSupplier_of_moments_and_individual_recognition
    {cutoff : ℕ} (hc : 5 ≤ cutoff) (remaining : LocalAlmostSimpleRemainingAbove cutoff)
    (hF : Nat.card F = 4) (recognize : CubicIndividualChargeRecognizers hF) : CubicGraphWeilSupplier hF := by
  classical
  intro G hf hfinite hp hm he hno hH hsym a ha
  obtain ⟨hB,hModels⟩ := eventually_cubic_width_witnesses G hf hm he hH a ha hF hfinite hp hno hsym hc remaining
  obtain ⟨N,hN⟩ := eventually_atTop.mp hModels
  obtain ⟨N',hN'⟩ := eventually_atTop.mp
    (eventually_cubic_moment_three_forces_nativeBell G hf hm he hH a ha hp hno cutoff)
  let B := cyclicDegreeExceptions ∅
  refine native_cubic_graphWeilRecognition_of_residual_matcher G hf hm he hH a ha hF hfinite B hB
    (max N N') ?_ ?_
  · intro n hn hEven _ hnB
    letI : Finite (widthGroup G n) := hfinite n
    letI : Fintype (widthGroup G n) := Fintype.ofFinite _
    exact ⟨fun i => ((hN n ((le_max_left _ _).trans hn) hEven hnB i).some).projectiveCore⟩
  · intro n hn hn8 hEven hThree hnB _ m u hm₀ hu _ _ w hw R hR ρ hρU hAct hρ
    letI : Finite (widthGroup G n) := hfinite n
    letI : Fintype (widthGroup G n) := Fintype.ofFinite _
    let M (i : Fin 3) := (hN n ((le_max_left _ _).trans hn) hEven hnB i).some
    have ha1 : a ≠ 1 := ha.ne_one (by decide)
    obtain ⟨T₀⟩ := (M 0).identity (by simp)
    obtain ⟨hM₁,⟨T₁⟩⟩ := (M 1).nonidentity (by simpa using ha1)
    have hM₀ : FiniteMoment.fourthMoment (fun g => ((M 0).physical.action g).val) = 3 := by
      have h := (SourceFormNormalization.image_fourthMoment T₀.source).symm.trans T₀.moment
      rw [T₀.source_eq] at h
      exact h
    obtain ⟨nativeBell⟩ := hN' n ((le_max_right _ _).trans hn) hEven 0 (M 0).physical hM₀
    let hQ (g : widthGroup G n) : Commute (cubicChargeUnit n) g.val :=
      (native_collective_symmetry_commutes_widthGroup G canonicalCubicUnary canonicalCubicUnary_unitary hsym g).symm
    have hC (i : Fin 3) : Representation.Equiv
        (actualCubicChargeAction (widthGroup G n).subtype hQ (a^(i:ℕ)))
        (MultiplicityBellForms.representation (M i).physical.action) :=
      (cubicMultiplicityEquiv G hf hm he hH hEven (chargeRoot a ha i) (chargeRoot_cube a ha i) hQ).symm.trans
        (M i).physical.equivariance
    have hCAt (i : Fin 3) {ζ : ℂ} (hζ : a^(i:ℕ) = ζ) : Representation.Equiv
        (actualCubicChargeAction (widthGroup G n).subtype hQ ζ)
        (MultiplicityBellForms.representation (M i).physical.action) := by
      subst ζ
      exact hC i
    have e₀ : Representation.Equiv (actualCubicChargeAction (widthGroup G n).subtype hQ 1)
        (MultiplicityBellForms.representation (M 0).physical.action) :=
      hCAt 0 (by simp)
    have e₁ : Representation.Equiv (actualCubicChargeAction (widthGroup G n).subtype hQ a)
        (MultiplicityBellForms.representation (M 1).physical.action) :=
      hCAt 1 (by simp)
    have hI := recognize.identity G hEven hThree _ T₀ u hu hQ e₀ w hw R hR ρ hρ hρU hAct
    have hNReal := recognize.nonreal G hEven hThree _ T₁ u hu a ha hQ e₁ w hw R hR ρ hρ hρU hAct
    exact cubicGraphWeilMatch_of_two_reindexed_charges hF G he nativeBell hH hsym hn8 hEven hThree a ha u hu hm₀
      hQ _ (by have := (M 1).physical.above; omega) e₁ hM₁ w hw R hR ρ hρ hAct hI hNReal

end
end AdditiveDichotomyRebuild.NativeCyclicWeilFusion
