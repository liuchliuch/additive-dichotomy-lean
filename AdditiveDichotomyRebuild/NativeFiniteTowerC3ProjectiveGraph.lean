import AdditiveDichotomyRebuild.NativeFiniteTowerActualC3Reduction
import AdditiveDichotomyRebuild.NativeCanonicalWeilOrdinaryRecognition

/-! The projective graph of the actual terminal derived subgroup already
supplies the ordinary subgroup required for the cyclic descent. -/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerActualC3Reduction

open GateSemantics ProjectiveTower CommonUnaryFrame UnaryCharacterExactification UnarySymmetryGroups
open NativeFiniteUnaryAlgebraicCubicFrame NativeCyclicChargeNormalizer
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace
open NativeCanonicalWeilCenter NativeCanonicalWeilTypes NativeCanonicalWeilOrbits NativeCanonicalPauliFrame
open HomogeneousRayReflection FiniteTowerPreparation
open TensorSquareReduction
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open SparseWidthSeparation
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Work with the actual graph modulo scalar matrices. The charge comparisons
are made on the literal eigenspace restrictions of this same graph. -/
structure CubicProjectiveGraphWeilMatch (G : GateLibrary) (n : ℕ) (a : ℂ)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g)) where
  derivedIndex : ℕ
  derivedPerfect : Group.IsPerfect (derivedSeries (widthGroup G n) derivedIndex)
  action : StandardSU F n →* ProjectiveMatrixGroup (Bits n)
  range_eq : action.range =
    ((derivedSeries (widthGroup G n) derivedIndex).map (widthGroup G n).subtype).map project
  projectiveCharges : ∀ (U : StandardSU F n → AmbientGroup n)
    (hU : ∀ g, project (U g) = action g) (hUC : ∀ g, Commute (cubicChargeUnit n) (U g))
    (i : Fin 3),
    let ζ := a^(i:ℕ)
    ∃ C : MatUnit (cubicChargeIndex n ζ), ∀ g,
      project C * cubicChargeProjectiveAction ζ action U hU hUC g * (project C)⁻¹ =
        project (cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (ρ g) (hρ g)))

private theorem projective_kernel_le_center (n : ℕ) :
    (project (ι := Bits n)).ker ≤ Subgroup.center (AmbientGroup n) := by
  intro U hU
  obtain ⟨c,hc⟩ := (project_eq_iff U 1).mp (by simpa using hU)
  rw [hc,mul_one]
  exact Subgroup.mem_center_iff.mpr fun V => (FormConventionBridge.scalarMatrixUnit_commute c V).symm

/-- The ordinary lift of this graph has the actual derived range. No
charge-dependent phase homomorphism is needed to identify that range. -/
theorem CubicProjectiveGraphWeilMatch.toOrdinary
    {G : GateLibrary} {n : ℕ} {a : ℂ} {ρ : StandardSU F n →* AmbientGroup n} {hρ}
    (hF : Nat.card F = 4) (he : Even n) (hn : 8 ≤ n)
    (graph : CubicProjectiveGraphWeilMatch G n a ρ hρ) :
    Nonempty (CubicGraphWeilMatch G n a ρ hρ) := by
  classical
  have hRep (g : StandardSU F n) : graph.action g ∈ projectiveUnitaryGroup (ι := Bits n) := by
    have hh : graph.action g ∈ graph.action.range := ⟨g,rfl⟩
    rw [graph.range_eq] at hh
    obtain ⟨A,hA,hproj⟩ := hh
    obtain ⟨u,_,rfl⟩ := hA
    let v : Matrix.unitaryGroup (Bits n) ℂ :=
      ⟨u.val.val,Unitary.mem_iff.mpr (widthGroup_isUnitary u.property)⟩
    refine ⟨v,?_⟩
    have hv : Unitary.toUnits v=u.val := Units.ext rfl
    change project (Unitary.toUnits v)=graph.action g
    rw [hv]
    exact hproj
  obtain ⟨σ,_,hσ⟩ := ordinary_unitary_lift_of_even_standardSU hF he hn graph.action hRep
  have hComp : project.comp σ = graph.action := MonoidHom.ext hσ
  letI := standardSU_isPerfect hF (by omega : 4 ≤ n)
  letI : Group.IsPerfect σ.range := Group.IsPerfect.ofSurjective (f:=σ.rangeRestrict) σ.rangeRestrict_surjective
  letI : Group.IsPerfect (derivedSeries (widthGroup G n) graph.derivedIndex) := graph.derivedPerfect
  letI : Group.IsPerfect ((derivedSeries (widthGroup G n) graph.derivedIndex).map
      (widthGroup G n).subtype) := Group.IsPerfect.map _
  have hRange : σ.range = (derivedSeries (widthGroup G n) graph.derivedIndex).map
      (widthGroup G n).subtype := by
    apply perfect_subgroups_eq_of_same_central_image project (projective_kernel_le_center n)
    rw [←MonoidHom.range_comp,hComp,graph.range_eq]
  refine ⟨⟨graph.derivedIndex,σ,hRange,fun hQ i => ?_⟩⟩
  let ζ := a^(i:ℕ)
  obtain ⟨C,hC⟩ := graph.projectiveCharges σ hσ hQ i
  refine projective_charge_match_of_coordinate_conjugacy σ ρ hQ hρ ζ C (fun g => ?_)
  rw [map_mul,map_mul,map_inv]
  have hc := hC g
  have hh := cubicChargeProjectiveAction_eq ζ graph.action σ hσ hQ g (σ g) (hQ g) (hσ g)
  change project C * cubicChargeProjectiveAction ζ graph.action σ hσ hQ g * (project C)⁻¹ = _ at hc
  rw [hh] at hc
  exact hc

/-- The remaining projective graph and Weil identities on the actual framed
tower at simultaneous good widths. -/
def CubicProjectiveGraphWeilRecognition (G : GateLibrary) (hF : Nat.card F = 4) (a : ℂ) : Prop :=
  ∃ (B : Set ℕ) (cutoff : ℕ), HasNaturalDensityZero B ∧
    ∀ (n : ℕ), cutoff ≤ n → 8 ≤ n → Even n → 3 ∣ n → n ∉ B →
      ∀ (w : Fˣ) (hw : w ≠ 1) (R : GL (Fin n) F)
        (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
        (ρ : StandardSU F n →* AmbientGroup n),
        FiniteMomentCommutant.IsUnitary ρ →
        (∀ g, RealizesAction (standardSystem n) (ρ g)
          (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g)) →
        ∀ (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g)),
          Nonempty (CubicProjectiveGraphWeilMatch G n a ρ hρ)

theorem CubicProjectiveGraphWeilRecognition.toOrdinary
    {G : GateLibrary} {hF : Nat.card F = 4} {a : ℂ}
    (h : CubicProjectiveGraphWeilRecognition G hF a) : CubicGraphWeilRecognition G hF a := by
  obtain ⟨B,cutoff,hB,hGood⟩ := h
  refine ⟨B,max cutoff 8,hB,fun n hn he hd hnb w hw R hR ρ hU hAct hρ => ?_⟩
  have hCut : cutoff ≤ n := (le_max_left _ _).trans hn
  have hn₈ : 8 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨graph⟩ := hGood n hCut hn₈ he hd hnb w hw R hR ρ hU hAct hρ
  exact graph.toOrdinary hF he hn₈

abbrev CubicProjectiveGraphWeilSupplier (hF : Nat.card F = 4) : Prop :=
  ∀ (J : GateLibrary), AllWidthsProjectivelyFinite J → (∀ n, Finite (widthGroup J n)) →
    ¬ SatisfiesProductCondition J → ¬ SatisfiesMonomialCondition J →
    HasExactUnaryCharacters J → homogeneousRaySet J = ∅ →
    H J = Subgroup.closure ({projectivize (ofFrame canonicalCubicFrame)} : Set PU2) →
    (∀ g, Commute (J.matrix g) (tensorPower canonicalCubicUnary (J.arity g))) →
    ∀ a, IsPrimitiveRoot a 3 → CubicProjectiveGraphWeilRecognition J hF a

theorem CubicProjectiveGraphWeilSupplier.toOrdinary {hF : Nat.card F = 4}
    (h : CubicProjectiveGraphWeilSupplier hF) : CubicGraphWeilSupplier hF := by
  intro J hf hOrd hp hm he hno hH hsym a ha
  exact (h J hf hOrd hp hm he hno hH hsym a ha).toOrdinary

end
end AdditiveDichotomyRebuild.NativeFiniteTowerActualC3Reduction
