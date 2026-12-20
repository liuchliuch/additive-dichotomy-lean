import AdditiveDichotomyRebuild.NativeCyclicActualChargeMoments
import AdditiveDichotomyRebuild.NativePhysicalWireAlternatingFaithful
import AdditiveDichotomyRebuild.NativeCyclicWeilClassifiedSector
import AdditiveDichotomyRebuild.NativeCyclicWeilGraphMatching
import AdditiveDichotomyRebuild.NativeFiniteLocalMomentReduction

/-! Finite local classification and fusion apply to the literal
even-width cubic charges. -/
namespace AdditiveDichotomyRebuild.NativeCyclicActualGauge

open GateSemantics ProjectiveTower Representation TensorSquareReduction
open HomogeneousRayReflection Filter SparseWidthSeparation SparseDensityLimits
open NativeCyclicChargeNormalizer NativeCyclicWeilFusion NativeFiniteTowerActualC3Reduction
open NativeDihedralSocleExtraction NativeWeilFusionCapacity
open NativeFiniteLocalMomentDegreesWithPairing ExactDyadicResonance
open NativePhysicalWireAlternatingFaithful
open NativeClassTwoOperatorSystemRepresentatives NativeParityOrthogonalGraph
open NativeCanonicalWeilCenter
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- A physical charge carries the witnessed moment classification and
the projective core used by the fused graph. -/
structure ActualCubicClassifiedMoment
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (he : HasExactUnaryCharacters G) (hH : FramedCyclic G)
    (a : ℂ) (ha : IsPrimitiveRoot a 3) (F : Type) [Field F]
    (cutoff n : ℕ) [Fintype (widthGroup G n)] (i : Fin 3) where
  physical : ActualCubicMoment G hf hm he hH a ha cutoff n i
  projectiveCore : ClassifiedSector F
    (projectivize (cubicPhysicalMultiplicity G hf hm he hH a ha n i)) n
  identity : a^(i:ℕ) = 1 → Nonempty (CyclicMomentThreeSocle physical.action n)
  nonidentity : a^(i:ℕ) ≠ 1 →
    FiniteMoment.fourthMoment (fun g => (physical.action g).val) = 2 ∧
      Nonempty (CyclicMomentTwoSocle physical.action n)

private theorem cubicDegree_gt_wire_count {n : ℕ} (h6 : 6 ≤ n) (b : Bool) :
    ((n+1 : ℕ) : ℝ) < cyclicDegree b n := by
  have hn : 3*(n+1)+1 < 2^n := by
    induction n, h6 using Nat.le_induction with
    | base => decide
    | succ n h ih =>
      rw [pow_succ]
      omega
  have hn' : (3:ℝ)*((n:ℝ)+1)+1 < (2:ℝ)^n := by exact_mod_cast hn
  cases b <;> simp [cyclicDegree] <;> linarith

/-- The original physical wire permutations inject projectively on
each even cubic charge in its actual matrix coordinates. -/
theorem actualCubicMoment_bigAlternating
    {G : GateLibrary} {hf : AllWidthsProjectivelyFinite G} {hm : ¬ SatisfiesMonomialCondition G}
    {he : HasExactUnaryCharacters G} {hH : FramedCyclic G}
    {a : ℂ} {ha : IsPrimitiveRoot a 3} {cutoff n : ℕ} [Fintype (widthGroup G n)] {i : Fin 3}
    (M : ActualCubicMoment G hf hm he hH a ha cutoff n i)
    (h6 : 6 ≤ n) (hLarge : wireAlternatingCutoff ≤ n) (hEven : Even n)
    (hsym : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g))) :
    BigWireAlternating (sectorImage (matrixUnitHom M.action)) := by
  classical
  let ζ := chargeRoot a ha i
  let hQ (g : widthGroup G n) : Commute (cubicChargeUnit n) g.val :=
    (native_collective_symmetry_commutes_widthGroup G canonicalCubicUnary
      canonicalCubicUnary_unitary hsym g).symm
  let W := (physicalPermutationHom n).codRestrict (widthGroup G n) (physicalPermutation_mem_widthGroup G)
  let D := (collectiveOperator canonicalCubicUnary n).eigenspace (ζ : ℂ)
  let E := (cubicMultiplicityEquiv G hf hm he hH hEven ζ (chargeRoot_cube a ha i) hQ).symm.trans
    M.equivariance
  let J : (Fin M.degree → ℂ) →ₗ[ℂ] (Bits n → ℂ) :=
    D.subtype.comp E.symm.toLinearEquiv.toLinearMap
  have hJ : Function.Injective J := Subtype.val_injective.comp E.symm.toLinearEquiv.injective
  have hEquiv (σ : Equiv.Perm (Fin n)) (x : Fin M.degree → ℂ) :
      J ((matrixUnitHom M.action (W σ)).val *ᵥ x) =
        applyMatrix (physicalPermutation σ) (J x) := by
    have h := congrArg (fun T => (T x : D).val)
      (E.symm.toIntertwiningMap.isIntertwining' (W σ))
    exact h
  have hd : n+1 < Fintype.card (Fin M.degree) := by
    rw [Fintype.card_fin]
    exact_mod_cast (show ((n+1:ℕ):ℝ) < (M.degree:ℝ) from
      M.degree_eq.symm ▸ cubicDegree_gt_wire_count h6 (decide (a^(i:ℕ)=1)))
  let f := (sectorProjection (matrixUnitHom M.action)).comp
    (W.comp (alternatingGroup (Fin n)).subtype)
  have hInj := projective_physical_alternating_injective (by omega : 5 ≤ n)
    (matrixUnitHom M.action) W J hJ hEquiv hd
  exact bigWireAlternating_of_injective_wire hLarge f (fun _ _ h => hInj (congrArg Subtype.val h))

/-- At a common good even width the finite moment witnesses have the
actual appropriate signs and the actual projective binary-unitary socles. -/
theorem eventually_cubic_width_witnesses
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (he : HasExactUnaryCharacters G) (hH : FramedCyclic G)
    (a : ℂ) (ha : IsPrimitiveRoot a 3) (hF : Nat.card F = 4)
    (hfinite : ∀ n, Finite (widthGroup G n))
    (hp : ¬ SatisfiesProductCondition G) (hno : homogeneousRaySet G = ∅)
    (hsym : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g)))
    {cutoff : ℕ} (hc : 5 ≤ cutoff) (remaining : LocalAlmostSimpleRemainingAbove cutoff) :
    HasNaturalDensityZero (cyclicDegreeExceptions ∅) ∧
      ∀ᶠ n in atTop, Even n → n ∉ cyclicDegreeExceptions ∅ →
        letI : Finite (widthGroup G n) := hfinite n
        letI : Fintype (widthGroup G n) := Fintype.ofFinite _
        ∀ i, Nonempty (ActualCubicClassifiedMoment G hf hm he hH a ha F cutoff n i) := by
  let B := max cutoff finiteMomentSocleCutoff
  have hB5 : 5 ≤ B := hc.trans (le_max_left _ _)
  let C := local_fourth_moment_classification_of_almostSimple hB5
    (local_almostSimple_moment_classification_of_remaining remaining)
  have hB : (1333 : ℝ) ≤ (B : ℝ) := by
    suffices 1333 ≤ B by exact_mod_cast this
    have h₁ : 1333 ≤ (2:ℕ)^78 := by decide
    have h₂ : (2:ℕ)^78 ≤ finiteMomentSocleCutoff := by
      unfold finiteMomentSocleCutoff
      exact (le_max_left _ _).trans (Nat.le_succ _)
    exact h₁.trans (h₂.trans (le_max_right _ _))
  obtain ⟨hDensity,hLarge⟩ := eventually_cyclic_only_binary ∅ (by simp) (B : ℝ)
  refine ⟨hDensity,?_⟩
  filter_upwards [hLarge,eventually_actual_cubic_moments G hf hm he hH a ha hfinite hp hno hsym cutoff,
    eventually_ge_atTop 6,eventually_ge_atTop wireAlternatingCutoff] with n hLarge hMoments h6 hWire
  intro hn hGood
  letI : Finite (widthGroup G n) := hfinite n
  letI : Fintype (widthGroup G n) := Fintype.ofFinite _
  intro i
  obtain ⟨M⟩ := hMoments hn i
  have hAlt := actualCubicMoment_bigAlternating M h6 hWire hn hsym
  let ζ := a^(i:ℕ)
  let b := decide (ζ=1)
  have hd : (M.degree : ℝ) = cyclicDegree b n := M.degree_eq
  obtain ⟨hSize,hNoTwo⟩ := hLarge hGood b
  have hcut : B ≤ M.degree := by
    have hdeg : (B : ℝ) ≤ (M.degree : ℝ) := by
      rw [hd]
      exact hSize.le
    exact_mod_cast hdeg
  have hBig := hB.trans_lt hSize
  let transport (D : ClassifiedSector F (projectivize (MultiplicityBellForms.representation M.action)) n) :
      ClassifiedSector F (projectivize (cubicPhysicalMultiplicity G hf hm he hH a ha n i)) n :=
    classifiedSector_of_representation_equiv D M.equivariance.symm
  rcases M.moment with hM | ⟨hM,hForm⟩
  · obtain ⟨hKind,_⟩ :=
      cyclic_type_of_local_degree h6 hn b hd hGood hBig hNoTwo M.action (C.unitary M.action hcut hAlt hM)
    have hz : ζ ≠ 1 := by intro hz; simp [b,hz] at hKind
    obtain ⟨W⟩ := cyclic_moment_two_socle remaining h6 hn hGood
      (by simpa [b,hz] using hd) (by simpa [b,hz,B] using hSize)
      (by simpa [b,hz] using hNoTwo) M.action hAlt hM
    obtain ⟨D⟩ := W.classified hF hM
    exact ⟨⟨M,transport D,fun h => (hz h).elim,fun _ => ⟨hM,⟨W⟩⟩⟩⟩
  · rcases C.form M.action hcut hAlt hM hForm with ho | hs
    · obtain ⟨hKind,_⟩ := cyclic_type_of_local_degree h6 hn b hd hGood hBig hNoTwo M.action ho
      have hz : ζ = 1 := by by_contra hz; simp [b,hz] at hKind
      obtain ⟨W⟩ := cyclic_moment_three_socle remaining h6 hn hGood
        (by simpa [b,hz] using hd) (by simpa [b,hz,B] using hSize)
        (by simpa [b,hz] using hNoTwo) M.action hAlt hForm
      obtain ⟨D⟩ := W.classified hF
      exact ⟨⟨M,transport D,fun _ => ⟨W⟩,fun h => (h hz).elim⟩⟩
    · have ht := (cyclic_type_of_local_degree h6 hn b hd hGood hBig hNoTwo M.action hs).1
      by_cases hz : ζ=1 <;> simp [b,hz] at ht

theorem eventually_cubic_width_classifications
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (he : HasExactUnaryCharacters G) (hH : FramedCyclic G)
    (a : ℂ) (ha : IsPrimitiveRoot a 3) (hF : Nat.card F = 4)
    (hfinite : ∀ n, Finite (widthGroup G n))
    (hp : ¬ SatisfiesProductCondition G) (hno : homogeneousRaySet G = ∅)
    (hsym : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g)))
    {cutoff : ℕ} (hc : 5 ≤ cutoff) (remaining : LocalAlmostSimpleRemainingAbove cutoff) :
    HasNaturalDensityZero (cyclicDegreeExceptions ∅) ∧
      ∀ᶠ n in atTop, Even n → n ∉ cyclicDegreeExceptions ∅ →
        Nonempty (CubicPhysicalSectorModels G hf hm he hH a ha F n) := by
  obtain ⟨hB,hW⟩ := eventually_cubic_width_witnesses G hf hm he hH a ha hF
    hfinite hp hno hsym hc remaining
  refine ⟨hB,?_⟩
  filter_upwards [hW] with n hn
  intro heven hgood
  exact ⟨fun i => ((hn heven hgood i).some).projectiveCore⟩

/-- The finite moments construct the graph on the original width
group, so only the three literal matrix comparisons remain. -/
abbrev CubicChargeComparisonSupplier (hF : Nat.card F = 4) : Prop :=
  ∀ (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hfinite : ∀ n, Finite (widthGroup G n)),
    ¬ SatisfiesProductCondition G → ∀ (hm : ¬ SatisfiesMonomialCondition G)
      (he : HasExactUnaryCharacters G), homogeneousRaySet G = ∅ →
    ∀ (hH : FramedCyclic G),
      (∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g))) →
    ∀ a (ha : IsPrimitiveRoot a 3), ∃ E N,
      HasNaturalDensityZero E ∧ CubicGraphChargeRecognition G hf hm he hH a ha hF hfinite E N

theorem cubicGraphWeilSupplier_of_moments_and_charge_comparison
    {cutoff : ℕ} (hc : 5 ≤ cutoff) (remaining : LocalAlmostSimpleRemainingAbove cutoff)
    (hF : Nat.card F = 4) (compare : CubicChargeComparisonSupplier hF) :
    CubicGraphWeilSupplier hF := by
  intro G hf hfinite hp hm he hno hH hsym a ha
  obtain ⟨hB,hModels⟩ := eventually_cubic_width_classifications G hf hm he hH a ha hF
    hfinite hp hno hsym hc remaining
  obtain ⟨N,hModels⟩ := eventually_atTop.mp hModels
  obtain ⟨E,M,hE,hCompare⟩ := compare G hf hfinite hp hm he hno hH hsym a ha
  refine native_cubic_graphWeilRecognition_of_width_classifications G hf hm he hH a ha
    hF hfinite (cyclicDegreeExceptions ∅ ∪ E) (hasNaturalDensityZero_union hB hE)
    (max N M) (fun n hn hEven _ hnB => ?_) (fun n hn hn8 hEven hThree hnB => ?_)
  · exact hModels n ((le_max_left _ _).trans hn) hEven (fun h => hnB (Or.inl h))
  · exact hCompare n ((le_max_right _ _).trans hn) hn8 hEven hThree (fun h => hnB (Or.inr h))

end
end AdditiveDichotomyRebuild.NativeCyclicActualGauge
