import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeMoments
import AdditiveDichotomyRebuild.NativeCyclicWeilDegreeExclusion
import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeWire

/-! On common good odd physical widths, the actual three charges have
orthogonal identity type and unitary nontrivial type, at the same binary
Weil rank. The prime-power case is excluded uniformly over all primes. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower UnarySymmetryGroups HomogeneousRayReflection TensorSquareReduction
open NativeBellCharacterBridge NativeMultiplicityMoments NativeFiniteLocalMomentDegreesWithPairing
open NativeCyclicChargeNormalizer NativeDyadicMomentDegrees SparseDegreeArithmetic
open NativeClassTwoOperatorSystemRepresentatives NativeParityOrthogonalGraph
open SparseDensityLimits SparseWidthSeparation OddBaseSparseDimensions ExactDyadicResonance Filter Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
attribute [local instance] Classical.propDecidable

abbrev oddLogicalChargeDegree {n : ℕ} (hn : Odd n) (ζ : ℂ) :=
  Module.finrank ℂ (oddLogicalChargeSpace hn ζ)

theorem oddLogicalChargeDegree_three_mul_one {m : ℕ} (hn : Odd (m+1)) :
    3 * oddLogicalChargeDegree hn 1 = 2^m+2 := by
  have h := oddLogicalChargeSpace_degree_complex hn (ζ := 1) (by norm_num)
  simp only [Nat.add_sub_cancel,one_pow] at h
  have hh : ((3*oddLogicalChargeDegree hn 1:ℕ):ℂ)=((2^m+2:ℕ):ℂ) := by
    push_cast
    linear_combination 3*h
  exact_mod_cast hh

theorem oddLogicalChargeDegree_three_mul_nontrivial {m : ℕ} (hn : Odd (m+1))
    {ζ : ℂ} (hζ : ζ^3=1) (hne : ζ≠1) :
    3 * oddLogicalChargeDegree hn ζ + 1 = 2^m := by
  have hz : (ζ-1)*(ζ^2+ζ+1)=0 := by linear_combination hζ
  have hz' := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  have h := oddLogicalChargeSpace_degree_complex hn hζ
  simp only [Nat.add_sub_cancel] at h
  have hh : ((3*oddLogicalChargeDegree hn ζ+1:ℕ):ℂ)=((2^m:ℕ):ℂ) := by
    push_cast
    linear_combination 3*h+hz'
  exact_mod_cast hh

/-- Every cubic charge at these odd widths is larger than the fixed
space of the literal alternating permutations on the original wires. -/
theorem oddLogicalChargeDegree_gt_wire_count {m : ℕ} (hm : 6 ≤ m) (hn : Odd (m+1))
    {ζ : ℂ} (hζ : ζ^3=1) : (m+1)+1 < oddLogicalChargeDegree hn ζ := by
  have bound : ∀ j : ℕ, 6≤j → 3*(j+2)+1<2^j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj h => rw [pow_succ]; omega
  have hGrow := bound m hm
  by_cases hOne : ζ=1
  · subst ζ
    have he := oddLogicalChargeDegree_three_mul_one hn
    omega
  · have he := oddLogicalChargeDegree_three_mul_nontrivial hn hζ hOne
    omega

theorem oddLogicalChargeDegree_eq_cyclicDegree {m : ℕ} (hn : Odd (m+1))
    {ζ : ℂ} (hζ : ζ^3=1) :
    (oddLogicalChargeDegree hn ζ : ℝ) = cyclicDegree (decide (ζ = 1)) m := by
  by_cases he : ζ=1
  · subst ζ
    have h : 3 * (oddLogicalChargeDegree hn 1 : ℝ) = (2:ℝ)^m + 2 := by
      exact_mod_cast oddLogicalChargeDegree_three_mul_one hn
    simp only [cyclicDegree,decide_true,if_true]
    linarith
  · have h : 3 * (oddLogicalChargeDegree hn ζ : ℝ) + 1 = (2:ℝ)^m := by
      exact_mod_cast oddLogicalChargeDegree_three_mul_nontrivial hn hζ he
    simp [cyclicDegree,he]
    linarith

theorem oddCharge_type_of_local_degree {m : ℕ} (hn : Odd (m+1)) (hm : 6 ≤ m)
    (he : Even m) {ζ : ℂ} (hζ : ζ^3=1)
    (hGood : m ∉ cyclicDegreeExceptions ∅)
    (hLarge : (1333:ℝ) < cyclicDegree (decide (ζ=1)) m)
    (hNoTwo : ¬ ∃ a : ℕ, cyclicDegree (decide (ζ=1)) m=(2:ℝ)^a)
    {Γ : Type} [Group Γ] (A : Γ →* Matrix.unitaryGroup (Fin (oddLogicalChargeDegree hn ζ)) ℂ)
    {kind : NumericalRepresentationType} (h : LocalDegreeWithPairing kind A) :
    (kind = if ζ=1 then .orthogonal else .unitary) ∧
      ∃ s : ℤ, WeilTypeRestriction kind m s ∧
        3 * (oddLogicalChargeDegree hn ζ : ℤ) = 2^m+s := by
  have hr := cyclic_type_of_local_degree hm he (decide (ζ=1))
    (oddLogicalChargeDegree_eq_cyclicDegree hn hζ) hGood hLarge hNoTwo A h
  by_cases h1 : ζ=1 <;> simpa [h1] using hr

/-- One common density-zero exceptional set for the actual odd-width
sectors, with the fourth moment and binary numerical type forced by
the charge of each sector. -/
theorem eventually_oddCharge_binary_moments (G : GateLibrary) {cutoff : ℕ}
    (hLocal : LocalFourthMomentClassificationAbove cutoff)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅) (hG : ∀ g, Fixed (G.matrix g))
    (hA : H G ≤ binaryTetrahedralGroup.map projectivize) :
    HasNaturalDensityZero (cyclicDegreeExceptions ∅) ∧
      ∀ᶠ m in atTop, Even m → m ∉ cyclicDegreeExceptions ∅ →
        ∀ (hn : Odd (m+1)) [Fintype (widthGroup G (m+1))] (ζ : ℂ), ζ^3=1 →
          let σ := oddLogicalActualChargeUnitary G hn hG ζ
          let kind : NumericalRepresentationType := if ζ=1 then .orthogonal else .unitary
          IsIrreducible (FiniteMomentCommutant.matrixRepresentation (matrixUnits σ)) ∧
          BigWireAlternating (sectorImage (matrixUnitHom σ)) ∧
          FiniteMoment.fourthMoment (fun g => (σ g).val) = (if ζ=1 then 3 else 2) ∧
          (ζ=1 → NormalizedFiniteFormImage σ ∧ Nonempty (NativeBellForm G)) ∧
          ∃ s : ℤ, WeilTypeRestriction kind m s ∧
            3 * (oddLogicalChargeDegree hn ζ : ℤ) = 2^m+s := by
  obtain ⟨hz,hGood⟩ := eventually_cyclic_only_binary ∅ (by simp) (max 1333 (cutoff:ℝ))
  have hMoment := eventually_oddCharge_moment_alternatives G hf hp hm hexact hno hG hA
  obtain ⟨N,hN⟩ := eventually_atTop.mp hMoment
  have hShift : ∀ᶠ m : ℕ in atTop, N ≤ m ∧ 6 ≤ m :=
    eventually_atTop.mpr ⟨max N 6,fun _ h => ⟨le_trans (le_max_left _ _) h,le_trans (le_max_right _ _) h⟩⟩
  refine ⟨hz,?_⟩
  filter_upwards [hGood,hShift,eventually_ge_atTop wireAlternatingCutoff] with m hGood hm' hWire
  intro he hGood' hn _ ζ hζ
  let σ := oddLogicalActualChargeUnitary G hn hG ζ
  obtain ⟨hLarge,hNoTwo⟩ := hGood hGood' (decide (ζ=1))
  have hd := oddLogicalChargeDegree_eq_cyclicDegree hn hζ
  have hLarge' : (1333:ℝ) < cyclicDegree (decide (ζ=1)) m :=
    (le_max_left _ _).trans_lt hLarge
  have hd3 : 3 ≤ oddLogicalChargeDegree hn ζ := by
    have h : (3:ℝ) ≤ (oddLogicalChargeDegree hn ζ : ℝ) := by linarith
    exact_mod_cast h
  have hdCutoff : cutoff ≤ oddLogicalChargeDegree hn ζ := by
    have h : (cutoff:ℝ) ≤ (oddLogicalChargeDegree hn ζ : ℝ) := by
      rw [hd]
      exact (le_max_right _ _).trans hLarge.le
    exact_mod_cast h
  have hAlt : BigWireAlternating (sectorImage (matrixUnitHom σ)) :=
    bigWireAlternating_oddLogicalCharge G hn (by omega) (by omega) hG ζ
      (oddLogicalChargeDegree_gt_wire_count hm'.2 hn hζ)
  obtain ⟨hI,hM | ⟨hM,hForm,hBell⟩⟩ := hN (m+1) (by omega) hn ζ hd3
  · obtain ⟨hKind,hRank⟩ := oddCharge_type_of_local_degree hn hm'.2 he hζ hGood' hLarge'
      hNoTwo σ (hLocal.unitary σ hdCutoff hAlt hM)
    have hne : ζ≠1 := by intro h; simp [h] at hKind
    exact ⟨hI,hAlt,by simpa [hne] using hM,fun h => (hne h).elim,by simpa [hne] using hRank⟩
  · rcases hLocal.form σ hdCutoff hAlt hM hForm with ho | hs
    · obtain ⟨hKind,hRank⟩ := oddCharge_type_of_local_degree hn hm'.2 he hζ hGood' hLarge'
        hNoTwo σ ho
      have h1 : ζ=1 := by by_contra he'; simp [he'] at hKind
      exact ⟨hI,hAlt,by simpa [h1] using hM,fun _ => ⟨hForm,hBell⟩,by simpa [h1] using hRank⟩
    · have hKind := (oddCharge_type_of_local_degree hn hm'.2 he hζ hGood' hLarge'
        hNoTwo σ hs).1
      by_cases h1 : ζ=1 <;> simp [h1] at hKind

end
end AdditiveDichotomyRebuild.NativeTetrahedral
