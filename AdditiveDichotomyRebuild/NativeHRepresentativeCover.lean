import AdditiveDichotomyRebuild.NativeTwoReplicaHFactors
import AdditiveDichotomyRebuild.FiniteUnarySymmetry

/-!
# A finite cover of invertible two-replica solution rays

Pairs of representatives of the projective unary symmetry group `H G`,
with or without a swap, give the candidate rays. For a projectively
finite tower outside the monomial class there are at most
`2 * Nat.card (H G) ^ 2` candidates. If the library also fails the
product condition, the pairs with compatible native characters give
exactly the invertible solution rays. The bound counts rays without
requiring an enumeration of the symmetry group.
-/
namespace AdditiveDichotomyRebuild.NativeHRepresentativeCover

open GateSemantics ReplicaTensorEquations UnarySymmetryGroups
open TwoReplicaUnitaryRigidity TwoReplicaUniversalUnitary
open NativeTwoReplicaHFactors FiniteUnarySymmetry UnaryCharacterExactification
open TensorSolutionFlows InvertibleUnarySolutions

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A literal unary frame equals a nonzero scalar times the selected
representative of its actual projective class. -/
theorem frame_eq_smul_H_representative {G : GateLibrary} (A : UnaryFrame)
    (q : H G) (hq : projectivize (ofFrame A) = (q : PU2)) :
    ∃ c : ℂ, c ≠ 0 ∧ A.matrix = c • matrix (representative G q) := by
  exact (projectivize_eq_iff (representative G q) (ofFrame A)).mp
    ((projectivize_representative G q).trans hq.symm)

theorem pairTensor_smul_factors (a b : ℂ) (A B : GateSemantics.UnaryMatrix) :
    TwoReplicaUnitaryRigidity.pairTensor (a • A) (b • B) =
      (a * b) • TwoReplicaUnitaryRigidity.pairTensor A B := by
  ext i j
  change (a * A i.1 j.1) * (b * B i.2 j.2) = (a * b) * (A i.1 j.1 * B i.2 j.2)
  ring

private theorem encodePairMatrix_smul_coeff (c : ℂ) (A : PairMatrix) :
    encodePairMatrix (c • A) = c • encodePairMatrix A := rfl

/-- The third index selects identity or the literal replica SWAP. -/
abbrev HPairIndex (G : GateLibrary) := H G × H G × Bool

def hPairMatrix (G : GateLibrary) (i : HPairIndex G) : LocalMatrix 2 :=
  encodePairMatrix (if i.2.2 then
    TwoReplicaUnitaryRigidity.pairTensor (matrix (representative G i.1))
      (matrix (representative G i.2.1)) * localSwap
    else TwoReplicaUnitaryRigidity.pairTensor (matrix (representative G i.1))
      (matrix (representative G i.2.1)))

/-- Compatibility is the exact equality of the actual per-gate character
product to one. The SWAP choice has no effect on this condition. -/
def CompatibleHPair (G : GateLibrary) (i : HPairIndex G) : Prop :=
  ∀ g : Fin G.size, characterValue G g i.1 * characterValue G g i.2.1 = 1

/-- Actual unary characters are signs, so reciprocal compatibility is
exactly equality of the two character profiles over the original library. -/
theorem compatibleHPair_iff_equal_characters (G : GateLibrary) (i : HPairIndex G) :
    CompatibleHPair G i ↔
      ∀ g : Fin G.size, characterValue G g i.1 = characterValue G g i.2.1 := by
  constructor
  · intro h g
    have hg := h g
    rcases characterValue_sign G g i.1 with ha | ha <;>
      rcases characterValue_sign G g i.2.1 with hb | hb <;> simp_all
  · intro h g
    rw [h g]
    rcases characterValue_sign G g i.2.1 with hb | hb <;> simp [hb]

/-- A candidate H-pair matrix is native exactly when its actual characters
are compatible. In particular the finite candidate superset can be filtered
without introducing a native-equation or character oracle as a hypothesis. -/
theorem hPairMatrix_native_iff (G : GateLibrary) (i : HPairIndex G) :
    NativeTensorEquations G 2 (hPairMatrix G i) ↔ CompatibleHPair G i := by
  let A := toFrame (representative G i.1)
  let B := toFrame (representative G i.2.1)
  have hp : NativeTensorEquations G 2 (encodePairMatrix
      (TwoReplicaUnitaryRigidity.pairTensor A.matrix B.matrix)) ↔ CompatibleHPair G i := by
    rw [native_product_iff_reciprocal_characters A B]
    constructor
    · intro h g
      obtain ⟨z, hz, ha, hb⟩ := h g
      have hza : characterValue G g i.1 = z :=
        nativeCharacter_unique A (G.matrix g) (characterValue_spec G g i.1) ha
      have hzb : characterValue G g i.2.1 = z⁻¹ :=
        nativeCharacter_unique B (G.matrix g) (characterValue_spec G g i.2.1) hb
      rw [hza, hzb, mul_inv_cancel₀ hz]
    · intro h g
      refine ⟨characterValue G g i.1, characterValue_ne_zero G g i.1,
        characterValue_spec G g i.1, ?_⟩
      have he : characterValue G g i.2.1 = (characterValue G g i.1)⁻¹ := by
        apply mul_left_cancel₀ (characterValue_ne_zero G g i.1)
        rw [mul_inv_cancel₀ (characterValue_ne_zero G g i.1)]
        exact h g
      simpa only [he] using characterValue_spec G g i.2.1
  cases hswap : i.2.2
  · simpa [hPairMatrix, hswap, A, B, toFrame] using hp
  · simpa [hPairMatrix, hswap, A, B, toFrame] using (native_swapped_product_iff A B).trans hp

/-- Every H-pair representative is an actual unitary matrix, independently
of whether its two native characters are compatible. -/
theorem hPairMatrix_unitary (G : GateLibrary) (i : HPairIndex G) :
    IsUnitary (hPairMatrix G i) := by
  let A := matrix (representative G i.1)
  let B := matrix (representative G i.2.1)
  have ha : IsUnitary A := matrix_unitary _
  have hb : IsUnitary B := matrix_unitary _
  have hp : IsUnitary (TwoReplicaUnitaryRigidity.pairTensor A B) := by
    constructor <;> rw [TwoReplicaUnitaryRigidity.pairTensor_adjoint,
      TwoReplicaUnitaryRigidity.pairTensor_mul]
    · rw [ha.1, hb.1, TwoReplicaUnitaryRigidity.pairTensor_one]
    · rw [ha.2, hb.2, TwoReplicaUnitaryRigidity.pairTensor_one]
  unfold hPairMatrix
  apply (encodePairMatrix_unitary _).mpr
  split_ifs
  · exact hp.mul localSwap_unitary
  · exact hp

/-- Every actual invertible native solution is a nonzero scalar multiple
of one of the genuine H-pair representatives. No factor-membership or
character-oracle premise remains. -/
theorem residual_invertible_H_representative {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {T : LocalMatrix 2} (hT : IsUnit T) (hN : NativeTensorEquations G 2 T) :
    ∃ i : HPairIndex G, ∃ c : ℂ, c ≠ 0 ∧ T = c • hPairMatrix G i := by
  obtain ⟨c, hc, A, B, ha, hb, _, hform⟩ :=
    residual_invertible_native_H_factors hf hp hm hT hN
  let q : H G := ⟨projectivize (ofFrame A), ha⟩
  let r : H G := ⟨projectivize (ofFrame B), hb⟩
  obtain ⟨a, ha0, hae⟩ := frame_eq_smul_H_representative A q rfl
  obtain ⟨b, hb0, hbe⟩ := frame_eq_smul_H_representative B r rfl
  rcases hform with he | he
  · refine ⟨(q, r, false), c * (a * b), mul_ne_zero hc (mul_ne_zero ha0 hb0), ?_⟩
    rw [hae, hbe, pairTensor_smul_factors, encodePairMatrix_smul_coeff, smul_smul] at he
    exact he
  · refine ⟨(q, r, true), c * (a * b), mul_ne_zero hc (mul_ne_zero ha0 hb0), ?_⟩
    rw [hae, hbe, pairTensor_smul_factors, smul_mul_assoc,
      encodePairMatrix_smul_coeff, smul_smul] at he
    exact he

/-- Exact normal form with the compatibility condition derived from the
native equations. The reverse implication holds because compatibility is
sufficient, so this describes precisely the invertible native solutions. -/
theorem residual_invertible_native_iff_compatible_H_representative {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (T : LocalMatrix 2) :
    (IsUnit T ∧ NativeTensorEquations G 2 T) ↔
      ∃ i : HPairIndex G, CompatibleHPair G i ∧
        ∃ c : ℂ, c ≠ 0 ∧ T = c • hPairMatrix G i := by
  constructor
  · rintro ⟨hT, hN⟩
    obtain ⟨i, c, hc, he⟩ := residual_invertible_H_representative hf hp hm hT hN
    refine ⟨i, (hPairMatrix_native_iff G i).mp ?_, c, hc, he⟩
    have hbase := nativeTensorEquations_smul hN c⁻¹
    rw [he, smul_smul, inv_mul_cancel₀ hc, one_smul] at hbase
    exact hbase
  · rintro ⟨i, hi, c, hc, rfl⟩
    have hu := hPairMatrix_unitary G i
    exact ⟨isUnit_smul ⟨⟨_, _, hu.2, hu.1⟩, rfl⟩ hc,
      nativeTensorEquations_smul ((hPairMatrix_native_iff G i).mpr hi) c⟩

/-- A candidate ray family in the literal local matrix space. It may
contain non-native rays; the next theorem only asserts the required cover. -/
def hPairRay (G : GateLibrary) (i : HPairIndex G) : Submodule ℂ (LocalMatrix 2) :=
  Submodule.span ℂ {hPairMatrix G i}

def hCandidateRays (G : GateLibrary) : Set (Submodule ℂ (LocalMatrix 2)) :=
  Set.range (hPairRay G)

theorem residual_invertible_ray_mem_candidates {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {T : LocalMatrix 2} (hT : IsUnit T) (hN : NativeTensorEquations G 2 T) :
    Submodule.span ℂ {T} ∈ hCandidateRays G := by
  obtain ⟨i, c, hc, he⟩ := residual_invertible_H_representative hf hp hm hT hN
  refine ⟨i, ?_⟩
  rw [he, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]
  rfl

theorem residual_H_candidates_finite {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) : (hCandidateRays G).Finite := by
  letI : Finite (H G) := residual_H_finite hf hm
  exact Set.finite_range (hPairRay G)

/-- There are at most two times the square of the actual projective unary
symmetry-group order. This counts rays, not distinct compatible native forms. -/
theorem residual_H_candidates_card_le {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) :
    Nat.card (hCandidateRays G) ≤ 2 * Nat.card (H G) ^ 2 := by
  classical
  letI : Finite (H G) := residual_H_finite hf hm
  letI : Fintype (H G) := Fintype.ofFinite (H G)
  letI : Fintype (hCandidateRays G) := (residual_H_candidates_finite hf hm).fintype
  have hh : Nat.card (hCandidateRays G) ≤ Nat.card (HPairIndex G) :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization (hPairRay G))
      Set.rangeFactorization_surjective
  simpa only [Nat.card_eq_fintype_card, HPairIndex, Fintype.card_prod,
    Fintype.card_bool, pow_two, mul_comm, mul_left_comm, mul_assoc] using hh

/-- The exact compatible subfamily; every indexed matrix is a genuine
native invertible representative. This remains a mathematical finite set,
not a certified effective enumeration algorithm. -/
def compatibleHRays (G : GateLibrary) : Set (Submodule ℂ (LocalMatrix 2)) :=
  {L | ∃ i : HPairIndex G, CompatibleHPair G i ∧ L = hPairRay G i}

theorem compatibleHRays_subset_candidates (G : GateLibrary) :
    compatibleHRays G ⊆ hCandidateRays G := by
  rintro L ⟨i, _, rfl⟩
  exact ⟨i, rfl⟩

theorem residual_invertible_ray_mem_compatible {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {T : LocalMatrix 2} (hT : IsUnit T) (hN : NativeTensorEquations G 2 T) :
    Submodule.span ℂ {T} ∈ compatibleHRays G := by
  obtain ⟨i, hi, c, hc, he⟩ :=
    (residual_invertible_native_iff_compatible_H_representative hf hp hm T).mp ⟨hT, hN⟩
  refine ⟨i, hi, ?_⟩
  rw [he, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]
  rfl

theorem compatibleHRays_representative {G : GateLibrary}
    {L : Submodule ℂ (LocalMatrix 2)} (hL : L ∈ compatibleHRays G) :
    ∃ T : LocalMatrix 2, IsUnitary T ∧ NativeTensorEquations G 2 T ∧
      L = Submodule.span ℂ {T} := by
  obtain ⟨i, hi, rfl⟩ := hL
  exact ⟨hPairMatrix G i, hPairMatrix_unitary G i,
    (hPairMatrix_native_iff G i).mpr hi, rfl⟩

theorem residual_compatibleHRays_finite {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) : (compatibleHRays G).Finite :=
  (residual_H_candidates_finite hf hm).subset (compatibleHRays_subset_candidates G)

theorem residual_compatibleHRays_card_le {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) :
    Nat.card (compatibleHRays G) ≤ 2 * Nat.card (H G) ^ 2 := by
  calc
    Nat.card (compatibleHRays G) ≤ Nat.card (hCandidateRays G) :=
      Set.ncard_le_ncard (compatibleHRays_subset_candidates G)
        (residual_H_candidates_finite hf hm)
    _ ≤ _ := residual_H_candidates_card_le hf hm

end
end AdditiveDichotomyRebuild.NativeHRepresentativeCover
