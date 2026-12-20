import AdditiveDichotomyRebuild.CompactBellRayGeometry
import AdditiveDichotomyRebuild.SingularTensorCover
import AdditiveDichotomyRebuild.BellResidualProjectiveJacobian

/-!
# Regular rays and singular solutions of the two-replica equations

Assume projective finiteness at every width and failure of both the
product and common monomial frame conditions. The regular rays are
precisely the invertible and Bell-to-Bell solution rays. Compactness
of the space of pairs of unitary Bell forms satisfying the native
equations, together with projective isolation, gives finiteness of
the Bell-to-Bell rays.

The full set of regular rays is finite. Each nonzero representative has
four 2 × 8 flattenings of rank two and an injective Jacobian in every
chart where it is defined. Every other nonzero solution has at least
one flattening of rank one.
-/

namespace AdditiveDichotomyRebuild.FiniteSingularTensorCover

open GateSemantics TensorMonomialReflection TensorFrameReflection
open ReplicaTensorEquations SingularUnarySolutions InvertibleUnarySolutions
open TwoReplicaUnitaryRigidity TwoReplicaUniversalUnitary TwoReplicaProjectiveJacobian
open SingularTensorCover ProjectiveIsolationFromJacobian FiniteUnarySymmetry
open BellResidualProjectiveJacobian TensorSolutionFlows
open QubitLegFlattenings (Leg flatten RankOneLegLocus bellCross)
open scoped Topology Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-! ## A genuinely compact parameter space for native Bell representatives -/

theorem continuous_encodePairMatrix : Continuous encodePairMatrix := by
  apply continuous_pi
  intro y
  apply continuous_pi
  intro x
  change Continuous (fun A : PairMatrix => A (bitsTwoEquiv y) (bitsTwoEquiv x))
  fun_prop

/-- The original native equations, expressed in the literal pair indices. -/
def nativePairSet (G : GateLibrary) : Set PairMatrix :=
  {A | NativeTensorEquations G 2 (encodePairMatrix A)}

theorem isClosed_nativePairSet (G : GateLibrary) : IsClosed (nativePairSet G) :=
  (isClosed_nativeTensorEquations G 2).preimage continuous_encodePairMatrix

/-- Two actual unary unitaries whose literal Bell crosspoint is native. -/
abbrev BellParameter (G : GateLibrary) :=
  CompactBellRayGeometry.bellParameters (nativePairSet G)

instance bellParameterCompact (G : GateLibrary) : CompactSpace (BellParameter G) :=
  isCompact_iff_compactSpace.mp
    (CompactBellRayGeometry.isCompact_bellParameters (isClosed_nativePairSet G))

def bellRepresentative (G : GateLibrary) (p : BellParameter G) : LocalMatrix 2 :=
  encodePairMatrix (bellCross p.val.1 p.val.2)

theorem bellRepresentative_native (G : GateLibrary) (p : BellParameter G) :
    NativeTensorEquations G 2 (bellRepresentative G p) := p.property.2.2

theorem continuous_bellRepresentative (G : GateLibrary) : Continuous (bellRepresentative G) :=
  continuous_encodePairMatrix.comp
    (CompactBellRayGeometry.continuous_bellCross.comp continuous_subtype_val)

def bellParameterRay (G : GateLibrary) (p : BellParameter G) : Submodule ℂ (LocalMatrix 2) :=
  matrixRay (bellRepresentative G p)

/-- The set contains exactly the rays of actual native Bell-to-Bell
matrices, including every nonzero scalar representative. -/
def bellNativeRays (G : GateLibrary) : Set (Submodule ℂ (LocalMatrix 2)) :=
  {L | ∃ A : PairMatrix, BellToBell A ∧ NativeTensorEquations G 2 (encodePairMatrix A) ∧
    L = matrixRay (encodePairMatrix A)}

theorem range_bellParameterRay (G : GateLibrary) :
    Set.range (bellParameterRay G) = bellNativeRays G := by
  ext L
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨bellCross p.val.1 p.val.2, ?_, p.property.2.2, rfl⟩
    exact ⟨1, one_ne_zero, p.val.1, p.val.2, p.property.1, p.property.2.1,
      (one_smul ℂ _).symm⟩
  · rintro ⟨A, ⟨c, hc, B, C, hB, hC, he⟩, hN, rfl⟩
    have hbase : NativeTensorEquations G 2 (encodePairMatrix (bellCross B C)) := by
      rw [he, encodePairMatrix_smul] at hN
      have hn := nativeTensorEquations_smul hN c⁻¹
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hn
    let p : BellParameter G := ⟨(B, C), hB, hC, hbase⟩
    refine ⟨p, ?_⟩
    change matrixRay (encodePairMatrix (bellCross B C)) = matrixRay (encodePairMatrix A)
    rw [he, encodePairMatrix_smul, matrixRay_smul hc]

/-- This is the actual scalar-neighborhood statement from the now-derived
Bell projective Jacobian theorem, pulled back by a continuous explicit
matrix parametrization. No extra condition on equal characters is needed. -/
theorem bellRepresentative_eventually_scalar {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (p : BellParameter G) :
    ∀ᶠ q in 𝓝 p, ∃ c : ℂ, c ≠ 0 ∧ bellRepresentative G q = c • bellRepresentative G p := by
  have hiso := residual_bellCross_projectivelyIsolated hf hm hp p.val.1 p.val.2
    p.property.1 p.property.2.1 p.property.2.2
  have he := eventually_scalar_of_projectivelyIsolated hiso
  have ht : Filter.Tendsto (bellRepresentative G) (𝓝 p) (𝓝 (bellRepresentative G p)) :=
    (continuous_bellRepresentative G).continuousAt
  filter_upwards [ht.eventually he] with q hq
  exact hq (bellRepresentative_native G q)

/-- Finiteness follows from actual compact unitary-form parameters and
actual derived local projective isolation. Neither is an input oracle. -/
theorem residual_bellNativeRays_finite {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G) :
    (bellNativeRays G).Finite := by
  rw [← range_bellParameterRay G]
  exact CompactBellRayGeometry.finite_span_range_of_eventually_scalar
    (bellRepresentative G) (bellRepresentative_eventually_scalar hf hp hm)

/-! ## The finite set is exactly the two native regular strata -/

def regularNativeRays (G : GateLibrary) : Set (Submodule ℂ (LocalMatrix 2)) :=
  invertibleNativeRays G ∪ bellNativeRays G

theorem residual_regularNativeRays_finite {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G) :
    (regularNativeRays G).Finite :=
  (residual_invertibleNativeRays_finite hf hp hm).union
    (residual_bellNativeRays_finite hf hp hm)

@[simp] theorem decodePairMatrix_smul (c : ℂ) (A : LocalMatrix 2) :
    decodePairMatrix (c • A) = c • decodePairMatrix A := rfl

theorem decodePairMatrix_ne_zero {A : LocalMatrix 2} (hA : A ≠ 0) :
    decodePairMatrix A ≠ 0 := by
  intro hz
  have he := congrArg encodePairMatrix hz
  exact hA (by simpa only [encode_decodePairMatrix, encodePairMatrix_zero] using he)

theorem bellToBell_smul {c : ℂ} (hc : c ≠ 0) {A : PairMatrix} (hA : BellToBell A) :
    BellToBell (c • A) := by
  obtain ⟨d, hd, B, C, hB, hC, he⟩ := hA
  refine ⟨c * d, mul_ne_zero hc hd, B, C, hB, hC, ?_⟩
  rw [he, smul_smul]

/-- Membership is independent of representative, with the native equations
retained. Equality of spans supplies the actual nonzero scalar. -/
theorem mem_regularNativeRays_iff {G : GateLibrary} {A : LocalMatrix 2} (hA : A ≠ 0) :
    matrixRay A ∈ regularNativeRays G ↔
      NativeTensorEquations G 2 A ∧ (IsUnit A ∨ BellToBell (decodePairMatrix A)) := by
  constructor
  · rintro (⟨U, hU, hN, he⟩ | ⟨P, hP, hN, he⟩)
    · obtain ⟨c, hc, hAU⟩ := CompactBellRayGeometry.eq_nonzero_smul_of_span_eq hA he
      rw [hAU]
      exact ⟨nativeTensorEquations_smul hN c, Or.inl (isUnit_smul hU hc)⟩
    · obtain ⟨c, hc, hAP⟩ := CompactBellRayGeometry.eq_nonzero_smul_of_span_eq hA he
      rw [hAP]
      refine ⟨nativeTensorEquations_smul hN c, Or.inr ?_⟩
      rw [decodePairMatrix_smul, decode_encodePairMatrix]
      exact bellToBell_smul hc hP
  · rintro ⟨hN, hunit | hbell⟩
    · exact Or.inl ⟨A, hunit, hN, rfl⟩
    · exact Or.inr ⟨decodePairMatrix A, hbell,
        by simpa only [encode_decodePairMatrix] using hN,
        by rw [encode_decodePairMatrix]⟩

/-- Every point in the finite set is a genuine one-dimensional matrix
ray, represented by a nonzero native matrix in one of the listed strata. -/
theorem regularNativeRays_representative {G : GateLibrary} {L : Submodule ℂ (LocalMatrix 2)}
    (hL : L ∈ regularNativeRays G) :
    ∃ A : LocalMatrix 2, A ≠ 0 ∧ NativeTensorEquations G 2 A ∧
      (IsUnit A ∨ BellToBell (decodePairMatrix A)) ∧ L = matrixRay A := by
  rcases hL with ⟨A, hA, hN, he⟩ | ⟨P, hP, hN, he⟩
  · exact ⟨A, hA.ne_zero, hN, Or.inl hA, he⟩
  · have hp0 : P ≠ 0 := by
      intro hz
      have hr := bellToBell_rank_one hP
      rw [hz, Matrix.rank_zero] at hr
      omega
    have he0 : encodePairMatrix P ≠ 0 := by
      intro hz
      exact hp0 (encodePairMatrix_injective (hz.trans encodePairMatrix_zero.symm))
    exact ⟨encodePairMatrix P, he0, hN, Or.inr (by simpa only [decode_encodePairMatrix] using hP), he⟩


theorem regularNativeRays_finrank_one {G : GateLibrary} {L : Submodule ℂ (LocalMatrix 2)}
    (hL : L ∈ regularNativeRays G) : Module.finrank ℂ L = 1 := by
  obtain ⟨A, hA, hN, hkind, rfl⟩ := regularNativeRays_representative hL
  exact finrank_span_singleton hA

/-! ## Every other nonzero native solution has an actual rank-one qubit leg -/

theorem residual_native_finite_or_rank_one_leg {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : A ≠ 0) (hN : NativeTensorEquations G 2 A) :
    matrixRay A ∈ regularNativeRays G ∨
      ∃ leg : Leg, Matrix.rank (flatten (decodePairMatrix A) leg) = 1 := by
  rcases residual_native_cover hf hp hm hA hN with hprod | hbell | hflat
  · apply Or.inl
    apply (mem_regularNativeRays_iff hA).mpr
    refine ⟨hN, Or.inl ?_⟩
    have hu := isUnit_of_pair_rank_four (scalarProductSwap_rank_four hprod)
    have he := (reindex_isUnit_iff bitsTwoEquiv (decodePairMatrix A)).mpr hu
    change IsUnit (encodePairMatrix (decodePairMatrix A)) at he
    simpa only [encode_decodePairMatrix] using he
  · exact Or.inl ((mem_regularNativeRays_iff hA).mpr ⟨hN, Or.inr hbell⟩)
  · exact Or.inr ((QubitLegFlattenings.rankOneLegLocus_iff (decodePairMatrix_ne_zero hA)).mp hflat)

/-! ## All four flattenings have rank two on every regular representative -/

theorem scalarProductSwap_all_leg_rank_two {A : PairMatrix} (hA : ScalarProductSwap A) (leg : Leg) :
    Matrix.rank (flatten A leg) = 2 := by
  obtain ⟨c, hc, U, V, hU, hV, he⟩ := hA
  have ht := SingularTensorCover.pairTensor_unitary hU hV
  rcases he with rfl | rfl
  · rw [QubitLegFlattenings.rank_flatten_smul hc]
    exact QubitLegFlattenings.unitary_all_leg_rank_two ht.1 ht.2 leg
  · rw [QubitLegFlattenings.rank_flatten_smul hc]
    have hs := ht.mul localSwap_unitary
    exact QubitLegFlattenings.unitary_all_leg_rank_two hs.1 hs.2 leg

theorem bellToBell_all_leg_rank_two {A : PairMatrix} (hA : BellToBell A) (leg : Leg) :
    Matrix.rank (flatten A leg) = 2 := by
  obtain ⟨c, hc, B, C, hB, hC, rfl⟩ := hA
  rw [QubitLegFlattenings.rank_flatten_smul hc]
  exact QubitLegFlattenings.bellCross_all_leg_rank_two hB.1 hB.2 hC.1 hC.2 leg

theorem residual_regular_all_leg_rank_two {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : A ≠ 0) (hR : matrixRay A ∈ regularNativeRays G) (leg : Leg) :
    Matrix.rank (flatten (decodePairMatrix A) leg) = 2 := by
  obtain ⟨hN, hu | hb⟩ := (mem_regularNativeRays_iff hA).mp hR
  · have hud : IsUnit (decodePairMatrix A) := (reindex_isUnit_iff bitsTwoEquiv.symm A).mpr hu
    apply scalarProductSwap_all_leg_rank_two
    exact invertible_native_scalarProductSwap hf hp hm hud
      (by simpa only [encode_decodePairMatrix] using hN)
  · exact bellToBell_all_leg_rank_two hb leg

/-! ## Actual chart Jacobians and projective neighborhoods on the finite set -/

theorem bellToBell_encoded_form {A : LocalMatrix 2} (hA : BellToBell (decodePairMatrix A)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ B C : UnaryMatrix,
      IsUnitary B ∧ IsUnitary C ∧ A = c • encodePairMatrix (bellCross B C) := by
  obtain ⟨c, hc, B, C, hB, hC, he⟩ := hA
  refine ⟨c, hc, B, C, hB, hC, ?_⟩
  have he' := congrArg encodePairMatrix he
  simpa only [encode_decodePairMatrix, encodePairMatrix_smul] using he'

theorem residual_regular_chartJacobian_injective {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : A ≠ 0) (hR : matrixRay A ∈ regularNativeRays G)
    {y x : Bits 2} (ha : A y x ≠ 0) : Function.Injective (chartJacobian G 2 A y x) := by
  obtain ⟨hN, hu | hb⟩ := (mem_regularNativeRays_iff hA).mp hR
  · exact residual_two_replica_chartJacobian_injective hf hp hm hu hN ha
  · obtain ⟨c, hc, B, C, hB, hC, he⟩ := bellToBell_encoded_form hb
    rw [he] at hN ha ⊢
    exact residual_bellCross_ray_chartJacobian_injective hf hm hp B C hB hC c hc hN ha

theorem residual_regular_projectivelyIsolated {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : A ≠ 0) (hR : matrixRay A ∈ regularNativeRays G) :
    ProjectivelyIsolated G 2 A := by
  obtain ⟨hN, hu | hb⟩ := (mem_regularNativeRays_iff hA).mp hR
  · exact residual_two_replica_invertible_projectivelyIsolated hf hp hm hu hN
  · obtain ⟨c, hc, B, C, hB, hC, he⟩ := bellToBell_encoded_form hb
    rw [he] at hN ⊢
    exact residual_bellCross_ray_projectivelyIsolated hf hm hp B C hB hC c hc hN

theorem residual_regular_disjoint_rank_one_locus {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 2} (hA : A ≠ 0) (hR : matrixRay A ∈ regularNativeRays G) :
    ¬ RankOneLegLocus (decodePairMatrix A) := by
  rintro ⟨leg, hleg⟩
  rw [residual_regular_all_leg_rank_two hf hp hm hA hR leg] at hleg
  omega

/-- The finite set of complex matrix spans in `tensor:singular-cover`
consists of the native invertible and Bell-to-Bell strata. Each member
has rank two across all four legs and an injective chart Jacobian.
Every other zero has a rank-one qubit leg. The hypotheses are the
residual conditions on the original library. -/
theorem residual_finite_regular_singular_cover {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G) :
    ∃ F : Set (Submodule ℂ (LocalMatrix 2)), F.Finite ∧
      (∀ L ∈ F, Module.finrank ℂ L = 1) ∧
      (∀ L ∈ F, ∃ A : LocalMatrix 2, A ≠ 0 ∧ NativeTensorEquations G 2 A ∧
        (IsUnit A ∨ BellToBell (decodePairMatrix A)) ∧ L = matrixRay A) ∧
      (∀ A : LocalMatrix 2, A ≠ 0 →
        (matrixRay A ∈ F ↔ NativeTensorEquations G 2 A ∧
          (IsUnit A ∨ BellToBell (decodePairMatrix A)))) ∧
      (∀ A : LocalMatrix 2, A ≠ 0 → NativeTensorEquations G 2 A →
        matrixRay A ∈ F ∨ ∃ leg : Leg, Matrix.rank (flatten (decodePairMatrix A) leg) = 1) ∧
      (∀ A : LocalMatrix 2, A ≠ 0 → matrixRay A ∈ F →
        (∀ leg : Leg, Matrix.rank (flatten (decodePairMatrix A) leg) = 2) ∧
        (∀ y x : Bits 2, A y x ≠ 0 → Function.Injective (chartJacobian G 2 A y x)) ∧
        ProjectivelyIsolated G 2 A) := by
  refine ⟨regularNativeRays G, residual_regularNativeRays_finite hf hp hm, ?_, ?_, ?_, ?_, ?_⟩
  · intro L hL
    exact regularNativeRays_finrank_one hL
  · intro L hL
    exact regularNativeRays_representative hL
  · intro A hA
    exact mem_regularNativeRays_iff hA
  · intro A hA hN
    exact residual_native_finite_or_rank_one_leg hf hp hm hA hN
  · intro A hA hR
    exact ⟨residual_regular_all_leg_rank_two hf hp hm hA hR,
      fun y x ha => residual_regular_chartJacobian_injective hf hp hm hA hR ha,
      residual_regular_projectivelyIsolated hf hp hm hA hR⟩

end
end AdditiveDichotomyRebuild.FiniteSingularTensorCover
