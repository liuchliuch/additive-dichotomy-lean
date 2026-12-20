import AdditiveDichotomyRebuild.ProjectiveIsolationFromJacobian
import AdditiveDichotomyRebuild.InvertibleUnarySolutions
import AdditiveDichotomyRebuild.UnaryFiniteCharacterQuotient
import AdditiveDichotomyRebuild.PlacementUnitary

/-!
# Finiteness of the projective unary symmetry groups

The unitary solutions of the native tensor equations form a closed
subset of a finite product of closed complex unit disks. Projective
isolation makes the map from this compact set to PU(2) locally constant.
Its image is the exact unary symmetry group K, so K is finite. The
argument uses the quotient of U(2) by all scalar unitaries and requires
no topology on that quotient.

Projective finiteness at every width and failure of the common
monomial frame condition give the required isolation. Finiteness
of the group H of symmetries up to phase follows from finiteness
of K and of the character quotient H/K.
-/

namespace AdditiveDichotomyRebuild.FiniteUnarySymmetry

open GateSemantics TensorFrameReflection ReplicaTensorEquations InvertibleTensorLinearization
open TensorSolutionFlows SingularUnarySolutions InvertibleUnarySolutions
open UnarySymmetryGroups ProjectiveIsolationFromJacobian
open scoped Topology BigOperators

open scoped Matrix.Norms.Elementwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ## Closed equations on the actual matrix space -/

/-- Both unitary identities are continuous polynomial identities in the
real and imaginary entries. This uses the ordinary product topology on
matrices and does not choose an operator norm. -/
theorem isClosed_isUnitary (t : ℕ) :
    IsClosed {A : LocalMatrix t | IsUnitary A} := by
  have hl : Continuous (fun A : LocalMatrix t => A.conjTranspose * A) := by
    apply continuous_pi
    intro y
    apply continuous_pi
    intro x
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  have hr : Continuous (fun A : LocalMatrix t => A * A.conjTranspose) := by
    apply continuous_pi
    intro y
    apply continuous_pi
    intro x
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  change IsClosed ({A : LocalMatrix t | A.conjTranspose * A = 1} ∩
    {A : LocalMatrix t | A * A.conjTranspose = 1})
  exact (isClosed_eq hl continuous_const).inter (isClosed_eq hr continuous_const)

/-- The Fréchet derivative of the native equation map gives continuity
at each matrix. -/
theorem continuous_nativeEquationMap (G : GateLibrary) (t : ℕ) :
    Continuous (nativeEquationMap G t) := by
  apply continuous_iff_continuousAt.mpr
  intro A
  exact (hasFDerivAt_nativeEquationMap G t A).continuousAt

/-- The zero set is the original family of literal tensor equations. -/
theorem isClosed_nativeTensorEquations (G : GateLibrary) (t : ℕ) :
    IsClosed {A : LocalMatrix t | NativeTensorEquations G t A} := by
  have hzero := isClosed_eq (continuous_nativeEquationMap G t)
    (continuous_const : Continuous (fun _ : LocalMatrix t =>
      (0 : EquationIndex G t → ℂ)))
  simpa only [nativeEquationMap_eq_zero_iff] using hzero

def unitaryNativeSet (G : GateLibrary) (t : ℕ) : Set (LocalMatrix t) :=
  {A | IsUnitary A ∧ NativeTensorEquations G t A}

theorem isClosed_unitaryNativeSet (G : GateLibrary) (t : ℕ) :
    IsClosed (unitaryNativeSet G t) :=
  (isClosed_isUnitary t).inter (isClosed_nativeTensorEquations G t)

/-! ## Actual compactness, using coordinate bounds from unitarity -/

/-- The enclosing compact box is the product of the literal complex
closed unit disks, one for each matrix entry. -/
theorem isCompact_entryUnitBox (t : ℕ) :
    IsCompact {A : LocalMatrix t | ∀ y x, A y x ∈ Metric.closedBall (0 : ℂ) 1} := by
  exact isCompact_pi_infinite (fun _ : Bits t =>
    isCompact_pi_infinite (fun _ : Bits t => isCompact_closedBall (0 : ℂ) 1))

theorem unitaryNativeSet_subset_entryUnitBox (G : GateLibrary) (t : ℕ) :
    unitaryNativeSet G t ⊆
      {A : LocalMatrix t | ∀ y x, A y x ∈ Metric.closedBall (0 : ℂ) 1} := by
  intro A hA y x
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    hA.1.entry_norm_le_one x y

/-- Compactness holds for every finite native library, independently of
the residual hypotheses and without requiring a nonempty library. -/
theorem isCompact_unitaryNativeSet (G : GateLibrary) (t : ℕ) :
    IsCompact (unitaryNativeSet G t) :=
  (isCompact_entryUnitBox t).of_isClosed_subset
    (isClosed_unitaryNativeSet G t) (unitaryNativeSet_subset_entryUnitBox G t)

abbrev UnitaryNativeSolution (G : GateLibrary) (t : ℕ) := unitaryNativeSet G t

instance unitaryNativeSolutionCompact (G : GateLibrary) (t : ℕ) :
    CompactSpace (UnitaryNativeSolution G t) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryNativeSet G t)

/-! ## The map lands in the existing scalar quotient and has range K -/

/-- Only the explicit Bits 1 / Bit coordinate bijection is applied. -/
def solutionFrame (G : GateLibrary) (A : UnitaryNativeSolution G 1) : UnaryFrame :=
  ⟨decodeUnaryMatrix A.val, reindex_isUnitary bitsOneEquiv.symm A.property.1⟩

def solutionProjectiveClass (G : GateLibrary) (A : UnitaryNativeSolution G 1) : PU2 :=
  projectivize (ofFrame (solutionFrame G A))

theorem solutionProjectiveClass_mem_K (G : GateLibrary)
    (A : UnitaryNativeSolution G 1) : solutionProjectiveClass G A ∈ K G := by
  apply (frame_mem_K_iff G (solutionFrame G A)).mpr
  apply (exactUnarySymmetry_iff_native G (solutionFrame G A)).mpr
  simpa only [solutionFrame, encode_decodeUnaryMatrix] using A.property.2

/-- Every element of the genuine K is represented in the compact set,
and conversely. There is no change in the projective equivalence relation. -/
theorem range_solutionProjectiveClass (G : GateLibrary) :
    Set.range (solutionProjectiveClass G) = (K G : Set PU2) := by
  ext q
  constructor
  · rintro ⟨A, rfl⟩
    exact solutionProjectiveClass_mem_K G A
  · intro hq
    obtain ⟨u, hu, hqu⟩ := Subgroup.mem_map.mp hq
    have hn : NativeTensorEquations G 1 (encodeUnaryMatrix (matrix u)) :=
      (exactUnarySymmetry_iff_native G (toFrame u)).mp hu
    let A : UnitaryNativeSolution G 1 :=
      ⟨encodeUnaryMatrix (matrix u),
        reindex_isUnitary bitsOneEquiv (matrix_unitary u), hn⟩
    refine ⟨A, ?_⟩
    have he : ofFrame (solutionFrame G A) = u := by
      apply U2.ext
      exact decode_encodeUnaryMatrix (matrix u)
    change projectivize (ofFrame (solutionFrame G A)) = q
    rw [he]
    exact hqu

/-- Nonzero scalar proportionality gives equality in precisely the
pre-existing quotient U2 / scalarUnitaries. Unitarity already forces the
proportionality scalar to have modulus one. -/
theorem solutionProjectiveClass_eq_of_scalar (G : GateLibrary)
    (A B : UnitaryNativeSolution G 1) {c : ℂ} (hc : c ≠ 0)
    (hBA : B.val = c • A.val) :
    solutionProjectiveClass G B = solutionProjectiveClass G A := by
  symm
  apply (projectivize_eq_iff (ofFrame (solutionFrame G A))
    (ofFrame (solutionFrame G B))).mpr
  refine ⟨c, hc, ?_⟩
  change decodeUnaryMatrix B.val = c • decodeUnaryMatrix A.val
  rw [hBA]
  rfl

/-! ## Projective isolation makes that actual map locally constant -/

/-- This is a reusable intermediate lemma. Its isolation premise is
discharged from the actual Jacobian below, not left in the final theorem. -/
theorem solutionProjectiveClass_locallyConstant_of_isolated (G : GateLibrary)
    (hiso : ∀ A : UnitaryNativeSolution G 1, ProjectivelyIsolated G 1 A.val) :
    IsLocallyConstant (solutionProjectiveClass G) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro A
  have he := eventually_scalar_of_projectivelyIsolated (hiso A)
  have ht : Filter.Tendsto (Subtype.val : UnitaryNativeSolution G 1 → LocalMatrix 1)
      (𝓝 A) (𝓝 A.val) := continuous_subtype_val.continuousAt
  filter_upwards [ht.eventually he] with B hB
  obtain ⟨c, hc, hBA⟩ := hB B.property.2
  exact solutionProjectiveClass_eq_of_scalar G A B hc hBA

theorem invertible_native_projectivelyIsolated_of_noUnaryConservation {G : GateLibrary}
    (hG : NoUnaryConservation G) {A : LocalMatrix 1}
    (hunit : IsUnit A) (hsol : NativeTensorEquations G 1 A) :
    ProjectivelyIsolated G 1 A := by
  obtain ⟨y, x, ha⟩ : ∃ y x, A y x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hunit.ne_zero (Matrix.ext h)
  exact projectivelyIsolated_of_chartJacobian_injective hsol ha
    (unary_chartJacobian_injective hG hunit hsol ha)

theorem unitaryNativeSolution_projectivelyIsolated {G : GateLibrary}
    (hG : NoUnaryConservation G) (A : UnitaryNativeSolution G 1) :
    ProjectivelyIsolated G 1 A.val :=
  invertible_native_projectivelyIsolated_of_noUnaryConservation hG
    (toMatrixUnit A.val A.property.1).isUnit A.property.2

theorem solutionProjectiveClass_locallyConstant {G : GateLibrary}
    (hG : NoUnaryConservation G) : IsLocallyConstant (solutionProjectiveClass G) :=
  solutionProjectiveClass_locallyConstant_of_isolated G
    (unitaryNativeSolution_projectivelyIsolated hG)

/-- Compactness is already proved for the domain. A locally constant
map from that compact domain has finite range, which is literally K. -/
theorem K_finite_of_noUnaryConservation {G : GateLibrary}
    (hG : NoUnaryConservation G) : Finite (K G) := by
  have hfin : (Set.range (solutionProjectiveClass G)).Finite :=
    (solutionProjectiveClass_locallyConstant hG).range_finite
  rw [range_solutionProjectiveClass] at hfin
  letI : Fintype (K G) := hfin.fintype
  infer_instance

/-! ## Source hypotheses, with no finiteness or isolation oracle -/

/-- An empty native library satisfies the monomial condition vacuously.
Thus it is logically excluded by the source's existing residual assumption,
not by a new nonempty-library premise. -/
theorem size_pos_of_not_monomial {G : GateLibrary}
    (hm : ¬ SatisfiesMonomialCondition G) : 0 < G.size := by
  by_contra h
  have hz : G.size = 0 := by omega
  apply hm
  refine ⟨identityFrame, ?_⟩
  intro g
  have hg := g.isLt
  omega

/-- The manuscript's actual finite projective exact unary symmetry group. -/
theorem residual_K_finite {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) : Finite (K G) :=
  K_finite_of_noUnaryConservation (noUnaryConservation_of_not_monomial hf hm)

/-- H/K has already been embedded into the finite native sign vectors;
combining that theorem with the derived finiteness of K makes H finite. -/
theorem residual_H_finite {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) : Finite (H G) :=
  UnaryFiniteCharacterQuotient.H_finite_of_K_finite G (residual_K_finite hf hm)

/-- Every invertible solution, including a nonunitary scalar representative,
is isolated in the actual projective chart under the original assumptions. -/
theorem residual_invertible_native_projectivelyIsolated {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) {A : LocalMatrix 1}
    (hunit : IsUnit A) (hsol : NativeTensorEquations G 1 A) :
    ProjectivelyIsolated G 1 A :=
  invertible_native_projectivelyIsolated_of_noUnaryConservation
    (noUnaryConservation_of_not_monomial hf hm) hunit hsol

/-- Finiteness of K and H and the classification of unary tensor solutions.
Invertible solutions are projectively isolated and have injective chart
Jacobians. The description of nonzero singular solutions by pairs of
states with matching native eigenphases holds for every library. -/
theorem residual_unary_tensor_geometry {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) :
    Finite (K G) ∧ Finite (H G) ∧
    (∀ A : LocalMatrix 1,
      (IsUnit A ∧ NativeTensorEquations G 1 A) ↔
        ∃ c : ℂ, c ≠ 0 ∧ ∃ u : U2,
          projectivize u ∈ K G ∧ A = c • encodeUnaryMatrix (matrix u)) ∧
    (∀ A : LocalMatrix 1, IsUnit A → NativeTensorEquations G 1 A →
      ProjectivelyIsolated G 1 A ∧
        ∀ y x : Bits 1, A y x ≠ 0 →
          Function.Injective (chartJacobian G 1 A y x)) ∧
    (∀ A : LocalMatrix 1,
      (A ≠ 0 ∧ ¬ IsUnit A ∧ NativeTensorEquations G 1 A) ↔
        ∃ (c : ℂ) (v w : UnaryState), c ≠ 0 ∧
          A = encodeUnaryMatrix (c • outer v w) ∧ SameNativeEigenphases G v w) := by
  refine ⟨residual_K_finite hf hm, residual_H_finite hf hm, ?_, ?_, ?_⟩
  · exact residual_invertible_native_iff_scalar_K hf hm
  · intro A hunit hsol
    refine ⟨residual_invertible_native_projectivelyIsolated hf hm hunit hsol, ?_⟩
    intro y x ha
    exact residual_unary_chartJacobian_injective hf hm hunit hsol ha
  · exact nonzero_nonunit_native_tensor_solution_iff G

end

end AdditiveDichotomyRebuild.FiniteUnarySymmetry
