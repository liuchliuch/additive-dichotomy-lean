import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyUnaryFrame
import AdditiveDichotomyRebuild.NativeNormalClassTwoCliffordFrameNormalizer
import AdditiveDichotomyRebuild.NativeFrameTowerTransport

/-!
# A common unary frame for the Pauli normalizer

The two unary generator rays on each site generate the standard
projective Pauli group in the common frame. The standard group equals
its projective centralizer, so inclusion in the abelian group of
intrinsic Pauli rays implies equality. Thus the same frame makes
every element of the intrinsic normalizer Clifford.
-/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyNormalizer
open GateSemantics PauliNormalForm NativeExtraspecialOperatorBasis NativeCanonicalPauliFrame
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeFiniteTowerCliffordAssemblyBlockIntersections
open NativeFiniteTowerCliffordAssemblyPauliInclusion
open NativeFiniteTowerCliffordAssemblyUnaryRays NativeFiniteTowerCliffordAssemblyUnaryFrame
open NativeNormalClassTwoCliffordFrameNormalizer NativeFrameTowerTransport
open GlobalCommonDiagonal LocalAdjointProductRigidity CommonUnaryFrame
open OneSitePauliAlgebra (pauliX pauliZ)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P] {n : ℕ}

def projectiveFrame (V : UnaryFrame) (n : ℕ) :
    ProjectiveMatrixGroup (Bits n) →* ProjectiveMatrixGroup (Bits n) :=
  (MulAut.conj (project (frameUnit V n))⁻¹).toMonoidHom

theorem projectiveFrame_apply (V : UnaryFrame) (u : (QubitMatrix n)ˣ) :
    projectiveFrame V n (project u) = project (frameConjugation V n u) := by
  change (project (frameUnit V n))⁻¹ * project u * ((project (frameUnit V n))⁻¹)⁻¹ =
    project ((frameUnit V n)⁻¹ * u * ((frameUnit V n)⁻¹)⁻¹)
  simp only [map_mul, map_inv]

def framedPauli (s : System P (Bits n)) (V : UnaryFrame) :
    Subgroup (ProjectiveMatrixGroup (Bits n)) := (projectivePauli s).map (projectiveFrame V n)

theorem siteOperator_pauliX (i : Fin n) : siteOperator i pauliX = xPauli i := by
  classical
  ext y x
  have hx (a b : Bit) : pauliX a b = if a = flipBit b then 1 else 0 := by
    fin_cases a <;> fin_cases b <;> simp [pauliX, flipBit]
  have he : y = flipWire i x ↔
      (fun j : PortLocalAxisGeometry.OtherPort i => y j.val) =
        (fun j : PortLocalAxisGeometry.OtherPort i => x j.val) ∧ y i = flipBit (x i) := by
    constructor
    · rintro rfl
      constructor
      · funext j
        simp [flipWire, j.property]
      · simp [flipWire]
    · rintro ⟨hoff, hi⟩
      funext j
      by_cases hj : j = i
      · subst j
        simpa [flipWire] using hi
      · simpa [flipWire, hj] using congrFun hoff ⟨j, hj⟩
  rw [siteOperator_apply]
  simp only [xPauli, he]
  by_cases hoff : (fun j : PortLocalAxisGeometry.OtherPort i => y j.val) =
      (fun j : PortLocalAxisGeometry.OtherPort i => x j.val)
  · simp only [hoff, ite_true, true_and, hx]
  · simp only [hoff, ite_false, false_and]

theorem unaryConj_inverse (V : UnaryFrame) (A : UnaryMatrix) :
    unaryConj V (V.matrix * A * V.matrix.conjTranspose) = A := by
  unfold unaryConj
  calc
    _ = (V.matrix.conjTranspose * V.matrix) * A *
        (V.matrix.conjTranspose * V.matrix) := by noncomm_ring
    _ = A := by rw [V.unitary.1]; simp

theorem project_mem_of_pauliRay (s : System P (Bits n)) (u : (QubitMatrix n)ˣ)
    (h : PauliRay s u.val) : project u ∈ projectivePauli s := by
  obtain ⟨p, c, hc, he⟩ := h
  have hp : project u = project (s.representative p) := by
    apply (project_eq_iff _ _).mpr
    refine ⟨Units.mk0 c hc, ?_⟩
    apply Units.ext
    simpa only [Units.val_mul, scalarHom_val, Units.val_mk0, smul_mul_assoc, one_mul] using he
  rw [hp]
  exact Subgroup.subset_closure ⟨p, rfl⟩

/-- The chosen unary axes give the literal standard site generators in
the framed intrinsic projective group. -/
theorem generator_mem_framed (s : System P (Bits n)) (V : UnaryFrame)
    (i : Fin n) (A : UnaryMatrix) (u : (QubitMatrix n)ˣ)
    (hu : u.val = siteOperator i A)
    (hray : UnaryPauliRay s i (V.matrix * A * V.matrix.conjTranspose)) :
    project u ∈ framedPauli s V := by
  obtain ⟨p, c, hc, he⟩ := hray
  have hf := congrArg (inFrame V) he
  rw [inFrame_siteOperator, unaryConj_inverse] at hf
  have hscalar : inFrame V (c • (s.representative p : QubitMatrix n)) =
      c • inFrame V (s.representative p : QubitMatrix n) := by
    simp only [inFrame, mul_smul_comm, smul_mul_assoc]
  rw [hscalar, ← hu] at hf
  have hproj : project u = project (frameConjugation V n (s.representative p)) := by
    apply (project_eq_iff _ _).mpr
    refine ⟨Units.mk0 c hc, ?_⟩
    apply Units.ext
    simpa only [Units.val_mul, scalarHom_val, Units.val_mk0, smul_mul_assoc, one_mul,
      frameConjugation_val] using hf
  refine ⟨project (s.representative p), Subgroup.subset_closure ⟨p, rfl⟩, ?_⟩
  exact (projectiveFrame_apply V _).trans hproj.symm

theorem standardPauli_le_framed (s : System P (Bits n)) (V : UnaryFrame)
    (hV : ∀ i : Fin n,
      UnaryPauliRay s i (V.matrix * pauliZ * V.matrix.conjTranspose) ∧
      UnaryPauliRay s i (V.matrix * pauliX * V.matrix.conjTranspose)) :
    projectivePauli (standardSystem n) ≤ framedPauli s V := by
  have hordinary : pauliSubgroup n ≤ (framedPauli s V).comap project := by
    apply (Subgroup.closure_le _).mpr
    intro u hu
    change project u ∈ framedPauli s V
    rcases hu with hphase | ⟨i, hx⟩ | ⟨i, hz⟩
    · have he : u = scalarHom (Units.mk0 Complex.I Complex.I_ne_zero) := Units.ext hphase
      rw [he, project_scalar]
      exact (framedPauli s V).one_mem
    · exact generator_mem_framed s V i pauliX u (hx.trans (siteOperator_pauliX i).symm) (hV i).2
    · exact generator_mem_framed s V i pauliZ u (hz.trans (siteOperator_pauliZ i).symm) (hV i).1
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨q, rfl⟩
  apply hordinary
  change standardRepresentative q ∈ pauliSubgroup n
  exact normalUnit_mem 1 (by norm_num) q.1.bits q.2.bits

theorem framedPauli_le_centralizer (s : System P (Bits n)) (V : UnaryFrame) :
    framedPauli s V ≤ Subgroup.centralizer (framedPauli s V : Set _) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hx' : x ∈ Subgroup.centralizer (projectivePauli s : Set _) := by
    rwa [projectivePauli_centralizer]
  simp only [← map_mul, hx' y hy]

/-- Inclusion of the recovered unary generators already determines the
entire ambient Pauli group, by its proved projective centralizer rigidity. -/
theorem framedPauli_eq_standard (s : System P (Bits n)) (V : UnaryFrame)
    (hV : ∀ i : Fin n,
      UnaryPauliRay s i (V.matrix * pauliZ * V.matrix.conjTranspose) ∧
      UnaryPauliRay s i (V.matrix * pauliX * V.matrix.conjTranspose)) :
    framedPauli s V = projectivePauli (standardSystem n) := by
  have hle := standardPauli_le_framed s V hV
  apply le_antisymm _ hle
  calc
    framedPauli s V ≤ Subgroup.centralizer (framedPauli s V : Set _) :=
      framedPauli_le_centralizer s V
    _ ≤ Subgroup.centralizer (projectivePauli (standardSystem n) : Set _) :=
      Subgroup.centralizer_le hle
    _ = projectivePauli (standardSystem n) := projectivePauli_centralizer _

/-- Every actual unitary normalizer is Clifford in this same unary frame. -/
theorem normalizer_clifford_in_common_frame (s : System P (Bits n)) (V : UnaryFrame)
    (hV : ∀ i : Fin n,
      UnaryPauliRay s i (V.matrix * pauliZ * V.matrix.conjTranspose) ∧
      UnaryPauliRay s i (V.matrix * pauliX * V.matrix.conjTranspose))
    (U : Matrix.unitaryGroup (Bits n) ℂ)
    (hU : project (Unitary.toUnits U) ∈ Subgroup.normalizer (projectivePauli s : Set _)) :
    IsCliffordUnitary (inFrame V U.val) := by
  let W : Matrix.unitaryGroup (Bits n) ℂ :=
    ⟨inFrame V U.val, TensorFrameReflection.inFrame_isUnitary V U.property⟩
  apply clifford_of_projective_normalizer W
  have hn : projectiveFrame V n (project (Unitary.toUnits U)) ∈
      Subgroup.normalizer (framedPauli s V : Set _) := by
    apply Subgroup.le_normalizer_map (H := projectivePauli s) (projectiveFrame V n)
    exact ⟨project (Unitary.toUnits U), hU, rfl⟩
  rw [framedPauli_eq_standard s V hV, projectiveFrame_apply] at hn
  have he : frameConjugation V n (Unitary.toUnits U) = Unitary.toUnits W := by
    apply Units.ext
    exact frameConjugation_val V _
  rwa [he] at hn

/-- Source-facing full-space frame recovery: actual projective block
inclusion and actual permutation normalization suffice. All local bases,
axes, the common unary frame and the full intrinsic Pauli equality are
constructed internally. -/
theorem common_clifford_frame_of_block_inclusion {k : ℕ}
    (s : System P (Bits n)) (h2 : ∀ p : P, p * p = 1)
    (Qb : {J : Finset (Fin n) // J.card = k} → Type*)
    [∀ J, CommGroup (Qb J)] [∀ J, Fintype (Qb J)] [∀ J, DecidableEq (Qb J)]
    (t : (J : {J : Finset (Fin n) // J.card = k}) → System (Qb J) (Bits J.val.card))
    (hinclusion : ∀ J q,
      project (placedUnit (supportPlacement J.val) ((t J).representative q)) ∈ projectivePauli s)
    (hkpos : 0 < k) (hk : k < n)
    (hperm : ∀ σ : Equiv.Perm (Fin n), project (ProjectiveTower.physicalPermutationHom n σ) ∈
      Subgroup.normalizer (projectivePauli s : Set _)) :
    ∃ V : UnaryFrame, framedPauli s V = projectivePauli (standardSystem n) ∧
      ∀ U : Matrix.unitaryGroup (Bits n) ℂ,
        project (Unitary.toUnits U) ∈ Subgroup.normalizer (projectivePauli s : Set _) →
          IsCliffordUnitary (inFrame V U.val) := by
  obtain ⟨V, hV⟩ := common_unary_generator_frame_of_block_inclusion
    s h2 Qb t hinclusion hkpos hk hperm
  exact ⟨V, framedPauli_eq_standard s V hV, normalizer_clifford_in_common_frame s V hV⟩

end
end AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyNormalizer
