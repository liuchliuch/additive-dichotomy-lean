import AdditiveDichotomyRebuild.ProjectiveFiniteExtension
import AdditiveDichotomyRebuild.PositiveWordSubstitution

/-! Projectively nontrivial actual width-group elements arbitrarily near the
identity, derived from compactness and infinitude of the actual projective image. -/
namespace AdditiveDichotomyRebuild.ProjectiveNearIdentity
open GateSemantics ProjectiveTower ProjectiveFiniteExtension PositiveWordSubstitution
open Filter Set Topology
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Compactness forces an infinite homomorphic subgroup image to have
nonkernel representatives in every identity neighborhood. The target group
needs no topology; infinitude refers to this image, not to the source subgroup. -/
theorem exists_nonkernel_mem_nhds {K Q : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [Group Q]
    (H : Subgroup K) (q : K →* Q) (hinf : ¬ Finite (H.map q))
    (U : Set K) (hU : U ∈ 𝓝 (1 : K)) :
    ∃ x : K, x ∈ H ∧ x ∈ U ∧ q x ≠ 1 := by
  classical
  by_contra hn
  have hker : ∀ x ∈ H, x ∈ U → q x = 1 := by
    intro x hx hxu
    by_contra hq
    exact hn ⟨x, hx, hxu, hq⟩
  have hlocal : ∀ x : K, ∃ W : Set K, IsOpen W ∧ x ∈ W ∧
      ∀ a ∈ W, ∀ b ∈ W, a⁻¹ * b ∈ U := by
    intro x
    have hc : Continuous (fun p : K × K => p.1⁻¹ * p.2) := by fun_prop
    have hp : {p : K × K | p.1⁻¹ * p.2 ∈ U} ∈ 𝓝 (x, x) :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨V, W, hVo, hxV, hWo, hxW, hVW⟩ := mem_nhds_prod_iff'.mp hp
    exact ⟨V ∩ W, hVo.inter hWo, ⟨hxV, hxW⟩,
      fun a ha b hb => hVW (show (a, b) ∈ V ×ˢ W from ⟨ha.1, hb.2⟩)⟩
  choose W hWo hxW hpair using hlocal
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hWo
    (by intro x _; exact mem_iUnion.mpr ⟨x, hxW x⟩)
  have hfinite (x : K) : (q '' ((H : Set K) ∩ W x)).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨a, ⟨ha, haW⟩, rfl⟩ _ ⟨b, ⟨hb, hbW⟩, rfl⟩
    have he := hker (a⁻¹ * b) (H.mul_mem (H.inv_mem ha) hb) (hpair x a haW b hbW)
    simpa only [map_mul, map_inv, inv_mul_eq_one] using he
  have hf : (⋃ x ∈ (s : Set K), q '' ((H : Set K) ∩ W x)).Finite :=
    s.finite_toSet.biUnion (fun x _ => hfinite x)
  apply hinf
  have hsub : (H.map q : Set Q) ⊆ ⋃ x ∈ (s : Set K), q '' ((H : Set K) ∩ W x) := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact mem_iUnion₂.mpr ⟨z, hz, ⟨x, ⟨hx, hxz⟩, rfl⟩⟩
  exact (hf.subset hsub).to_subtype

/-- In particular, an infinite subgroup of a compact topological group has
an actual nonidentity member in every identity neighborhood. -/
theorem infinite_subgroup_identity_not_isolated {K : Type*} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (H : Subgroup K) (hinf : ¬ Finite H) (U : Set K) (hU : U ∈ 𝓝 (1 : K)) :
    ∃ x : K, x ∈ H ∧ x ∈ U ∧ x ≠ 1 := by
  apply exists_nonkernel_mem_nhds H (MonoidHom.id K) _ U hU
  simpa using hinf

/-- The unitary equations cut out a closed subset of the finite matrix space. -/
theorem isClosed_unitary_matrices (n : ℕ) :
    IsClosed {A : QubitMatrix n | IsUnitary A} := by
  have hl : Continuous (fun A : QubitMatrix n => A.conjTranspose * A) := by fun_prop
  have hr : Continuous (fun A : QubitMatrix n => A * A.conjTranspose) := by fun_prop
  change IsClosed ({A : QubitMatrix n | A.conjTranspose * A = 1} ∩
    {A : QubitMatrix n | A * A.conjTranspose = 1})
  exact (isClosed_eq hl continuous_const).inter (isClosed_eq hr continuous_const)

/-- Compactness is proved from entry bounds and closed unitary equations. -/
theorem isCompact_unitary_matrices (n : ℕ) :
    IsCompact {A : QubitMatrix n | IsUnitary A} := by
  have hb : IsCompact {A : QubitMatrix n | ∀ x y, A x y ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite (fun _ : Bits n =>
      isCompact_pi_infinite (fun _ : Bits n => isCompact_closedBall (0 : ℂ) 1))
  apply hb.of_isClosed_subset (isClosed_unitary_matrices n)
  intro A hA x y
  simpa only [Metric.mem_closedBall, dist_zero_right] using hA.entry_norm_le_one y x

/-- Turn an actual unitary matrix into the existing unitary subgroup of GL. -/
def unitaryOfMatrix {n : ℕ} (A : {A : QubitMatrix n // IsUnitary A}) : UnitaryGroup n :=
  ⟨toMatrixUnit A.val A.property, A.property⟩

theorem continuous_unitaryOfMatrix (n : ℕ) :
    Continuous (unitaryOfMatrix (n := n)) := by
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_subtype_val
  · change Continuous (fun A : {A : QubitMatrix n // IsUnitary A} => A.val.conjTranspose)
    fun_prop

theorem unitaryOfMatrix_surjective (n : ℕ) : Function.Surjective (unitaryOfMatrix (n := n)) := by
  intro u
  refine ⟨⟨(u.val : QubitMatrix n), u.property⟩, ?_⟩
  apply Subtype.ext
  apply Units.ext
  rfl

instance unitaryGroupCompact (n : ℕ) : CompactSpace (UnitaryGroup n) := by
  let : CompactSpace {A : QubitMatrix n // IsUnitary A} :=
    isCompact_iff_compactSpace.mp (isCompact_unitary_matrices n)
  constructor
  rw [← Set.range_eq_univ.mpr (unitaryOfMatrix_surjective n)]
  exact isCompact_range (continuous_unitaryOfMatrix n)

/-- Keep precisely the original width group inside the compact unitary group. -/
def unitaryWidthSubgroup (G : GateLibrary) (n : ℕ) : Subgroup (UnitaryGroup n) :=
  (widthGroup G n).comap (unitarySubgroup n).subtype

def unitaryProjectivize (n : ℕ) : UnitaryGroup n →* ProjectiveAmbientGroup n :=
  (projectivize n).comp (unitarySubgroup n).subtype

theorem unitaryWidthSubgroup_projective_image (G : GateLibrary) (n : ℕ) :
    (unitaryWidthSubgroup G n).map (unitaryProjectivize n) = projectiveWidthGroup G n := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.val, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, widthGroup_isUnitary hu⟩, hu, rfl⟩

/-- Arbitrarily near the literal identity matrix is a projectively nontrivial
member of the original width group. Infinite scalar phases cannot satisfy
its hypothesis, which is infinitude of the exact ambient-scalar quotient. -/
theorem actual_projective_nontrivial_near_identity (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n))
    (U : Set (QubitMatrix n)) (hU : U ∈ 𝓝 (1 : QubitMatrix n)) :
    ∃ u : AmbientGroup n, u ∈ widthGroup G n ∧
      (u : QubitMatrix n) ∈ U ∧ projectivize n u ≠ 1 := by
  have hc : Continuous (fun u : UnitaryGroup n => (u.val : QubitMatrix n)) :=
    Units.continuous_val.comp continuous_subtype_val
  have hn : {u : UnitaryGroup n | (u.val : QubitMatrix n) ∈ U} ∈ 𝓝 (1 : UnitaryGroup n) :=
    hc.continuousAt.preimage_mem_nhds hU
  obtain ⟨u, hu, hnear, hp⟩ := exists_nonkernel_mem_nhds
    (unitaryWidthSubgroup G n) (unitaryProjectivize n)
    (by rwa [unitaryWidthSubgroup_projective_image]) _ hn
  exact ⟨u.val, hu, hnear, hp⟩


/-- Actual complex-linear conjugation on the full matrix endomorphism space. -/
def adjointEnd {n : ℕ} (U : QubitMatrix n) : Module.End ℂ (QubitMatrix n) where
  toFun A := U * A * U.conjTranspose
  map_add' A B := by simp [mul_add, add_mul]
  map_smul' c A := by simp

@[simp] theorem adjointEnd_one (n : ℕ) : adjointEnd (1 : QubitMatrix n) = 1 := by
  ext A
  simp [adjointEnd]

theorem adjointEnd_mul {n : ℕ} (U V : QubitMatrix n) :
    adjointEnd (U * V) = adjointEnd U * adjointEnd V := by
  ext A
  simp [adjointEnd, Matrix.conjTranspose_mul, mul_assoc]

/-- The genuine adjoint representation of the existing unitary group. -/
def unitaryAdjoint (n : ℕ) : UnitaryGroup n →* Module.End ℂ (QubitMatrix n) where
  toFun u := adjointEnd (u.val : QubitMatrix n)
  map_one' := adjointEnd_one n
  map_mul' _ _ := adjointEnd_mul _ _

/-- An invertible scalar in the matrix ring has a nonzero complex coefficient. -/
theorem projective_eq_one_iff_scalar {n : ℕ} (u : AmbientGroup n) :
    projectivize n u = 1 ↔ ∃ c : ℂ, (u : QubitMatrix n) = c • (1 : QubitMatrix n) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (projectivize_eq_one_iff u).mp h
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      intro hz
      exact Units.ne_zero u (by simpa only [hz, zero_smul] using hc)
    exact (projectivize_eq_one_iff u).mpr ⟨Units.mk0 c hc0, hc⟩

/-- Conjugation fixes the entire matrix algebra exactly for ambient scalars.
The proof uses actual matrix units, not the center of the generated subgroup. -/
theorem adjointEnd_eq_one_iff_scalar {n : ℕ} (U : QubitMatrix n)
    (hU : IsUnitary U) :
    adjointEnd U = 1 ↔ ∃ c : ℂ, U = c • (1 : QubitMatrix n) := by
  classical
  constructor
  · intro h
    have hcomm (A : QubitMatrix n) : U * A = A * U := by
      have he : U * A * U.conjTranspose = A := congrArg (fun f : Module.End ℂ (QubitMatrix n) => f A) h
      have hm := congrArg (fun B : QubitMatrix n => B * U) he
      simpa only [mul_assoc, hU.1, mul_one] using hm
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single
      (M := U) (fun i j _ => (hcomm (Matrix.single i j 1)).symm)
    refine ⟨c, ?_⟩
    rw [← hc]
    ext x y
    simp [Matrix.scalar_apply, Matrix.diagonal, Matrix.one_apply]
  · rintro ⟨c, hc⟩
    apply LinearMap.ext
    intro A
    change U * A * U.conjTranspose = A
    have hcomm : U * A = A * U := by rw [hc]; simp
    rw [hcomm, mul_assoc, hU.2, mul_one]

/-- Exact equality of the scalar kernels of projectivization and the actual
adjoint representation. Infinite scalar phases have trivial adjoint action. -/
theorem unitaryAdjoint_eq_one_iff_projectivize {n : ℕ} (u : UnitaryGroup n) :
    unitaryAdjoint n u = 1 ↔ projectivize n u.val = 1 := by
  exact (adjointEnd_eq_one_iff_scalar _ u.property).trans
    (projective_eq_one_iff_scalar u.val).symm

/-- A concrete nonscalar matrix witness in every identity neighborhood. -/
theorem actual_nonscalar_near_identity (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n))
    (U : Set (QubitMatrix n)) (hU : U ∈ 𝓝 (1 : QubitMatrix n)) :
    ∃ u : AmbientGroup n, u ∈ widthGroup G n ∧
      (u : QubitMatrix n) ∈ U ∧
      ¬ ∃ c : ℂ, (u : QubitMatrix n) = c • (1 : QubitMatrix n) := by
  obtain ⟨u, hu, hnear, hp⟩ := actual_projective_nontrivial_near_identity G n hinf U hU
  exact ⟨u, hu, hnear, fun hs => hp ((projective_eq_one_iff_scalar u).mpr hs)⟩

/-- The actual adjoint action is continuous in matrix coordinates, with the
pointwise topology on the full matrix function space. -/
theorem continuous_adjoint_action (n : ℕ) :
    Continuous (fun U : QubitMatrix n => fun A : QubitMatrix n => adjointEnd U A) := by
  apply continuous_pi
  intro A
  change Continuous (fun U : QubitMatrix n => U * A * U.conjTranspose)
  fun_prop

/-- Every neighborhood of the identity adjoint action contains a nonidentity
adjoint action of an actual original width-group member. -/
theorem actual_nonidentity_adjoint_near_identity (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n))
    (V : Set (QubitMatrix n → QubitMatrix n))
    (hV : V ∈ 𝓝 (id : QubitMatrix n → QubitMatrix n)) :
    ∃ u : AmbientGroup n, u ∈ widthGroup G n ∧
      (fun A => adjointEnd (u : QubitMatrix n) A) ∈ V ∧
      adjointEnd (u : QubitMatrix n) ≠ 1 := by
  have hpre : {U : QubitMatrix n | (fun A => adjointEnd U A) ∈ V} ∈
      𝓝 (1 : QubitMatrix n) :=
    (continuous_adjoint_action n).continuousAt.preimage_mem_nhds (by
      change V ∈ 𝓝 (fun A : QubitMatrix n => A) at hV
      simpa only [adjointEnd_one, Module.End.one_apply] using hV)
  obtain ⟨u, hu, hn, hs⟩ := actual_nonscalar_near_identity G n hinf _ hpre
  exact ⟨u, hu, hn, fun he => hs ((adjointEnd_eq_one_iff_scalar _ (widthGroup_isUnitary hu)).mp he)⟩

/-- Pure native signed generation inside the compact unitary group. -/
def unitaryNativeWidthSubgroup (G : GateLibrary) (n : ℕ) : Subgroup (UnitaryGroup n) :=
  (nativeWidthGroup G n).comap (unitarySubgroup n).subtype

theorem unitaryNativeWidthSubgroup_projective_image (G : GateLibrary) (n : ℕ) :
    (unitaryNativeWidthSubgroup G n).map (unitaryProjectivize n) =
      nativeProjectiveWidthGroup G n := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.val, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, widthGroup_isUnitary (nativeWidthGroup_le_widthGroup G n hu)⟩, hu, rfl⟩

/-- Physical wire permutations are removed by their finite extension theorem.
Thus projective infinitude supplies a pure native subgroup member near one. -/
theorem actual_native_projective_nontrivial_near_identity (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n))
    (U : Set (QubitMatrix n)) (hU : U ∈ 𝓝 (1 : QubitMatrix n)) :
    ∃ u : AmbientGroup n, u ∈ nativeWidthGroup G n ∧
      (u : QubitMatrix n) ∈ U ∧ projectivize n u ≠ 1 := by
  have hninf : ¬ Finite (nativeProjectiveWidthGroup G n) :=
    fun hf => hinf ((projectiveWidthGroup_finite_iff_native G n).mpr hf)
  have hc : Continuous (fun u : UnitaryGroup n => (u.val : QubitMatrix n)) :=
    Units.continuous_val.comp continuous_subtype_val
  have hn : {u : UnitaryGroup n | (u.val : QubitMatrix n) ∈ U} ∈ 𝓝 (1 : UnitaryGroup n) :=
    hc.continuousAt.preimage_mem_nhds hU
  obtain ⟨u, hu, hnear, hp⟩ := exists_nonkernel_mem_nhds
    (unitaryNativeWidthSubgroup G n) (unitaryProjectivize n)
    (by rwa [unitaryNativeWidthSubgroup_projective_image]) _ hn
  exact ⟨u.val, hu, hnear, hp⟩

/-- Every pure native subgroup member is represented by an actual chronological
signed word on the existing placements. No physical permutation is inserted. -/
theorem nativeWidthGroup_exists_signedWord {G : GateLibrary} {n : ℕ}
    {u : AmbientGroup n} (hu : u ∈ nativeWidthGroup G n) :
    ∃ w : SignedWord G n, evaluateSigned w = (u : QubitMatrix n) := by
  change u ∈ Subgroup.closure (nativeGenerators G n) at hu
  induction hu using Subgroup.closure_induction_right with
  | one => exact ⟨[], rfl⟩
  | mul_right x hx y hy ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨a, rfl⟩ := hy
      refine ⟨⟨a, false⟩ :: w, ?_⟩
      simp [evaluateSigned, SignedApplication.matrix, hw]
  | mul_inv_cancel x hx y hy ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨a, rfl⟩ := hy
      refine ⟨⟨a, true⟩ :: w, ?_⟩
      simp only [evaluateSigned, SignedApplication.matrix, ↓reduceIte,
        hw, Units.val_mul, matrixUnit_inv_eq_conjTranspose (nativeGateUnit a) a.isUnitary, nativeGateUnit_val]

/-- The actual signed-native-word conclusion. Every identity neighborhood
contains its literal matrix, which remains nonscalar. Infinitude is measured
in the ambient scalar quotient, and all symbols are original gate placements. -/
theorem signed_native_word_near_identity (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n))
    (U : Set (QubitMatrix n)) (hU : U ∈ 𝓝 (1 : QubitMatrix n)) :
    ∃ w : SignedWord G n, evaluateSigned w ∈ U ∧
      ¬ ∃ c : ℂ, evaluateSigned w = c • (1 : QubitMatrix n) := by
  obtain ⟨u, hu, hnear, hp⟩ :=
    actual_native_projective_nontrivial_near_identity G n hinf U hU
  obtain ⟨w, hw⟩ := nativeWidthGroup_exists_signedWord hu
  refine ⟨w, hw ▸ hnear, ?_⟩
  intro hs
  apply hp
  apply (projective_eq_one_iff_scalar u).mpr
  simpa only [hw] using hs

/-- An adjoint identity-neighborhood also has a literal signed native word
witness. Scalar words cannot serve as the nonidentity adjoint witness. -/
theorem signed_native_word_nonidentity_adjoint_near_identity
    (G : GateLibrary) (n : ℕ) (hinf : ¬ Finite (projectiveWidthGroup G n))
    (V : Set (QubitMatrix n → QubitMatrix n))
    (hV : V ∈ 𝓝 (id : QubitMatrix n → QubitMatrix n)) :
    ∃ w : SignedWord G n, (fun A => adjointEnd (evaluateSigned w) A) ∈ V ∧
      adjointEnd (evaluateSigned w) ≠ 1 := by
  have hpre : {U : QubitMatrix n | (fun A => adjointEnd U A) ∈ V} ∈
      𝓝 (1 : QubitMatrix n) :=
    (continuous_adjoint_action n).continuousAt.preimage_mem_nhds (by
      change V ∈ 𝓝 (fun A : QubitMatrix n => A) at hV
      simpa only [adjointEnd_one, Module.End.one_apply] using hV)
  obtain ⟨w, hn, hs⟩ := signed_native_word_near_identity G n hinf _ hpre
  exact ⟨w, hn, fun he => hs ((adjointEnd_eq_one_iff_scalar _
    (evaluateSigned_isUnitary w)).mp he)⟩

end
end AdditiveDichotomyRebuild.ProjectiveNearIdentity
