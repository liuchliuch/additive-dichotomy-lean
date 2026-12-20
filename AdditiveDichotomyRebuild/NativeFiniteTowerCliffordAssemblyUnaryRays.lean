import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyPauliInclusion
import AdditiveDichotomyRebuild.NativeSymplecticPauliNormalization
import AdditiveDichotomyRebuild.LocalAdjointProductRigidity

/-! Actual physical permutations identify the intrinsic unary Pauli rays
at all ports. The identities concern literal matrices and the actual
projective normalizer, without choosing a global or unary frame.
-/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyUnaryRays
open GateSemantics NativeExtraspecialOperatorBasis NativeSymplecticPauliNormalization
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeFiniteTowerCliffordAssemblyBlockIntersections
open NativeFiniteTowerCliffordAssemblyPauliInclusion
open OneSitePauliAlgebra (Hermitian)
open GlobalCommonDiagonal LocalAdjointProductRigidity AxisLineNormalization OneAxisNormalizerMonomial
open LocalPauliLineClassification PortTensorFactorization
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P] {n : ℕ}

def PauliRay (s : System P (Bits n)) (A : QubitMatrix n) : Prop :=
  ∃ p : P, ∃ c : ℂ, c ≠ 0 ∧ A = c • (s.representative p : QubitMatrix n)

def UnaryPauliRay (s : System P (Bits n)) (i : Fin n) (A : UnaryMatrix) : Prop :=
  PauliRay s (siteOperator i A)

def NormalizedUnaryPauliRay (s : System P (Bits n)) (i : Fin n) (A : UnaryMatrix) : Prop :=
  Hermitian A ∧ A * A = 1 ∧ UnaryPauliRay s i A

theorem unaryPauliRay_smul (s : System P (Bits n)) (i : Fin n)
    {A : UnaryMatrix} (hA : UnaryPauliRay s i A) (c : ℂ) (hc : c ≠ 0) :
    UnaryPauliRay s i (c • A) := by
  obtain ⟨p, z, hz, he⟩ := hA
  refine ⟨p, c * z, mul_ne_zero hc hz, ?_⟩
  rw [siteOperator_complex_smul, he, smul_smul]

theorem pauliRay_of_project_mem (s : System P (Bits n)) (U : (QubitMatrix n)ˣ)
    (hU : project U ∈ projectivePauli s) : PauliRay s U.val := by
  change project U ∈ (projectivePauli s : Set _) at hU
  rw [projectivePauli_eq_range] at hU
  obtain ⟨p, hp⟩ := hU
  obtain ⟨c, hc⟩ := (project_eq_iff _ _).mp hp.symm
  refine ⟨p, c, c.ne_zero, ?_⟩
  simpa only [Units.val_mul, scalarHom_val, smul_mul_assoc, one_mul] using
    congrArg Units.val hc

theorem pauliRay_conjugate (s : System P (Bits n)) (U : (QubitMatrix n)ˣ)
    (hU : project U ∈ Subgroup.normalizer (projectivePauli s : Set _))
    {A : QubitMatrix n} (hA : PauliRay s A) :
    PauliRay s (U.val * A * (U⁻¹).val) := by
  obtain ⟨p, c, hc, rfl⟩ := hA
  have hp : project (U * s.representative p * U⁻¹) ∈ projectivePauli s := by
    simp only [map_mul, map_inv]
    exact (Subgroup.mem_normalizer_iff.mp hU _).mp (Subgroup.subset_closure ⟨p, rfl⟩)
  obtain ⟨q, d, hd, hq⟩ := pauliRay_of_project_mem s _ hp
  refine ⟨q, c * d, mul_ne_zero hc hd, ?_⟩
  change U.val * (c • (s.representative p).val) * (U⁻¹).val = _
  rw [mul_smul_comm, smul_mul_assoc]
  change c • (U * s.representative p * U⁻¹).val = _
  rw [hq, smul_smul]

/-- Normalization by the actual physical wire permutation transports the
same literal unary matrix, not a relabelled unary frame. -/
theorem unaryPauliRay_permutation (s : System P (Bits n))
    (σ : Equiv.Perm (Fin n))
    (hσ : project (ProjectiveTower.physicalPermutationHom n σ) ∈
      Subgroup.normalizer (projectivePauli s : Set _))
    (i : Fin n) {A : UnaryMatrix} (hA : UnaryPauliRay s i A) :
    UnaryPauliRay s (σ i) A := by
  have h := pauliRay_conjugate s (ProjectiveTower.physicalPermutationHom n σ) hσ hA
  change PauliRay s (ProjectiveTower.physicalPermutation σ * siteOperator i A *
    (ProjectiveTower.physicalPermutation σ).conjTranspose) at h
  change PauliRay s (conjugationLinear (ProjectiveTower.physicalPermutation σ)
    (siteOperator i A)) at h
  rw [physicalPermutation_conjugation_site] at h
  exact h

/-- All unary ray sets coincide when the actual permutation subgroup
normalizes the intrinsic Pauli group. -/
theorem unaryPauliRay_sites_iff (s : System P (Bits n))
    (hperm : ∀ σ : Equiv.Perm (Fin n), project (ProjectiveTower.physicalPermutationHom n σ) ∈
      Subgroup.normalizer (projectivePauli s : Set _))
    (i j : Fin n) (A : UnaryMatrix) : UnaryPauliRay s i A ↔ UnaryPauliRay s j A := by
  classical
  constructor
  · intro h
    simpa using unaryPauliRay_permutation s (Equiv.swap i j) (hperm _) i h
  · intro h
    simpa using unaryPauliRay_permutation s (Equiv.swap j i) (hperm _) j h

theorem normalizedUnaryPauliRay_sites_iff (s : System P (Bits n))
    (hperm : ∀ σ : Equiv.Perm (Fin n), project (ProjectiveTower.physicalPermutationHom n σ) ∈
      Subgroup.normalizer (projectivePauli s : Set _))
    (i j : Fin n) (A : UnaryMatrix) :
    NormalizedUnaryPauliRay s i A ↔ NormalizedUnaryPauliRay s j A := by
  simp only [NormalizedUnaryPauliRay, unaryPauliRay_sites_iff s hperm i j]

def siteComplexLinear (i : Fin n) : UnaryMatrix →ₗ[ℂ] QubitMatrix n where
  toFun := siteOperator i
  map_add' := (siteLinear i).map_add
  map_smul' := siteOperator_complex_smul i

theorem siteComplexLinear_injective (i : Fin n) : Function.Injective (siteComplexLinear i) :=
  siteLinear_injective i

@[simp] theorem siteOperator_conjTranspose (i : Fin n) (A : UnaryMatrix) :
    siteOperator i A.conjTranspose = (siteOperator i A).conjTranspose := by
  classical
  simp only [siteOperator, tensorFactors_conjTranspose]
  congr 1
  funext j
  simp only [siteFactors]
  split_ifs <;> simp

theorem localSpace_singleton_eq_range (i : Fin n) :
    localSpace ({i} : Set (Fin n)) = LinearMap.range (siteComplexLinear i) := by
  classical
  have hr : Set.range (singlePort i) = ({i} : Set (Fin n)) := by
    ext j
    simp only [Set.mem_range, Set.mem_singleton_iff, singlePort, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
  rw [← hr, localSpace_range_placement]
  ext A
  constructor
  · rintro ⟨U, rfl⟩
    let B : UnaryMatrix := fun a b => U (fun _ => a) (fun _ => b)
    refine ⟨B, ?_⟩
    change siteOperator i B = place (singlePort i) U
    rw [siteOperator_eq_place]
    congr 1
    ext x y
    change U (fun _ => x 0) (fun _ => y 0) = U x y
    congr 1 <;> funext j <;> rw [Fin.eq_zero j]
  · rintro ⟨B, rfl⟩
    exact ⟨unaryQubitMatrix B, (siteOperator_eq_place i B).symm⟩

/-- Binary commutator characters give actual signed commutation of any
two local rays after cancellation through injective physical placement. -/
theorem unaryPauliRay_signed (s : System P (Bits n)) (h2 : ∀ p : P, p * p = 1)
    (i : Fin n) {A B : UnaryMatrix} (hA : UnaryPauliRay s i A) (hB : UnaryPauliRay s i B) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ SignedRelation ε A B := by
  obtain ⟨p, c, hc, hp⟩ := hA
  obtain ⟨q, d, hd, hq⟩ := hB
  let ε : ℂ := s.pairing q p
  have he2 : ε ^ 2 = 1 := by
    simpa only [ε, pow_two, Units.val_mul, Units.val_one] using
      congrArg Units.val (pairing_square s h2 q p)
  refine ⟨ε, (sq_eq_one_iff).mp he2, ?_⟩
  apply siteLinear_injective i
  change siteOperator i (A * B) = siteOperator i (ε • (B * A))
  rw [siteOperator_mul, siteOperator_complex_smul, siteOperator_mul, hp, hq]
  have he := congrArg Units.val ((mul_inv_eq_iff_eq_mul).mp (s.conjugation p q))
  change (s.representative p).val * (s.representative q).val =
    ((s.pairing q p : ℂ) • (1 : QubitMatrix n)) *
      (s.representative q).val * (s.representative p).val at he
  rw [smul_mul_assoc, one_mul, smul_mul_assoc] at he
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [he, smul_smul]
  congr 1
  dsimp [ε]
  ring

end
end AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyUnaryRays
