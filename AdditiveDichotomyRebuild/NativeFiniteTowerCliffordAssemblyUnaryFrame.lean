import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyUnaryRays

/-! # One unary frame from actual local Pauli rays and physical permutations

The actual local operator basis supplies normalized Hermitian involutions
spanning every unary matrix. A noncommuting pair is selected internally;
the concrete Bloch-axis construction supplies a frame. Actual physical
permutation normalization makes the same frame work at every port.
-/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyUnaryFrame
open GateSemantics NativeExtraspecialOperatorBasis NativeSymplecticPauliNormalization
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeFiniteTowerCliffordAssemblyBlockIntersections
open NativeFiniteTowerCliffordAssemblyPauliInclusion
open NativeFiniteTowerCliffordAssemblyUnaryRays
open OneSitePauliAlgebra (Hermitian pauliX pauliZ)
open GlobalCommonDiagonal LocalAdjointProductRigidity AxisLineNormalization
open LocalPauliLineClassification CommonUnaryFrame
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P] {n : ℕ}

/-- Each actual local representative is a nonzero scalar times an actual
normalized unary Pauli. Scalar-square roots are constructed internally. -/
theorem local_representative_normalized (s : System P (Bits n))
    (h2 : ∀ p : P, p * p = 1) (i : Fin n) (p : P)
    (hp : (s.representative p : QubitMatrix n) ∈ localSpace ({i} : Set (Fin n))) :
    ∃ A : UnaryMatrix, NormalizedUnaryPauliRay s i A ∧
      ∃ c : ℂ, c ≠ 0 ∧ (s.representative p : QubitMatrix n) = c • siteOperator i A := by
  obtain ⟨R, hR2, hRp, _⟩ := exists_involution_representatives s h2
  obtain ⟨z, hz⟩ := (project_eq_iff _ _).mp (hRp p)
  have hv : (R p).val = (z : ℂ) • (s.representative p : QubitMatrix n) := by
    have he := congrArg Units.val hz
    change (R p).val = ((z : ℂ) • (1 : QubitMatrix n)) * (s.representative p).val at he
    simpa only [smul_mul_assoc, one_mul] using he
  have hloc : (R p).val ∈ localSpace ({i} : Set (Fin n)) := by
    rw [hv]
    exact Submodule.smul_mem _ _ hp
  rw [localSpace_singleton_eq_range] at hloc
  obtain ⟨A, hA⟩ := hloc
  change siteOperator i A = (R p).val at hA
  have hsq : A * A = 1 := by
    apply siteLinear_injective i
    change siteOperator i (A * A) = siteOperator i 1
    rw [siteOperator_mul, hA, siteOperator_one, hR2]
  have hrH : (R p).val.conjTranspose = (R p).val := by
    have hu : (R p).val.conjTranspose * (R p).val = 1 := (R p).property.1
    calc
      _ = (R p).val.conjTranspose * ((R p).val * (R p).val) := by rw [hR2, mul_one]
      _ = ((R p).val.conjTranspose * (R p).val) * (R p).val := by rw [mul_assoc]
      _ = _ := by rw [hu, one_mul]
  have hAH : Hermitian A := by
    apply siteLinear_injective i
    change siteOperator i A.conjTranspose = siteOperator i A
    rw [siteOperator_conjTranspose, hA, hrH]
  refine ⟨A, ⟨hAH, hsq, p, z, z.ne_zero, hA.trans hv⟩,
    (z : ℂ)⁻¹, inv_ne_zero z.ne_zero, ?_⟩
  rw [hA, hv, smul_smul, inv_mul_cancel₀ z.ne_zero, one_smul]

/-- Coordinate local Pauli rays span all unary matrices after actual
Hermitian involution normalization; no local basis is an input. -/
theorem normalizedUnaryPauli_span (s : System P (Bits n))
    (h2 : ∀ p : P, p * p = 1) (i : Fin n)
    (hcoord : IsCoordinate (operatorBasis s) (localSpace ({i} : Set (Fin n)))) :
    Submodule.span ℂ {A : UnaryMatrix | NormalizedUnaryPauliRay s i A} = ⊤ := by
  let N := Submodule.span ℂ {A : UnaryMatrix | NormalizedUnaryPauliRay s i A}
  have hlocal : localSpace ({i} : Set (Fin n)) =
      Submodule.span ℂ ((fun p => (s.representative p : QubitMatrix n)) ''
        localPauliLabels s {i}) := by
    simpa only [coordinateSpace, operatorBasis_apply, localPauliLabels] using
      coordinateSpace_labels_eq (operatorBasis s) _ hcoord
  have hle : localSpace ({i} : Set (Fin n)) ≤ N.map (siteComplexLinear i) := by
    rw [hlocal]
    apply Submodule.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨A, hA, c, _hc, he⟩ := local_representative_normalized s h2 i p hp
    change (s.representative p : QubitMatrix n) ∈ N.map (siteComplexLinear i)
    rw [he]
    exact Submodule.smul_mem _ c ⟨A, Submodule.subset_span hA, rfl⟩
  apply top_unique
  intro A _
  have hA : siteOperator i A ∈ localSpace ({i} : Set (Fin n)) := by
    rw [localSpace_singleton_eq_range]
    exact ⟨A, rfl⟩
  obtain ⟨B, hB, he⟩ := hle hA
  have he' : B = A := siteComplexLinear_injective i he
  change B ∈ Submodule.span ℂ {A : UnaryMatrix | NormalizedUnaryPauliRay s i A} at hB
  simpa only [he'] using hB

theorem commuting_of_mem_span {S : Set UnaryMatrix}
    (hS : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    {A B : UnaryMatrix} (hA : A ∈ Submodule.span ℂ S) (hB : B ∈ Submodule.span ℂ S) :
    A * B = B * A := by
  have hleft {C : UnaryMatrix} (hC : C ∈ S) : A * C = C * A := by
    induction hA using Submodule.span_induction with
    | mem A hA => exact hS A hA C hC
    | zero => simp
    | add A B _ _ hA hB => simp only [add_mul, mul_add, hA, hB]
    | smul c A _ hA => simp only [smul_mul_assoc, mul_smul_comm, hA]
  induction hB using Submodule.span_induction with
  | mem B hB => exact hleft hB
  | zero => simp
  | add B C _ _ hB hC => simp only [add_mul, mul_add, hB, hC]
  | smul c B _ hB => simp only [smul_mul_assoc, mul_smul_comm, hB]

/-- A genuine noncommuting reference pair is extracted from the full
actual unary span, rather than supplied by the caller. -/
theorem exists_noncommuting_normalized_unary (s : System P (Bits n))
    (h2 : ∀ p : P, p * p = 1) (i : Fin n)
    (hcoord : IsCoordinate (operatorBasis s) (localSpace ({i} : Set (Fin n)))) :
    ∃ A B : UnaryMatrix, NormalizedUnaryPauliRay s i A ∧ NormalizedUnaryPauliRay s i B ∧
      A * B ≠ B * A := by
  classical
  by_contra h
  push Not at h
  have hs := normalizedUnaryPauli_span s h2 i hcoord
  have hx : pauliX ∈ Submodule.span ℂ {A : UnaryMatrix | NormalizedUnaryPauliRay s i A} := by
    rw [hs]
    trivial
  have hz : pauliZ ∈ Submodule.span ℂ {A : UnaryMatrix | NormalizedUnaryPauliRay s i A} := by
    rw [hs]
    trivial
  have he : pauliX * pauliZ = pauliZ * pauliX :=
    commuting_of_mem_span (S := {A : UnaryMatrix | NormalizedUnaryPauliRay s i A})
      (fun A hA B hB => h A B hA hB) hx hz
  have he01 := congrArg (fun M : UnaryMatrix => M 0 1) he
  norm_num [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at he01

/-- The common frame is constructed from the actual local rays and then
transported to every physical port by actual permutation normalization. -/
theorem exists_common_unary_pauli_frame (s : System P (Bits n))
    (h2 : ∀ p : P, p * p = 1) (i : Fin n)
    (hcoord : IsCoordinate (operatorBasis s) (localSpace ({i} : Set (Fin n))))
    (hperm : ∀ σ : Equiv.Perm (Fin n), project (ProjectiveTower.physicalPermutationHom n σ) ∈
      Subgroup.normalizer (projectivePauli s : Set _)) :
    ∃ V : UnaryFrame, ∀ j : Fin n, ∀ A : UnaryMatrix, NormalizedUnaryPauliRay s j A →
      ∃ l : LineLabel, ∃ c : ℝ, unaryConj V A = (c : ℂ) • standardLineGenerator l := by
  obtain ⟨A, B, hA, hB, hnc⟩ := exists_noncommuting_normalized_unary s h2 i hcoord
  obtain ⟨ε, hε, hAB⟩ := unaryPauliRay_signed s h2 i hA.2.2 hB.2.2
  obtain ⟨u, v, c, d, hu, hv, huv, hc, hd, hAu, hBv⟩ :=
    noncommuting_signed_pair_yields_axes hA.1 hB.1 hnc ε hε hAB
  obtain ⟨V, hVu, hVv⟩ := exists_coordinate_pair_frame hu hv huv
  refine ⟨V, fun j M hM => ?_⟩
  have hMi := (normalizedUnaryPauliRay_sites_iff s hperm j i M).mp hM
  obtain ⟨ε', hε', hAM⟩ := unaryPauliRay_signed s h2 i hA.2.2 hMi.2.2
  obtain ⟨δ', hδ', hBM⟩ := unaryPauliRay_signed s h2 i hB.2.2 hMi.2.2
  rw [hAu] at hAM
  rw [hBv] at hBM
  obtain ⟨l, hl⟩ := uniform_signed_family_in_one_line (fun _ : Unit => M) (fun _ => hM.1)
    hu hv huv ε' δ' hε' hδ'
    (fun _ => signedRelation_of_real_smul c hc hAM)
    (fun _ => signedRelation_of_real_smul d hd hBM)
  obtain ⟨r, hr⟩ := hl ()
  exact ⟨l, r, by rw [hr, unaryConj_smul, unaryConj_lineGenerator hVu hVv]⟩

theorem unary_of_unaryConj (V : UnaryFrame) {A B : UnaryMatrix}
    (h : unaryConj V A = B) : A = V.matrix * B * V.matrix.conjTranspose := by
  rw [← h]
  change A = V.matrix * (V.matrix.conjTranspose * A * V.matrix) * V.matrix.conjTranspose
  symm
  calc
    _ = (V.matrix * V.matrix.conjTranspose) * A *
        (V.matrix * V.matrix.conjTranspose) := by noncomm_ring
    _ = A := by rw [V.unitary.2]; simp

/-- Both standard unary generators in the same constructed frame are
actual intrinsic Pauli rays at every physical port. -/
theorem exists_common_unary_generator_frame (s : System P (Bits n))
    (h2 : ∀ p : P, p * p = 1) (i : Fin n)
    (hcoord : IsCoordinate (operatorBasis s) (localSpace ({i} : Set (Fin n))))
    (hperm : ∀ σ : Equiv.Perm (Fin n), project (ProjectiveTower.physicalPermutationHom n σ) ∈
      Subgroup.normalizer (projectivePauli s : Set _)) :
    ∃ V : UnaryFrame, ∀ j : Fin n,
      UnaryPauliRay s j (V.matrix * pauliZ * V.matrix.conjTranspose) ∧
      UnaryPauliRay s j (V.matrix * pauliX * V.matrix.conjTranspose) := by
  obtain ⟨A, B, hA, hB, hnc⟩ := exists_noncommuting_normalized_unary s h2 i hcoord
  obtain ⟨ε, hε, hAB⟩ := unaryPauliRay_signed s h2 i hA.2.2 hB.2.2
  obtain ⟨u, v, c, d, hu, hv, huv, hc, hd, hAu, hBv⟩ :=
    noncommuting_signed_pair_yields_axes hA.1 hB.1 hnc ε hε hAB
  obtain ⟨V, hVu, hVv⟩ := exists_coordinate_pair_frame hu hv huv
  have hru : UnaryPauliRay s i (OneSitePauliAlgebra.axis u) := by
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    have h := unaryPauliRay_smul s i hA.2.2 (c : ℂ)⁻¹ (inv_ne_zero hc')
    simpa only [hAu, smul_smul, inv_mul_cancel₀ hc', one_smul] using h
  have hrv : UnaryPauliRay s i (OneSitePauliAlgebra.axis v) := by
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    have h := unaryPauliRay_smul s i hB.2.2 (d : ℂ)⁻¹ (inv_ne_zero hd')
    simpa only [hBv, smul_smul, inv_mul_cancel₀ hd', one_smul] using h
  rw [unary_of_unaryConj V hVu] at hru
  rw [unary_of_unaryConj V hVv] at hrv
  exact ⟨V, fun j => ⟨(unaryPauliRay_sites_iff s hperm i j _).mp hru,
    (unaryPauliRay_sites_iff s hperm i j _).mp hrv⟩⟩

/-- Source block systems and their actual projective inclusion supply the
common unary generator frame, with all local-coordinate obligations internal. -/
theorem common_unary_generator_frame_of_block_inclusion {k : ℕ}
    (s : System P (Bits n)) (h2 : ∀ p : P, p * p = 1)
    (Qb : {J : Finset (Fin n) // J.card = k} → Type*)
    [∀ J, CommGroup (Qb J)] [∀ J, Fintype (Qb J)] [∀ J, DecidableEq (Qb J)]
    (t : (J : {J : Finset (Fin n) // J.card = k}) → System (Qb J) (Bits J.val.card))
    (hinclusion : ∀ J q,
      project (placedUnit (supportPlacement J.val) ((t J).representative q)) ∈ projectivePauli s)
    (hkpos : 0 < k) (hk : k < n)
    (hperm : ∀ σ : Equiv.Perm (Fin n), project (ProjectiveTower.physicalPermutationHom n σ) ∈
      Subgroup.normalizer (projectivePauli s : Set _)) :
    ∃ V : UnaryFrame, ∀ j : Fin n,
      UnaryPauliRay s j (V.matrix * pauliZ * V.matrix.conjTranspose) ∧
      UnaryPauliRay s j (V.matrix * pauliX * V.matrix.conjTranspose) := by
  let i : Fin n := ⟨0, lt_trans hkpos hk⟩
  exact exists_common_unary_generator_frame s h2 i
    (singleton_coordinate_of_blocks (operatorBasis s) hkpos hk
      (all_blocks_coordinate s Qb t hinclusion) i) hperm

end
end AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyUnaryFrame
