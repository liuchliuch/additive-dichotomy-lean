import AdditiveDichotomyRebuild.NativeExtraspecialPauliFrameProjective

/-! # Actual binary extraspecial systems have a standard physical Pauli frame

The system and exponent-two label law are the only source hypotheses. The
F₂ vector space, symplectic basis, normalized involutions, global unitary and
bijection of all projective labels are constructed by the proofs below.
-/
namespace AdditiveDichotomyRebuild.NativeExtraspecialPauliFrame
open NativeExtraspecialOperatorBasis NativeSymplecticPauliNormalization
  NativeExtraspecialPauliFrameBilinear NativeExtraspecialPauliFrameProjective
  FiniteBinarySymplecticBasis NativeCanonicalPauliFrame NativePauliGeneratorFrame
  GateSemantics PauliNormalForm Module
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P] {n : ℕ}

def projectiveConjugation (W : Matrix.unitaryGroup (Bits n) ℂ) :
    ProjectiveMatrixGroup (Bits n) →* ProjectiveMatrixGroup (Bits n) :=
  (MulAut.conj (project (Unitary.toUnits W))).toMonoidHom

@[simp] theorem projectiveConjugation_apply (W : Matrix.unitaryGroup (Bits n) ℂ)
    (q : ProjectiveMatrixGroup (Bits n)) :
    projectiveConjugation W q = project (Unitary.toUnits W) * q *
      (project (Unitary.toUnits W))⁻¹ := rfl

theorem project_unitary_conjugation (W U : Matrix.unitaryGroup (Bits n) ℂ)
    (V : (QubitMatrix n)ˣ)
    (h : U.val = W.val * (V : QubitMatrix n) * W.val.conjTranspose) :
    project (Unitary.toUnits U) = projectiveConjugation W (project V) := by
  change project (Unitary.toUnits U) =
    project (Unitary.toUnits W) * project V * (project (Unitary.toUnits W))⁻¹
  rw [← map_inv, ← map_mul, ← map_mul]
  apply congrArg project
  apply Units.ext
  exact h

/-- All actual representatives, not only selected generators, have one
standard physical frame. The label bijection is also a conclusion. -/
theorem extraspecial_projective_frame (s : System P (Bits n))
    (h2 : ∀ p : P, p * p = 1) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∃ e : P ≃ BinaryLabel n,
      ∀ p, project (s.representative p) =
        projectiveConjugation W (project (standardRepresentative (e p))) := by
  let : Fact (∀ p : P, p * p = 1) := ⟨h2⟩
  obtain ⟨b, hee, hff, hef, hfe⟩ := physical_symplectic_basis s
  obtain ⟨R, hRsq, hRproj, hRcross⟩ := exists_involution_representatives s h2
  let X : Fin n → Matrix.unitaryGroup (Bits n) ℂ := fun i => R (b (Sum.inl i)).toMul
  let Z : Fin n → Matrix.unitaryGroup (Bits n) ℂ := fun i => R (b (Sum.inr i)).toMul
  have hXX (i j) : (X i).val * (X j).val = (X j).val * (X i).val := by
    simpa only [hee, one_smul] using hRcross (b (Sum.inl i)).toMul (b (Sum.inl j)).toMul
  have hZZ (i j) : (Z i).val * (Z j).val = (Z j).val * (Z i).val := by
    simpa only [hff, one_smul] using hRcross (b (Sum.inr i)).toMul (b (Sum.inr j)).toMul
  have hXZ (i j) : (X i).val * (Z j).val =
      (if i = j then (-1 : ℂ) else 1) • ((Z j).val * (X i).val) := by
    simpa only [hfe, eq_comm] using hRcross (b (Sum.inl i)).toMul (b (Sum.inr j)).toMul
  obtain ⟨W, hW⟩ := generators_standard_frame X Z
    (fun i => hRsq _) (fun i => hRsq _) hXX hZZ hXZ
  let K : Subgroup (ProjectiveMatrixGroup (Bits n)) :=
    (projectivePauli (standardSystem n)).map (projectiveConjugation W)
  let H : Subgroup P := K.comap (labelProjective s)
  have hH : H = ⊤ := by
    apply subgroup_eq_top_of_basis b H
    intro j
    cases j with
    | inl i =>
      let q : BinaryLabel n := (⟨basisBits i⟩, 1)
      have hv : (X i).val = W.val * (standardRepresentative q : QubitMatrix n) * W.val.conjTranspose := by
        simpa only [standardRepresentative_val, q, mask_one_bits, normalMatrix_xPauli] using (hW i).1
      have hp := project_unitary_conjugation W (X i) (standardRepresentative q) hv
      change project (s.representative (b (Sum.inl i)).toMul) ∈ K
      refine ⟨project (standardRepresentative q), Subgroup.subset_closure ⟨q, rfl⟩, ?_⟩
      exact hp.symm.trans (hRproj _)
    | inr i =>
      let q : BinaryLabel n := (1, ⟨basisBits i⟩)
      have hv : (Z i).val = W.val * (standardRepresentative q : QubitMatrix n) * W.val.conjTranspose := by
        simpa only [standardRepresentative_val, q, mask_one_bits, normalMatrix_zPauli] using (hW i).2
      have hp := project_unitary_conjugation W (Z i) (standardRepresentative q) hv
      change project (s.representative (b (Sum.inr i)).toMul) ∈ K
      refine ⟨project (standardRepresentative q), Subgroup.subset_closure ⟨q, rfl⟩, ?_⟩
      exact hp.symm.trans (hRproj _)
  have hall (p : P) : ∃ q : BinaryLabel n,
      project (s.representative p) = projectiveConjugation W (project (standardRepresentative q)) := by
    have hp : p ∈ H := by rw [hH]; trivial
    obtain ⟨r, hr, he⟩ := hp
    rw [projectivePauli_eq_range] at hr
    obtain ⟨q, hq⟩ := hr
    refine ⟨q, ?_⟩
    rw [← hq] at he
    exact he.symm
  choose f hf using hall
  have hfinj : Function.Injective f := by
    intro p q hpq
    apply projective_representatives_injective s
    change project (s.representative p) = project (s.representative q)
    rw [hf, hf, hpq]
  have hcard : Fintype.card P = Fintype.card (BinaryLabel n) :=
    s.cardinality.trans (standardSystem n).cardinality.symm
  let e : P ≃ BinaryLabel n := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩)
  exact ⟨W, e, hf⟩

/-- The derived label identification respects the actual group law. -/
theorem extraspecial_projective_group_frame (s : System P (Bits n))
    (h2 : ∀ p : P, p * p = 1) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∃ e : P ≃* BinaryLabel n,
      ∀ p, project (s.representative p) =
        projectiveConjugation W (project (standardRepresentative (e p))) := by
  obtain ⟨W, e, he⟩ := extraspecial_projective_frame s h2
  have hm (p q : P) : e (p * q) = e p * e q := by
    apply projective_representatives_injective (standardSystem n)
    apply (MulAut.conj (project (Unitary.toUnits W))).injective
    change projectiveConjugation W (project (standardRepresentative (e (p * q)))) =
      projectiveConjugation W (project (standardRepresentative (e p * e q)))
    rw [← he, project_representative_mul s]
    have hs := project_representative_mul (standardSystem n) (e p) (e q)
    change project (standardRepresentative (e p * e q)) =
      project (standardRepresentative (e p)) * project (standardRepresentative (e q)) at hs
    rw [hs, map_mul, ← he, ← he]
  exact ⟨W, { e with map_mul' := hm }, he⟩

/-- Unit modulus follows from actual unitarity, with no phase assumption. -/
theorem phase_norm_of_unitary_equality {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A D : Mat ι) (hA : FiniteFormExtension.IsUnitaryMatrix A)
    (hD : FiniteFormExtension.IsUnitaryMatrix D) (c : ℂ) (hc : A = c • D) : ‖c‖ = 1 := by
  have hDt : FiniteFormExtension.IsUnitaryMatrix D.conjTranspose := by
    constructor
    · simpa using hD.2
    · simpa using hD.1
  have he : A * D.conjTranspose = c • (1 : Mat ι) := by
    rw [hc, smul_mul_assoc, hD.2]
  apply scalar_unitary_norm (ι := ι) c
  rw [← he]
  exact unitary_product hA hDt

/-- Complete literal matrix endpoint: every actual representative is a
unit phase times the same unitary conjugate of its standard physical Pauli. -/
theorem extraspecial_standard_frame (s : System P (Bits n))
    (h2 : ∀ p : P, p * p = 1) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∃ e : P ≃* BinaryLabel n,
      ∀ p, ∃ c : ℂ, ‖c‖ = 1 ∧
        (s.representative p : QubitMatrix n) =
          c • (W.val * normalMatrix 1 (e p).1.bits (e p).2.bits * W.val.conjTranspose) := by
  obtain ⟨W, e, he⟩ := extraspecial_projective_group_frame s h2
  refine ⟨W, e, fun p => ?_⟩
  let V : (QubitMatrix n)ˣ := Unitary.toUnits W * standardRepresentative (e p) * (Unitary.toUnits W)⁻¹
  have hp : project (s.representative p) = project V := by
    simpa only [V, projectiveConjugation_apply, map_mul, map_inv] using he p
  obtain ⟨c, hc⟩ := (project_eq_iff _ _).mp hp
  have hv : (V : QubitMatrix n) = W.val * normalMatrix 1 (e p).1.bits (e p).2.bits * W.val.conjTranspose := rfl
  have hm : (s.representative p : QubitMatrix n) = (c : ℂ) • (V : QubitMatrix n) := by
    simpa only [Units.val_mul, scalarHom_val, smul_mul_assoc, one_mul] using
      congrArg (fun U : (QubitMatrix n)ˣ => (U : QubitMatrix n)) hc
  have hV : FiniteFormExtension.IsUnitaryMatrix (V : QubitMatrix n) := by
    have hWt : FiniteFormExtension.IsUnitaryMatrix W.val.conjTranspose := by
      constructor
      · rw [Matrix.conjTranspose_conjTranspose]
        exact W.property.2
      · rw [Matrix.conjTranspose_conjTranspose]
        exact W.property.1
    exact unitary_product (unitary_product W.property (standard_unitary n (e p))) hWt
  refine ⟨c, phase_norm_of_unitary_equality _ _ (s.unitary p) hV c hm, ?_⟩
  rwa [hv] at hm

end
end AdditiveDichotomyRebuild.NativeExtraspecialPauliFrame
