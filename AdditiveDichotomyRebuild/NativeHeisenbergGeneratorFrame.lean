import AdditiveDichotomyRebuild.NativeCanonicalPauliFrame

/-! # Canonical X and Z systems have an actual standard physical frame

The input X and Z are literal commuting involution representations of the
binary masks, with the canonical cross commutation equation. Their products
satisfy the full Heisenberg equations internally, and the standard frame is
then constructed rather than supplied.
-/

namespace AdditiveDichotomyRebuild.NativeHeisenbergGeneratorFrame

open GateSemantics PauliNormalForm NativeExtraspecialOperatorBasis
  NativeCanonicalPauliFrame
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- Two actual commuting involution systems and their binary cross relation. -/
structure CanonicalXZ (n : ℕ) where
  X : BinaryMask n →* (QubitMatrix n)ˣ
  Z : BinaryMask n →* (QubitMatrix n)ˣ
  unitary_X : ∀ a, FiniteFormExtension.IsUnitaryMatrix (X a : QubitMatrix n)
  unitary_Z : ∀ b, FiniteFormExtension.IsUnitaryMatrix (Z b : QubitMatrix n)
  cross : ∀ b a, Z b * X a = scalarHom (characterUnit b.bits a.bits) * X a * Z b

variable (s : CanonicalXZ n)

def representative (p : BinaryLabel n) : (QubitMatrix n)ˣ := s.X p.1 * s.Z p.2

theorem representative_unitary (p : BinaryLabel n) :
    FiniteFormExtension.IsUnitaryMatrix (representative s p : QubitMatrix n) := by
  have hx := s.unitary_X p.1
  have hz := s.unitary_Z p.2
  change FiniteFormExtension.IsUnitaryMatrix
    ((s.X p.1 : QubitMatrix n) * (s.Z p.2 : QubitMatrix n))
  constructor
  · rw [Matrix.conjTranspose_mul]
    calc
      _ = (s.Z p.2 : QubitMatrix n).conjTranspose *
          ((s.X p.1 : QubitMatrix n).conjTranspose * (s.X p.1 : QubitMatrix n)) *
          (s.Z p.2 : QubitMatrix n) := by noncomm_ring
      _ = 1 := by rw [hx.1, mul_one, hz.1]
  · rw [Matrix.conjTranspose_mul]
    calc
      _ = (s.X p.1 : QubitMatrix n) *
          ((s.Z p.2 : QubitMatrix n) * (s.Z p.2 : QubitMatrix n).conjTranspose) *
          (s.X p.1 : QubitMatrix n).conjTranspose := by noncomm_ring
      _ = 1 := by rw [hz.2, mul_one, hx.2]

theorem representative_products : CanonicalProducts (representative s) := by
  intro p q
  change (s.X p.1 * s.Z p.2) * (s.X q.1 * s.Z q.2) =
    scalarHom (characterUnit p.2.bits q.1.bits) * (s.X (p.1 * q.1) * s.Z (p.2 * q.2))
  rw [map_mul, map_mul]
  calc
    _ = s.X p.1 * (s.Z p.2 * s.X q.1) * s.Z q.2 := by simp only [mul_assoc]
    _ = s.X p.1 * (scalarHom (characterUnit p.2.bits q.1.bits) * s.X q.1 * s.Z p.2) * s.Z q.2 := by rw [s.cross]
    _ = scalarHom (characterUnit p.2.bits q.1.bits) *
        (s.X p.1 * s.X q.1 * (s.Z p.2 * s.Z q.2)) := by
      have hc : s.X p.1 * scalarHom (characterUnit p.2.bits q.1.bits) =
          scalarHom (characterUnit p.2.bits q.1.bits) * s.X p.1 :=
        (FormConventionBridge.scalarMatrixUnit_commute _ _).symm
      simp only [← mul_assoc]
      rw [hc]

/-- The global Stone--von Neumann frame, directly for the two actual systems. -/
theorem standard_frame :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∀ a b : Bits n,
      ((s.X ⟨a⟩ : QubitMatrix n) * (s.Z ⟨b⟩ : QubitMatrix n)) =
        W.val * normalMatrix 1 a b * W.val.conjTranspose :=
  canonical_standard_frame (representative s) (representative_unitary s)
    (representative_products s)

/-- The same derived unitary simultaneously conjugates every canonical
single-wire generator. No common eigenbasis is required as input. -/
theorem standard_generator_frame :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∀ i : Fin n,
      (s.X ⟨basisBits i⟩ : QubitMatrix n) = W.val * xPauli i * W.val.conjTranspose ∧
      (s.Z ⟨basisBits i⟩ : QubitMatrix n) = W.val * zPauli i * W.val.conjTranspose := by
  obtain ⟨W, hW⟩ := canonical_XZ_frame (representative s) (representative_unitary s)
    (representative_products s)
  refine ⟨W, fun i => ?_⟩
  simpa [representative] using hW i


/-- Projective form of the frame in the existing Hermitian tensor-Pauli
convention. The phase and its unit modulus are also derived. -/
theorem standard_projective_pauli_frame :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∀ a b : Bits n, ∃ c : ℂ,
      ‖c‖ = 1 ∧
      ((s.X ⟨a⟩ : QubitMatrix n) * (s.Z ⟨b⟩ : QubitMatrix n)) =
        c • (W.val * PauliSamplingCoordinates.pauli (PauliSamplingCoordinates.maskLabel a b) *
          W.val.conjTranspose) := by
  obtain ⟨W, hW⟩ := standard_frame s
  refine ⟨W, fun a b => ⟨1 / PauliSamplingCoordinates.pauliPhase
    (PauliSamplingCoordinates.maskLabel a b), ?_, ?_⟩⟩
  · have h := congrArg norm (PauliSamplingCoordinates.pauliPhase_fourth
      (PauliSamplingCoordinates.maskLabel a b))
    simp only [norm_pow, norm_one] at h
    have hn : ‖PauliSamplingCoordinates.pauliPhase
        (PauliSamplingCoordinates.maskLabel a b)‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (4 : ℕ) ≠ 0)).mp h
    simp [hn]
  · rw [hW, PauliSamplingCoordinates.normalMatrix_eq_scalar_pauli,
      mul_smul_comm, smul_mul_assoc]

/-- A version stated entirely in terms of actual unitary representations
of the binary masks. The only cross-system assumption is the literal
canonical matrix anticommutation equation. -/
theorem unitary_systems_standard_frame
    (X Z : BinaryMask n →* Matrix.unitaryGroup (Bits n) ℂ)
    (hcross : ∀ b a, (Z b).val * (X a).val =
      character b.bits a.bits • ((X a).val * (Z b).val)) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∀ a b : Bits n,
      (X ⟨a⟩).val * (Z ⟨b⟩).val =
        W.val * normalMatrix 1 a b * W.val.conjTranspose := by
  let t : CanonicalXZ n := {
    X := Unitary.toUnits.comp X
    Z := Unitary.toUnits.comp Z
    unitary_X := fun a => (X a).property
    unitary_Z := fun b => (Z b).property
    cross := by
      intro b a
      apply Units.ext
      change (Z b).val * (X a).val =
        ((character b.bits a.bits) • (1 : QubitMatrix n)) * (X a).val * (Z b).val
      simpa only [smul_mul_assoc, one_mul] using hcross b a }
  exact standard_frame t

end
end AdditiveDichotomyRebuild.NativeHeisenbergGeneratorFrame
