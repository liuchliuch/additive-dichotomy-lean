import AdditiveDichotomyRebuild.NativeClassTwoPauliFrame

/-! Projective preservation of the full standard Pauli system implies
normalization of the actual finite Pauli subgroup. Fourth powers recover
the discrete scalar phases, so no phase-normalizer assumption is needed. -/
namespace AdditiveDichotomyRebuild.NativeNormalClassTwoCliffordFrameNormalizer
open GateSemantics PauliNormalForm NativeExtraspecialOperatorBasis
  NativeCanonicalPauliFrame PauliSamplingCoordinates
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

theorem pauli_fourth (q : PauliSamplingCoordinates.Label n) :
    PauliSamplingCoordinates.pauli q ^ 4 = 1 := by
  have h : PauliSamplingCoordinates.pauli q ^ 2 = 1 := by simp [pow_two]
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h, one_pow]

theorem normalMatrix_fourth (c : ℂ) (hc : c ^ 4 = 1) (a b : Bits n) :
    normalMatrix c a b ^ 4 = 1 := by
  rw [normalMatrix_eq_scalar_pauli, smul_pow, pauli_fourth]
  simp only [div_pow, hc, pauliPhase_fourth, div_one, one_smul]

/-- Within the full projective Pauli image, the ordinary Pauli subgroup
is characterized by its actual fourth-power equation. -/
theorem pauli_mem_iff_projective_fourth (u : (QubitMatrix n)ˣ) :
    u ∈ pauliSubgroup n ↔
      project u ∈ projectivePauli (standardSystem n) ∧ u ^ 4 = 1 := by
  constructor
  · intro hu
    obtain ⟨c, a, b, hc, hm⟩ := (mem_pauliSubgroup_iff u).mp hu
    have hp : project u = project (standardRepresentative (⟨a⟩, ⟨b⟩)) := by
      apply (project_eq_iff _ _).mpr
      refine ⟨Units.mk0 c (fourthRoot_ne_zero hc), ?_⟩
      apply Units.ext
      simpa only [Units.val_mul, scalarHom_val, Units.val_mk0,
        smul_mul_assoc, one_mul, standardRepresentative_val, normalMatrix_smul, mul_one] using hm
    refine ⟨?_, ?_⟩
    · rw [hp]
      exact Subgroup.subset_closure ⟨(⟨a⟩, ⟨b⟩), rfl⟩
    · apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, hm] using normalMatrix_fourth c hc a b
  · rintro ⟨hp, hfour⟩
    change project u ∈ (projectivePauli (standardSystem n) : Set _) at hp
    rw [projectivePauli_eq_range] at hp
    obtain ⟨q, hq⟩ := hp
    obtain ⟨c, hc⟩ := (project_eq_iff _ _).mp hq.symm
    have hm : (u : QubitMatrix n) = normalMatrix (c : ℂ) q.1.bits q.2.bits := by
      simpa only [Units.val_mul, scalarHom_val, standardSystem, canonicalSystem,
        standardRepresentative_val, smul_mul_assoc, one_mul, normalMatrix_smul, mul_one] using
        congrArg (fun U : (QubitMatrix n)ˣ => (U : QubitMatrix n)) hc
    have he := congrArg (fun U : (QubitMatrix n)ˣ => (U : QubitMatrix n)) hfour
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at he
    rw [hm, normalMatrix_eq_scalar_pauli, smul_pow, pauli_fourth] at he
    have hs := congrArg (fun A : QubitMatrix n => A (zeroBits n) (zeroBits n)) he
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      div_pow, pauliPhase_fourth, div_one] at hs
    exact (mem_pauliSubgroup_iff u).mpr ⟨c, q.1.bits, q.2.bits, hs, hm⟩

/-- The discrete phase subgroup follows from fourth powers and actual
projective preservation; it is not an additional premise. -/
theorem actual_normalizer_of_projective (U : (QubitMatrix n)ˣ)
    (hU : project U ∈ Subgroup.normalizer (projectivePauli (standardSystem n) : Set _)) :
    U ∈ Subgroup.normalizer (pauliSubgroup n : Set (QubitMatrix n)ˣ) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro u
  rw [pauli_mem_iff_projective_fourth, pauli_mem_iff_projective_fourth,
    map_mul, map_mul, map_inv]
  have hp : u ^ 4 = 1 ↔ (U * u * U⁻¹) ^ 4 = 1 := by
    change u ^ 4 = 1 ↔ (MulAut.conj U u) ^ 4 = 1
    rw [← map_pow]
    exact (MulAut.conj U).map_eq_one_iff.symm
  exact and_congr (Subgroup.mem_normalizer_iff.mp hU (project u)) hp

theorem clifford_of_projective_normalizer (U : Matrix.unitaryGroup (Bits n) ℂ)
    (hU : project (Unitary.toUnits U) ∈
      Subgroup.normalizer (projectivePauli (standardSystem n) : Set _)) :
    IsCliffordUnitary U.val := by
  refine ⟨U.property, ?_⟩
  have he : toMatrixUnit U.val U.property = Unitary.toUnits U := by apply Units.ext; rfl
  rw [he]
  exact actual_normalizer_of_projective _ hU

end
end AdditiveDichotomyRebuild.NativeNormalClassTwoCliffordFrameNormalizer
