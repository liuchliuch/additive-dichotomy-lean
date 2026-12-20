import AdditiveDichotomyRebuild.NativeExtraspecialProjectiveCentralizer
import AdditiveDichotomyRebuild.NativePauliGeneratorFrame

/-! # Actual involution representatives of binary Heisenberg systems

For an actual nondegenerate binary commutator system, scalar squares are
proved from its derived full operator basis. Principal square roots then
normalize every representative to a unitary involution. Projective classes
and every literal commutator scalar are preserved. No symplectic basis or
Pauli frame is assumed or asserted by this module.
-/
namespace AdditiveDichotomyRebuild.NativeSymplecticPauliNormalization
open NativeExtraspecialOperatorBasis FiniteFormExtension
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A unitary scalar matrix has unit-modulus scalar, derived entrywise. -/
theorem scalar_unitary_norm (c : ℂ) (h : IsUnitaryMatrix (c • (1 : Mat ι))) : ‖c‖ = 1 := by
  have h' := h.1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_assoc,
    mul_smul_comm, smul_smul, one_mul] at h'
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hc := congrArg (fun A : Mat ι => A i i) h'
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hc
  have hn := congrArg norm hc
  simp only [norm_mul, norm_star, norm_one] at hn
  nlinarith [norm_nonneg c]

omit [Nonempty ι] in
theorem unitary_product {U V : Mat ι} (hU : IsUnitaryMatrix U) (hV : IsUnitaryMatrix V) :
    IsUnitaryMatrix (U * V) := by
  constructor
  · rw [Matrix.conjTranspose_mul]
    calc
      _ = V.conjTranspose * (U.conjTranspose * U) * V := by noncomm_ring
      _ = 1 := by rw [hU.1, mul_one, hV.1]
  · rw [Matrix.conjTranspose_mul]
    calc
      _ = U * (V * V.conjTranspose) * U.conjTranspose := by noncomm_ring
      _ = 1 := by rw [hV.2, mul_one, hU.2]

/-- An actual scalar square has a unit-modulus inverse square root. -/
theorem inverse_root_norm (c : ℂˣ) (hc : ‖(c : ℂ)‖ = 1) :
    ‖(((chosenRoot c)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  have h := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (chosenRoot_sq c)
  simp only [Units.val_pow_eq_pow_val, norm_pow, hc] at h
  have hr : ‖(chosenRoot c : ℂ)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp h
  simpa using congrArg Inv.inv hr

def normalizeSquare (U : MatUnit ι) (c : ℂˣ) : MatUnit ι :=
  scalarHom ((chosenRoot c)⁻¹) * U

omit [Nonempty ι] in
@[simp] theorem normalizeSquare_val (U : MatUnit ι) (c : ℂˣ) :
    (normalizeSquare U c : Mat ι) = (((chosenRoot c)⁻¹ : ℂˣ) : ℂ) • (U : Mat ι) := by
  change ((((chosenRoot c)⁻¹ : ℂˣ) : ℂ) • (1 : Mat ι)) * (U : Mat ι) = _
  rw [smul_mul_assoc, one_mul]

omit [Nonempty ι] in
theorem normalizeSquare_square (U : MatUnit ι) (c : ℂˣ)
    (hc : U * U = scalarHom c) : normalizeSquare U c * normalizeSquare U c = 1 := by
  have hcomm : U * scalarHom ((chosenRoot c)⁻¹) = scalarHom ((chosenRoot c)⁻¹) * U :=
    (FormConventionBridge.scalarMatrixUnit_commute _ _).symm
  have hr : (chosenRoot c)⁻¹ * (chosenRoot c)⁻¹ * c = 1 := by
    rw [← pow_two, inv_pow, chosenRoot_sq, inv_mul_cancel]
  unfold normalizeSquare
  calc
    _ = scalarHom ((chosenRoot c)⁻¹) * (U * scalarHom ((chosenRoot c)⁻¹)) * U := by simp only [mul_assoc]
    _ = (scalarHom ((chosenRoot c)⁻¹) * scalarHom ((chosenRoot c)⁻¹)) * (U * U) := by rw [hcomm]; simp only [mul_assoc]
    _ = 1 := by rw [hc, ← map_mul, ← map_mul, hr, map_one]

theorem normalizeSquare_unitary (U : MatUnit ι) (c : ℂˣ)
    (hU : IsUnitaryMatrix (U : Mat ι)) (hc : U * U = scalarHom c) :
    IsUnitaryMatrix (normalizeSquare U c : Mat ι) := by
  have hs : IsUnitaryMatrix ((c : ℂ) • (1 : Mat ι)) := by
    have h := congrArg (fun V : MatUnit ι => (V : Mat ι)) hc
    change (U : Mat ι) * (U : Mat ι) = (c : ℂ) • (1 : Mat ι) at h
    rw [← h]
    exact unitary_product hU hU
  rw [normalizeSquare_val]
  exact phase_unitary _ (inverse_root_norm c (scalar_unitary_norm c hs)) _ hU

@[simp] theorem normalizeSquare_projective (U : MatUnit ι) (c : ℂˣ) :
    project (normalizeSquare U c) = project U := by simp [normalizeSquare]

omit [Nonempty ι] in
/-- Scalar rescaling preserves the actual commutator equation. -/
theorem normalizeSquare_cross (U V : MatUnit ι) (c d β : ℂˣ)
    (h : (U : Mat ι) * (V : Mat ι) = (β : ℂ) • ((V : Mat ι) * (U : Mat ι))) :
    (normalizeSquare U c : Mat ι) * (normalizeSquare V d : Mat ι) =
      (β : ℂ) • ((normalizeSquare V d : Mat ι) * (normalizeSquare U c : Mat ι)) := by
  simp only [normalizeSquare_val, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [h, smul_smul]
  congr 1
  ring

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
variable (s : System P ι) (h2 : ∀ p : P, p * p = 1)

omit [Nonempty ι] in
include h2 in
theorem pairing_square (p g : P) : s.pairing p g * s.pairing p g = 1 := by
  have h := congrArg (fun q : P => s.pairing q g) (h2 p)
  simpa only [map_mul, MonoidHom.mul_apply, map_one, MonoidHom.one_apply] using h

/-- Spanning by the actual representatives turns their commutant into scalars. -/
theorem scalar_of_commutes_representatives (A : Mat ι)
    (hA : ∀ p, (s.representative p : Mat ι) * A = A * (s.representative p : Mat ι)) :
    ∃ c : ℂ, A = c • (1 : Mat ι) := by
  have hall (B : Mat ι) : B * A = A * B := by
    have hm : B ∈ Submodule.span ℂ (Set.range (fun p => (s.representative p : Mat ι))) := by
      rw [representatives_span]; trivial
    induction hm using Submodule.span_induction with
    | mem B h => obtain ⟨p, rfl⟩ := h; exact hA p
    | zero => simp
    | add B C _ _ hB hC => simp [add_mul, mul_add, hB, hC]
    | smul c B _ hB => simp [hB]
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single
    (M := A) (fun i j _ => hall (Matrix.single i j 1))
  refine ⟨c, ?_⟩
  rw [← hc]
  ext i j
  simp [Matrix.scalar, Matrix.diagonal_apply, Matrix.one_apply]

include h2 in
/-- Binary projective labels force scalar squares of actual representatives;
this property is derived rather than added as a representation hypothesis. -/
theorem representative_square_scalar (p : P) :
    ∃ c : ℂˣ, s.representative p * s.representative p = scalarHom c := by
  have hs (g : P) : s.representative g *
      (s.representative p * s.representative p) * (s.representative g)⁻¹ =
      s.representative p * s.representative p := by
    have h := s.conjugation g p
    have hc : s.representative p * scalarHom (s.pairing p g) =
        scalarHom (s.pairing p g) * s.representative p :=
      (FormConventionBridge.scalarMatrixUnit_commute _ _).symm
    calc
      _ = (s.representative g * s.representative p * (s.representative g)⁻¹) *
          (s.representative g * s.representative p * (s.representative g)⁻¹) := by group
      _ = (scalarHom (s.pairing p g) * scalarHom (s.pairing p g)) *
          (s.representative p * s.representative p) := by rw [h]; simp only [mul_assoc]; rw [← mul_assoc (s.representative p), hc]; simp only [mul_assoc]
      _ = _ := by rw [← map_mul, pairing_square s h2, map_one, one_mul]
  obtain ⟨c, hc⟩ := scalar_of_commutes_representatives s
    ((s.representative p : Mat ι) * (s.representative p : Mat ι)) (fun g => by
      have h := congrArg (fun U : MatUnit ι => (U : Mat ι)) ((mul_inv_eq_iff_eq_mul).mp (hs g))
      exact h)
  have hn : c ≠ 0 := by
    intro hz
    have hzero : ((s.representative p * s.representative p : MatUnit ι) : Mat ι) = 0 := by simpa only [hz, zero_smul, Units.val_mul] using hc
    exact Units.ne_zero _ hzero
  refine ⟨Units.mk0 c hn, ?_⟩
  apply Units.ext
  exact hc

include h2 in
/-- Every actual binary-system representative can be chosen unitary involutive,
without changing its projective class or any commutator scalar. -/
theorem exists_involution_representatives :
    ∃ R : P → Matrix.unitaryGroup ι ℂ,
      (∀ p, (R p).val * (R p).val = 1) ∧
      (∀ p, project (Unitary.toUnits (R p)) = project (s.representative p)) ∧
      (∀ g p, (R g).val * (R p).val =
        (s.pairing p g : ℂ) • ((R p).val * (R g).val)) := by
  choose c hc using representative_square_scalar s h2
  let R : P → Matrix.unitaryGroup ι ℂ := fun p =>
    ⟨(normalizeSquare (s.representative p) (c p) : Mat ι),
      normalizeSquare_unitary _ _ (s.unitary p) (hc p)⟩
  refine ⟨R, ?_, ?_, ?_⟩
  · intro p
    exact congrArg (fun U : MatUnit ι => (U : Mat ι)) (normalizeSquare_square _ _ (hc p))
  · intro p
    have he : Unitary.toUnits (R p) = normalizeSquare (s.representative p) (c p) := by
      apply Units.ext; rfl
    rw [he]
    exact normalizeSquare_projective _ _
  · intro g p
    apply normalizeSquare_cross
    have h := congrArg (fun U : MatUnit ι => (U : Mat ι))
      ((mul_inv_eq_iff_eq_mul).mp (s.conjugation g p))
    simpa only [Units.val_mul, scalarHom_val, smul_mul_assoc, one_mul] using h

end
end AdditiveDichotomyRebuild.NativeSymplecticPauliNormalization
