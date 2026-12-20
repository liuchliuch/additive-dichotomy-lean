import AdditiveDichotomyRebuild.NativeParityPrimeCore
import AdditiveDichotomyRebuild.NativeExtraspecialPauliFrameBilinear
import CFSG.ClassicalGroups.Alternating.Generation

/-! Recognition of the original Pauli action when a nonzero transvection
is present. The scalar commutator form is preserved by the original
unitaries, and CFSG supplies generation of its full symplectic group. -/
namespace AdditiveDichotomyRebuild.NativeParityPrimeCore

open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace
open CFSG.ClassicalGroups.Alternating CFSG.LocalAnalysis.ComponentInitial
open scoped commutatorElement
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem scalar_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂˣ) (U : MatUnit ι) : Commute (scalarHom c) U :=
  FormConventionBridge.scalarMatrixUnit_commute c U

theorem commutator_scalar_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : MatUnit ι) (c d : ℂˣ) :
    ⁅scalarHom c * U, scalarHom d * V⁆ = ⁅U,V⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,
      (scalar_commute c (scalarHom d * V)).commutator_eq, mul_one,
      commutatorElement_mul_right_eq_mul_conj, (scalar_commute d U).symm.commutator_eq,
      one_mul, (scalar_commute d ⁅U,V⁆).eq, mul_inv_cancel_right,
      (scalar_commute c ⁅U,V⁆).eq, mul_inv_cancel_right]

variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Conjugation by the original lift preserves the scalar commutator,
including when its projective label representatives acquire phases. -/
theorem pairing_preserved_of_realizesAction (s : System P ι) (U : MatUnit ι)
    (σ : MulAut P) (hσ : RealizesAction s U σ) (p q : P) :
    s.pairing (σ p) (σ q) = s.pairing p q := by
  obtain ⟨a, ha⟩ := (project_eq_iff _ _).mp (hσ p)
  obtain ⟨b, hb⟩ := (project_eq_iff _ _).mp (hσ q)
  have hc (x y : P) : ⁅s.representative y,s.representative x⁆ = scalarHom (s.pairing x y) := by
    rw [commutatorElement_def, s.conjugation, mul_inv_cancel_right]
  apply scalarHom_injective (ι := ι)
  calc
    scalarHom (s.pairing (σ p) (σ q)) = ⁅s.representative (σ q),s.representative (σ p)⁆ :=
      (hc _ _).symm
    _ = ⁅U * s.representative q * U⁻¹,U * s.representative p * U⁻¹⁆ := by
      rw [ha, hb, commutator_scalar_mul]
    _ = U * ⁅s.representative q,s.representative p⁆ * U⁻¹ := (conjugate_commutatorElement _ _ _).symm
    _ = scalarHom (s.pairing p q) := by
      rw [hc, (scalar_commute _ U).symm.eq, mul_inv_cancel_right]

variable [Fact (∀ p : P, p * p = 1)]

/-- The action on multiplicative labels as an invertible map of the actual
binary vector space of labels. -/
def labelLinearAction : MulAut P →* LinearMap.GeneralLinearGroup (ZMod 2) (Additive P) where
  toFun σ := LinearMap.GeneralLinearGroup.ofLinearEquiv
    { toLinearMap := binaryAction σ
      invFun := binaryAction σ.symm
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  map_one' := Units.ext (LinearMap.ext fun _ => rfl)
  map_mul' _ _ := Units.ext (LinearMap.ext fun _ => rfl)

omit [Fintype P] [DecidableEq P] in
@[simp] theorem labelLinearAction_apply (σ : MulAut P) (x : Additive P) :
    ((labelLinearAction σ : LinearMap.GeneralLinearGroup _ _) : Additive P →ₗ[ZMod 2] Additive P) x =
      Additive.ofMul (σ x.toMul) := rfl

private theorem labelLinearAction_mem (s : System P ι) (U : MatUnit ι)
    (σ : MulAut P) (hσ : RealizesAction s U σ) :
    labelLinearAction σ ∈ bilinIsometryGroup (form s) := by
  rw [mem_bilinIsometryGroup]
  intro p q
  change binaryValue s (σ p.toMul) (σ q.toMul) = binaryValue s p.toMul q.toMul
  simp only [binaryValue, pairing_preserved_of_realizesAction s U σ hσ]

section Recognition

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
variable {B : LinearMap.BilinForm (ZMod 2) V}

/-- A subgroup acting transitively on nonzero vectors contains the full
symplectic group as soon as it contains one nontrivial transvection. -/
theorem bilinIsometryGroup_eq_of_transitive_of_transvection
    (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (K : Subgroup (LinearMap.GeneralLinearGroup (ZMod 2) V))
    (hK : K ≤ bilinIsometryGroup B) (u : V)
    (htrans : ∀ v : V, v ≠ 0 → ∃ g ∈ K, (g : V →ₗ[ZMod 2] V) u = v)
    (htu : symplecticTransvection B hB u 1 ∈ K) : K = bilinIsometryGroup B := by
  apply le_antisymm hK
  rw [alternating_transvection_generation hB hnd, Subgroup.closure_le]
  rintro _ ⟨v, c, rfl⟩
  have hc := (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c
  rcases hc with rfl | rfl
  · rw [symplecticTransvection_zero]
    exact K.one_mem
  · by_cases hv : v = 0
    · subst v
      rw [show symplecticTransvection B hB 0 1 = 1 by
        apply Units.ext
        ext x
        rw [symplecticTransvection_apply, smul_zero, add_zero]
        rfl]
      exact K.one_mem
    obtain ⟨g, hg, hgu⟩ := htrans v hv
    have he : g * symplecticTransvection B hB u 1 * g⁻¹ = symplecticTransvection B hB v 1 := by
      apply Units.ext
      ext x
      change (g : V →ₗ[ZMod 2] V) ((symplecticTransvection B hB u 1 : V →ₗ[ZMod 2] V)
        (((g⁻¹ : LinearMap.GeneralLinearGroup _ _) : V →ₗ[ZMod 2] V) x)) = _
      rw [symplecticTransvection_apply, symplecticTransvection_apply, map_add, map_smul, hgu]
      rw [CFSG.LinearGroups.generalLinearGroup_apply_inv_apply]
      have h := (mem_bilinIsometryGroup.mp (hK hg))
        (((g⁻¹ : LinearMap.GeneralLinearGroup _ _) : V →ₗ[ZMod 2] V) x) u
      rw [CFSG.LinearGroups.generalLinearGroup_apply_inv_apply, hgu] at h
      rw [h]
    exact he ▸ K.mul_mem (K.mul_mem hg htu) (K.inv_mem hg)

end Recognition

open GateSemantics NativeParityTranspositionTrace

variable [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {e : Bit}
variable (s : System P (parityLabels (d+1) e))
  (L : Subgroup (SectorUnitary d e))
  (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
    Subgroup.normalizer ((labelProjective s).range : Set _))

/-- The actual original Pauli quotient acts linearly over the binary field. -/
def linearPauliAction : L →* LinearMap.GeneralLinearGroup (ZMod 2) (Additive P) :=
  labelLinearAction.comp (pauliAction s L hN)

omit [FiniteDimensional (ZMod 2) (Additive P)] in
theorem linearPauliAction_range_le :
    (linearPauliAction s L hN).range ≤ bilinIsometryGroup (form s) := by
  rintro _ ⟨g, rfl⟩
  change labelLinearAction (pauliAction s L hN g) ∈ _
  rw [pauliAction_apply]
  exact labelLinearAction_mem s _ _ (labelActionOfNormalizer_realizes s _ (hN g))

/-- The transvection and transitivity are properties of the original
quotient image. Their consequence is its full symplectic realization. -/
theorem linearPauliAction_range_eq_symplectic (u : Additive P)
    (htrans : ∀ v : Additive P, v ≠ 0 → ∃ g : L,
      binaryAction (pauliAction s L hN g) u = v)
    (ht : symplecticTransvection (form s) (form_alternating s) u 1 ∈
      (linearPauliAction s L hN).range) :
    (linearPauliAction s L hN).range = bilinIsometryGroup (form s) := by
  apply bilinIsometryGroup_eq_of_transitive_of_transvection
    (form_alternating s) (form_nondegenerate s) _ (linearPauliAction_range_le s L hN) u _ ht
  intro v hv
  obtain ⟨g,hg⟩ := htrans v hv
  exact ⟨linearPauliAction s L hN g, ⟨g,rfl⟩, hg⟩

end
end AdditiveDichotomyRebuild.NativeParityPrimeCore
