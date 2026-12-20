import AdditiveDichotomyRebuild.NativePauliNormalizerTrace
import CFSG.LieType.Universal.Unitary.Basic
import Mathlib.FieldTheory.Finiteness

/-! The squared Hilbert trace of a canonical Clifford representative is
the cardinality of its actual fixed natural module. The sign of the total
Weil character is a separate issue. -/
namespace AdditiveDichotomyRebuild.NativeCanonicalWeilTrace

open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace CFSG.LieType.Universal.Unitary
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A projective representative commuting with a matrix of nonzero trace
already commutes exactly. -/
theorem commute_of_projective_commute (U D : MatUnit ι)
    (h : Commute (project U) (project D))
    (hD : Matrix.trace (D : Mat ι) ≠ 0) : Commute U D := by
  have heq : project (U*D*U⁻¹) = project D := by
    rw [map_mul, map_mul, map_inv, h.eq, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨c,hc⟩ := (project_eq_iff _ _).mp heq
  have hmat : conjugateLinear U (D : Mat ι) = (c : ℂ) • (D : Mat ι) := by
    simpa only [conjugateLinear_apply, Units.val_mul, scalarHom_val, smul_mul_assoc, one_mul]
      using congrArg (fun V : MatUnit ι => (V : Mat ι)) hc
  have hc1 : (c : ℂ) = 1 := by
    by_contra hc1
    exact hD (trace_zero_of_scalar_conjugation U (D : Mat ι) c hc1 hmat)
  have hc' : c = 1 := Units.ext hc1
  rw [hc', map_one, one_mul] at hc
  exact (mul_inv_eq_iff_eq_mul).mp hc

variable {F : Type*} [Field F] {n : ℕ}

abbrev Labels (F : Type*) (n : ℕ) := Multiplicative (Fin n → F)

/-- Read a linear natural-module automorphism as a Pauli label automorphism. -/
def linearLabelAction (A : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    Labels F n ≃* Labels F n where
  toFun p := Multiplicative.ofAdd (A p.toAdd)
  invFun p := Multiplicative.ofAdd (A.symm p.toAdd)
  left_inv p := congrArg Multiplicative.ofAdd (A.symm_apply_apply p.toAdd)
  right_inv p := congrArg Multiplicative.ofAdd (A.apply_symm_apply p.toAdd)
  map_mul' p q := congrArg Multiplicative.ofAdd (map_add A p.toAdd q.toAdd)

@[simp] theorem linearLabelAction_toAdd (A : (Fin n → F) ≃ₗ[F] (Fin n → F)) (p : Labels F n) :
    (linearLabelAction A p).toAdd = A p.toAdd := rfl

def scalarLinearAction (ω : Fˣ) : (Fin n → F) ≃ₗ[F] (Fin n → F) where
  toFun x := (ω : F) • x
  invFun x := (↑ω⁻¹ : F) • x
  left_inv x := by
    change (↑ω⁻¹ : F) • ((ω : F) • x) = x
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  right_inv x := by
    change (ω : F) • ((↑ω⁻¹ : F) • x) = x
    rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  map_add' x y := smul_add _ _ _
  map_smul' a x := smul_comm _ _ _

theorem scalarLabel_fixedFree (ω : Fˣ) (hω : ω ≠ 1) (p : Labels F n)
    (hp : linearLabelAction (scalarLinearAction ω) p = p) : p = 1 := by
  have he := congrArg Multiplicative.toAdd hp
  change (ω : F) • p.toAdd = p.toAdd at he
  have hsub : ((ω : F)-1) • p.toAdd = 0 := by rw [sub_smul, he, one_smul, sub_self]
  have hne : (ω : F) - 1 ≠ 0 := sub_ne_zero.mpr fun h => hω (Units.ext h)
  exact congrArg Multiplicative.ofAdd ((smul_eq_zero.mp hsub).resolve_left hne)

theorem linearLabel_commute_scalar (A : (Fin n → F) ≃ₗ[F] (Fin n → F)) (ω : Fˣ) :
    Function.Commute (linearLabelAction A) (linearLabelAction (scalarLinearAction ω)) := by
  intro p
  apply congrArg Multiplicative.ofAdd
  change A ((ω : F) • p.toAdd) = (ω : F) • A p.toAdd
  exact map_smul A _ _

def fixedLabelsEquivKernel (A : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    fixedLabels (linearLabelAction A) ≃ ((A : (Fin n → F) →ₗ[F] (Fin n → F))-LinearMap.id).ker where
  toFun p := ⟨p.val.toAdd, by
    apply LinearMap.mem_ker.mpr
    change A p.val.toAdd - p.val.toAdd = 0
    exact sub_eq_zero.mpr (congrArg Multiplicative.toAdd p.property)⟩
  invFun x := ⟨Multiplicative.ofAdd x.val, by
    have h := LinearMap.mem_ker.mp x.property
    change A x.val-x.val = 0 at h
    exact congrArg (fun v : Fin n → F => Multiplicative.ofAdd v) (sub_eq_zero.mp h)⟩
  left_inv p := Subtype.ext rfl
  right_inv x := Subtype.ext rfl

/-- The natural action of an actual element of the pinned CFSG unitary
group, using its literal matrix on the column module. -/
def naturalSUAction (σ : F ≃+* F) (g : SU σ n) : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  ((Matrix.GeneralLinearGroup.toLin g.val) :
    LinearMap.GeneralLinearGroup F (Fin n → F)).toLinearEquiv

theorem naturalSUAction_linearMap (σ : F ≃+* F) (g : SU σ n) :
    (naturalSUAction σ g : (Fin n → F) →ₗ[F] (Fin n → F)) =
      (g.val : Matrix (Fin n) (Fin n) F).mulVecLin := rfl

variable [Fintype F] [DecidableEq F]

/-- For the canonical centralizer lift of a genuine finite special
unitary matrix, the Pauli calculation produces the exact squared total
Weil trace. The only lift inputs are the actual action on Pauli labels
and projective commutation with the scalar lift. -/
theorem su_norm_trace_sq (hF : Nat.card F = 4) (σ : F ≃+* F) (g : SU σ n)
    (s : System (Labels F n) ι) (U D : MatUnit ι) (ω : Fˣ) (hω : ω ≠ 1)
    (hU : FiniteFormExtension.IsUnitaryMatrix (U : Mat ι))
    (hD : Matrix.trace (D : Mat ι) ≠ 0)
    (hact : RealizesAction s U (linearLabelAction (naturalSUAction σ g)))
    (hscale : RealizesAction s D (linearLabelAction (scalarLinearAction (n:=n) ω)))
    (hcomm : Commute (project U) (project D)) :
    ‖Matrix.trace (U : Mat ι)‖^2 =
      (4 : ℝ)^Module.finrank F
        (((g.val : Matrix (Fin n) (Fin n) F).mulVecLin)-LinearMap.id).ker := by
  let A := naturalSUAction σ g
  rw [norm_trace_sq_fixedLabels_of_commuting_fixedFree s U (linearLabelAction A)
    hact hU D _ hscale (commute_of_projective_commute U D hcomm hD)
    (linearLabel_commute_scalar A ω) (scalarLabel_fixedFree ω hω)]
  rw [Nat.card_congr (fixedLabelsEquivKernel A), Module.natCard_eq_pow_finrank (K:=F), hF,
    Nat.cast_pow, Nat.cast_ofNat]
  rfl

end
end AdditiveDichotomyRebuild.NativeCanonicalWeilTrace
