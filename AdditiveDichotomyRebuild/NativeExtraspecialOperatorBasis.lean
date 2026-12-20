import AdditiveDichotomyRebuild.FiniteFormExtension
import Mathlib

/-! # Actual operator bases from nondegenerate scalar commutator pairings

The input is a system of actual unitary matrix representatives.  Its scalar
commutator pairing is nondegenerate and its number of labels is the matrix
space dimension. Trace orthogonality, spanning, and projective-centralizer
rigidity are conclusions, not fields of the input structure.
-/

namespace AdditiveDichotomyRebuild.NativeExtraspecialOperatorBasis

noncomputable section
open Matrix FormConventionBridge Module

variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℂ
abbrev MatUnit (ι : Type*) [Fintype ι] [DecidableEq ι] := (Mat ι)ˣ

def scalarHom : ℂˣ →* MatUnit ι where
  toFun := scalarMatrixUnit
  map_one' := FiniteFormExtension.scalarUnit_one
  map_mul' := FiniteFormExtension.scalarUnit_mul

@[simp] theorem scalarHom_val (c : ℂˣ) :
    (scalarHom (ι := ι) c : Mat ι) = (c : ℂ) • 1 := rfl

structure System (P ι : Type*) [CommGroup P] [Fintype P] [DecidableEq P]
    [Fintype ι] [DecidableEq ι] where
  representative : P → MatUnit ι
  unitary : ∀ p, FiniteFormExtension.IsUnitaryMatrix (representative p : Mat ι)
  pairing : P →* (P →* ℂˣ)
  pairing_injective : Function.Injective pairing
  conjugation : ∀ g p, representative g * representative p * (representative g)⁻¹ =
    scalarHom (pairing p g) * representative p
  cardinality : Fintype.card P = Fintype.card ι ^ 2

variable (s : System P ι)

/-- Nondegeneracy distinguishes every pair of commutator characters. -/
theorem pairing_separates {p q : P} (hpq : p ≠ q) :
    ∃ g : P, s.pairing p g ≠ s.pairing q g := by
  by_contra! h
  exact hpq (s.pairing_injective (MonoidHom.ext h))

def conjugateLinear (U : MatUnit ι) : Mat ι →ₗ[ℂ] Mat ι where
  toFun A := (U : Mat ι) * A * (↑U⁻¹ : Mat ι)
  map_add' A B := by simp [mul_add, add_mul]
  map_smul' c A := by simp [mul_smul_comm, smul_mul_assoc]

@[simp] theorem conjugateLinear_apply (U : MatUnit ι) (A : Mat ι) :
    conjugateLinear U A = (U : Mat ι) * A * (↑U⁻¹ : Mat ι) := rfl

/-- Conjugating a matrix to a different scalar multiple forces trace zero. -/
theorem trace_zero_of_scalar_conjugation (U : MatUnit ι) (A : Mat ι)
    (c : ℂ) (hc : c ≠ 1) (h : conjugateLinear U A = c • A) :
    Matrix.trace A = 0 := by
  have he := congrArg Matrix.trace h
  rw [conjugateLinear_apply, Matrix.trace_units_conj, Matrix.trace_smul] at he
  change Matrix.trace A = c * Matrix.trace A at he
  exact (mul_eq_zero.mp (show (c - 1) * Matrix.trace A = 0 by
    linear_combination -he)).resolve_left (sub_ne_zero.mpr hc)

theorem conjugate_representative (g p : P) :
    conjugateLinear (s.representative g) (s.representative p : Mat ι) =
      (s.pairing p g : ℂ) • (s.representative p : Mat ι) := by
  have h := congrArg (fun U : MatUnit ι => (U : Mat ι)) (s.conjugation g p)
  simpa only [conjugateLinear_apply, Units.val_mul, scalarHom_val,
      smul_mul_assoc, one_mul] using h

/-- Every representative with nontrivial projective label has trace zero. -/
theorem trace_representative_eq_zero {p : P} (hp : p ≠ 1) :
    Matrix.trace (s.representative p : Mat ι) = 0 := by
  obtain ⟨g, hg⟩ := (pairing_separates s) hp
  have hc : (s.pairing p g : ℂ) ≠ 1 := by
    intro h
    apply hg
    apply Units.ext
    simpa using h
  exact trace_zero_of_scalar_conjugation _ _ _ hc ((conjugate_representative s) g p)

/-- The literal conjugation-to-negative argument for noncentral elements. -/
theorem trace_zero_of_conjugate_negative (U : MatUnit ι) (A : Mat ι)
    (h : conjugateLinear U A = -A) : Matrix.trace A = 0 := by
  exact trace_zero_of_scalar_conjugation U A (-1) (by norm_num) (by simpa using h)

theorem conjugation_ratio (g p q : P) :
    s.representative g * ((s.representative p)⁻¹ * s.representative q) *
      (s.representative g)⁻¹ =
    scalarHom ((s.pairing p g)⁻¹ * s.pairing q g) *
      ((s.representative p)⁻¹ * s.representative q) := by
  calc
    _ = (s.representative g * s.representative p * (s.representative g)⁻¹)⁻¹ *
        (s.representative g * s.representative q * (s.representative g)⁻¹) := by group
    _ = (scalarHom (s.pairing p g) * s.representative p)⁻¹ *
        (scalarHom (s.pairing q g) * s.representative q) := by
          rw [s.conjugation, s.conjugation]
    _ = scalarHom ((s.pairing p g)⁻¹ * s.pairing q g) *
        ((s.representative p)⁻¹ * s.representative q) := by
          rw [_root_.mul_inv_rev, ← map_inv, map_mul]
          have hc := scalarMatrixUnit_commute ((s.pairing p g)⁻¹)
            ((s.representative p)⁻¹)
          have hd := scalarMatrixUnit_commute (s.pairing q g)
            ((s.representative p)⁻¹)
          change scalarHom ((s.pairing p g)⁻¹) * (s.representative p)⁻¹ =
            (s.representative p)⁻¹ * scalarHom ((s.pairing p g)⁻¹) at hc
          change scalarHom (s.pairing q g) * (s.representative p)⁻¹ =
            (s.representative p)⁻¹ * scalarHom (s.pairing q g) at hd
          calc
            _ = (scalarHom ((s.pairing p g)⁻¹) * (s.representative p)⁻¹) *
                (scalarHom (s.pairing q g) * s.representative q) := by rw [hc]
            _ = scalarHom ((s.pairing p g)⁻¹) *
                (((s.representative p)⁻¹ * scalarHom (s.pairing q g)) *
                  s.representative q) := by simp only [mul_assoc]
            _ = scalarHom ((s.pairing p g)⁻¹) *
                ((scalarHom (s.pairing q g) * (s.representative p)⁻¹) *
                  s.representative q) := by rw [hd]
            _ = _ := by simp only [mul_assoc]

theorem trace_inverse_mul (p q : P) :
    Matrix.trace ((↑(s.representative p)⁻¹ : Mat ι) * (s.representative q : Mat ι)) =
      if p = q then (Fintype.card ι : ℂ) else 0 := by
  classical
  by_cases hpq : p = q
  · subst q
    simp
  · rw [if_neg hpq]
    obtain ⟨g, hg⟩ := (pairing_separates s) hpq
    have hc : ((((s.pairing p g)⁻¹ * s.pairing q g : ℂˣ) : ℂ)) ≠ 1 := by
      intro h
      apply hg
      have he : (s.pairing p g)⁻¹ * s.pairing q g = 1 := Units.ext h
      exact inv_mul_eq_one.mp he
    apply trace_zero_of_scalar_conjugation (s.representative g) _ _ hc
    have h := congrArg (fun U : MatUnit ι => (U : Mat ι)) ((conjugation_ratio s) g p q)
    simpa only [conjugateLinear_apply, Units.val_mul, scalarHom_val,
      smul_mul_assoc, one_mul] using h

theorem inverse_eq_conjTranspose (p : P) :
    (↑(s.representative p)⁻¹ : Mat ι) = (s.representative p : Mat ι).conjTranspose := by
  have h := (s.unitary p).2
  calc
    _ = (↑(s.representative p)⁻¹ : Mat ι) *
        ((s.representative p : Mat ι) * (s.representative p : Mat ι).conjTranspose) := by
          rw [h, mul_one]
    _ = _ := by simp [← mul_assoc]

/-- Hilbert--Schmidt orthogonality is derived for the actual representatives. -/
theorem hilbertSchmidt_orthogonality (p q : P) :
    Matrix.trace ((s.representative p : Mat ι).conjTranspose *
      (s.representative q : Mat ι)) =
      if p = q then (Fintype.card ι : ℂ) else 0 := by
  rw [← (inverse_eq_conjTranspose s)]
  exact (trace_inverse_mul s) p q

theorem representatives_linearIndependent :
    LinearIndependent ℂ (fun p => (s.representative p : Mat ι)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc p
  have he := congrArg (fun A : Mat ι =>
    Matrix.trace ((↑(s.representative p)⁻¹ : Mat ι) * A)) hc
  simp only [Matrix.mul_sum, Matrix.trace_sum, mul_smul_comm,
    Matrix.trace_smul, (trace_inverse_mul s), mul_zero, Matrix.trace_zero] at he
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at he
  exact (mul_eq_zero.mp he).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem representatives_span :
    Submodule.span ℂ (Set.range (fun p => (s.representative p : Mat ι))) = ⊤ := by
  apply (representatives_linearIndependent s).span_eq_top_of_card_eq_finrank'
  simpa [Module.finrank_matrix, pow_two] using s.cardinality

/-- An actual basis of the full matrix space, constructed from the representatives. -/
def operatorBasis : Basis P ℂ (Mat ι) :=
  Basis.mk (representatives_linearIndependent s) (representatives_span s).ge

@[simp] theorem operatorBasis_apply (p : P) :
    (operatorBasis s) p = (s.representative p : Mat ι) := Basis.mk_apply _ _ p

end
end AdditiveDichotomyRebuild.NativeExtraspecialOperatorBasis
