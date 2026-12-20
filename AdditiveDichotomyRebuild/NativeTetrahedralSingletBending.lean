import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Exact bending with the unnormalized two-qubit singlet. The
determinant on the surviving two-dimensional factor is retained, so
both the Pauli half-turn representatives and the special-unitary
rotation use the same intertwiner identity. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open Matrix
open scoped BigOperators Matrix Kronecker
local notation "Bit" => Fin 2
local notation "UnaryMatrix" => Matrix (Fin 2) (Fin 2) ℂ

noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

def singlet : UnaryMatrix := !![0, 1; -1, 0]

theorem singlet_covariance (U : UnaryMatrix) :
    U * singlet * U.transpose = U.det • singlet := by
  ext y x
  fin_cases y <;> fin_cases x <;>
    simp [mul_apply, Fin.sum_univ_two, singlet, Matrix.det_fin_two] <;> ring

variable {I : Type*} [Fintype I] [DecidableEq I]

def singletInsert : Matrix ((I × Bit) × Bit) I ℂ :=
  fun y x => if y.1.1 = x then singlet y.1.2 y.2 else 0

def bend (A : Matrix (I × Bit) (I × Bit) ℂ) : Matrix ((I × Bit) × Bit) I ℂ :=
  (A ⊗ₖ (1 : UnaryMatrix)) * singletInsert

theorem bend_apply (A : Matrix (I × Bit) (I × Bit) ℂ) (y : I × Bit) (b : Bit) (x : I) :
    bend A (y, b) x = ∑ a : Bit, A y (x, a) * singlet a b := by
  have inner (z : I) (a : Bit) :
      (∑ u : Bit, A y (z,a) * (1 : UnaryMatrix) b u *
        (if z = x then singlet a u else 0)) =
        if z = x then A y (z,a) * singlet a b else 0 := by
    by_cases hz : z = x
    · subst z
      rw [Finset.sum_eq_single b]
      · simp
      · intro u _ hu
        rw [Matrix.one_apply_ne (Ne.symm hu), mul_zero, zero_mul]
      · simp
    · simp [hz]
  change (∑ z : (I × Bit) × Bit, A y z.1 * (1 : UnaryMatrix) b z.2 *
    (if z.1.1 = x then singlet z.1.2 z.2 else 0)) = _
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl
    intro a _
    simpa only [ite_true] using inner x a
  · intro z _ hz
    simp [hz]
  · simp

def unbend (B : Matrix ((I × Bit) × Bit) I ℂ) : Matrix (I × Bit) (I × Bit) ℂ :=
  fun y x => if x.2 = 0 then B (y, 1) x.1 else -B (y, 0) x.1

theorem bend_unbend (B : Matrix ((I × Bit) × Bit) I ℂ) : bend (unbend B) = B := by
  ext ⟨y, b⟩ x
  rw [bend_apply, Fin.sum_univ_two]
  fin_cases b <;> simp [unbend, singlet]

theorem unbend_bend (A : Matrix (I × Bit) (I × Bit) ℂ) : unbend (bend A) = A := by
  ext y ⟨x, a⟩
  fin_cases a <;> simp [unbend, bend_apply, Fin.sum_univ_two, singlet]

theorem bend_injective :
    Function.Injective (bend (I := I)) :=
  Function.LeftInverse.injective unbend_bend

theorem singletInsert_covariance (R : Matrix I I ℂ) (U : UnaryMatrix) :
    (R ⊗ₖ U ⊗ₖ U) * singletInsert = U.det • (singletInsert * R) := by
  ext ⟨⟨y, b⟩, c⟩ x
  have hleft :
      (((R ⊗ₖ U ⊗ₖ U) * singletInsert) : Matrix ((I × Bit) × Bit) I ℂ) ((y, b), c) x =
        R y x * (U * singlet * U.transpose) b c := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
      singletInsert, mul_ite, mul_zero]
    calc
      _ = ∑ z : I, if z = x then
          R y z * (∑ s : Bit, (∑ t : Bit, U b t * singlet t s) * U c s) else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : z = x
        · simp only [hz, ite_true, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro t _
          ring
        · simp [hz]
      _ = _ := by simp
  have hright :
      ((singletInsert * R) : Matrix ((I × Bit) × Bit) I ℂ) ((y, b), c) x =
        singlet b c * R y x := by
    simp [Matrix.mul_apply, singletInsert, ite_mul]
  rw [hleft, singlet_covariance]
  simp only [Matrix.smul_apply, hright]
  change R y x * (U.det * singlet b c) = U.det * (singlet b c * R y x)
  ring

private def unaryLiftHom : UnaryMatrix →* Matrix ((I × Bit) × Bit) ((I × Bit) × Bit) ℂ where
  toFun U := (1 : Matrix (I × Bit) (I × Bit) ℂ) ⊗ₖ U
  map_one' := Matrix.one_kronecker_one
  map_mul' U V := by
    simpa only [one_mul] using Matrix.mul_kronecker_mul
      (1 : Matrix (I × Bit) (I × Bit) ℂ) (1 : Matrix (I × Bit) (I × Bit) ℂ) U V

theorem bend_commutes_iff (R : Matrix I I ℂ) (U : UnaryMatrix) (hU : IsUnit U)
    (A : Matrix (I × Bit) (I × Bit) ℂ) :
    (R ⊗ₖ U ⊗ₖ U) * bend A = U.det • (bend A * R) ↔ Commute (R ⊗ₖ U) A := by
  let K := R ⊗ₖ U
  let L := unaryLiftHom (I := I) U
  have hL : IsUnit L := hU.map (unaryLiftHom (I := I))
  have hleft : (K ⊗ₖ U) * bend A = L * bend (K * A) := by
    change (K ⊗ₖ U) * ((A ⊗ₖ (1 : UnaryMatrix)) * singletInsert) =
      ((1 : Matrix (I × Bit) (I × Bit) ℂ) ⊗ₖ U) *
        (((K * A) ⊗ₖ (1 : UnaryMatrix)) * singletInsert)
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  have hright : U.det • (bend A * R) = L * bend (A * K) := by
    change U.det • ((A ⊗ₖ (1 : UnaryMatrix)) * singletInsert * R) =
      ((1 : Matrix (I × Bit) (I × Bit) ℂ) ⊗ₖ U) *
        (((A * K) ⊗ₖ (1 : UnaryMatrix)) * singletInsert)
    rw [Matrix.mul_assoc, ← Matrix.mul_smul, ← singletInsert_covariance R U]
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, one_mul, mul_one, K]
  change (K ⊗ₖ U) * bend A = U.det • (bend A * R) ↔ K * A = A * K
  rw [hleft, hright]
  constructor
  · intro he
    obtain ⟨S, hS⟩ := hL
    have hc : (↑S⁻¹ : Matrix ((I × Bit) × Bit) ((I × Bit) × Bit) ℂ) * L = 1 :=
      hS ▸ S.inv_mul
    have hh := congrArg (fun M : Matrix ((I × Bit) × Bit) I ℂ =>
      (↑S⁻¹ : Matrix ((I × Bit) × Bit) ((I × Bit) × Bit) ℂ) * M) he
    apply bend_injective
    simpa only [← Matrix.mul_assoc, hc, Matrix.one_mul] using hh
  · intro h
    rw [h]

theorem unbend_mul_bend_commute (R : Matrix I I ℂ) (U : UnaryMatrix) (hU : IsUnit U)
    (X : Matrix ((I × Bit) × Bit) ((I × Bit) × Bit) ℂ)
    (A : Matrix (I × Bit) (I × Bit) ℂ)
    (hX : Commute (R ⊗ₖ U ⊗ₖ U) X) (hA : Commute (R ⊗ₖ U) A) :
    Commute (R ⊗ₖ U) (unbend (X * bend A)) := by
  apply (bend_commutes_iff R U hU _).mp
  rw [bend_unbend, ← Matrix.mul_assoc, hX.eq, Matrix.mul_assoc,
    (bend_commutes_iff R U hU A).mpr hA, Matrix.mul_smul, Matrix.mul_assoc]

def swapTail : Equiv.Perm ((I × Bit) × Bit) where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def swapTailMatrix : Matrix ((I × Bit) × Bit) ((I × Bit) × Bit) ℂ :=
  fun y x => if y = swapTail x then 1 else 0

theorem singletInsert_adjoint :
    singletInsert (I := I) * (singletInsert (I := I)).conjTranspose =
      1 - swapTailMatrix := by
  ext ⟨⟨y, b⟩, c⟩ ⟨⟨x, s⟩, t⟩
  simp only [Matrix.mul_apply, singletInsert, Matrix.conjTranspose_apply, Matrix.sub_apply,
    Matrix.one_apply, swapTailMatrix, swapTail, Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases h : y = x
  · subst x
    simp only [true_and]
    fin_cases b <;> fin_cases c <;> fin_cases s <;> fin_cases t <;>
      simp [singlet, mul_ite, ite_mul]
  · simp only [h, false_and, ite_false, sub_self]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : y = z
    · have hx : x ≠ z := fun hx => h (hz.trans hx.symm)
      simp [hx]
    · simp [hz]

/-- Bending and unbending preserve the exact action on the two-qubit
singlet projector, including the unnormalized physical swap defect. -/
theorem unbend_mul_bend_on_defect
    (X : Matrix ((I × Bit) × Bit) ((I × Bit) × Bit) ℂ)
    (A : Matrix (I × Bit) (I × Bit) ℂ) :
    X * (A ⊗ₖ (1 : UnaryMatrix)) * (1 - swapTailMatrix) =
      (unbend (X * bend A) ⊗ₖ (1 : UnaryMatrix)) * (1 - swapTailMatrix) := by
  rw [← singletInsert_adjoint]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc X]
  exact congrArg (fun M : Matrix ((I × Bit) × Bit) I ℂ =>
    M * (singletInsert (I := I)).conjTranspose) (bend_unbend (X * bend A)).symm

end
end AdditiveDichotomyRebuild.NativeTetrahedral
