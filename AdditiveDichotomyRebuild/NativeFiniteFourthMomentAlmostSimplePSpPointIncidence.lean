import CFSG.LocalAnalysis.ComponentInitial.SymplecticHigherSuborbit
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The orthogonality incidence matrix of the natural projective points of
a finite symplectic space. Its diagonal is included, since every line is
isotropic. -/

namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
open CFSG.LocalAnalysis.ComponentInitial
open LinearMap (BilinForm)
open Module
open scoped BigOperators

noncomputable section

/-- The number of lines in an `n`-dimensional space over the finite field `K`,
viewed in the complex field. -/
def pointCount (K : Type) (n : ℕ) : ℂ :=
  ((Nat.card K : ℂ) ^ n - 1) / ((Nat.card K : ℂ) - 1)

/-- Two projective points are incident if their lines are orthogonal. -/
def pointIncidence (r : ℕ) (K : Type) [Field K] : Matrix (SpPoint r K) (SpPoint r K) ℂ :=
  fun L M => by classical exact if SpOrth L M then 1 else 0

/-- The all-ones matrix on the same projective points. -/
def pointAllOnes (r : ℕ) (K : Type) [Field K] : Matrix (SpPoint r K) (SpPoint r K) ℂ :=
  fun _ _ => 1

variable {r : ℕ} {K : Type} [Field K]

theorem pointIncidence_row_apply (L M : SpPoint r K) :
    pointIncidence r K L M = (by classical exact if SpOrth L M then 1 else 0) := rfl

@[simp] theorem pointIncidence_diag (L : SpPoint r K) : pointIncidence r K L L = 1 := by
  classical
  simp [pointIncidence, spOrth_self]

theorem pointIncidence_apply_comm (L M : SpPoint r K) :
    pointIncidence r K L M = pointIncidence r K M L := by
  classical
  simp only [pointIncidence, spOrth_comm (L := L) (M := M)]

theorem pointIncidence_apply_smul (g : CFSG.Open.StatedSp r K) (L M : SpPoint r K) :
    pointIncidence r K (g • L) (g • M) = pointIncidence r K L M := by
  classical
  simp only [pointIncidence, spOrth_smul_iff]

@[simp] theorem pointIncidence_transpose : (pointIncidence r K).transpose = pointIncidence r K := by
  ext L M
  exact pointIncidence_apply_comm M L

theorem pointCount_succ [Finite K] (n : ℕ) :
    pointCount K (n + 1) = (Nat.card K : ℂ) ^ n + pointCount K n := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hq' : (Nat.card K : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.ne')
  rw [pointCount, pointCount, pow_succ]
  field_simp
  ring

private theorem pointCount_submodule [Finite K]
    (U : Submodule K (Fin r ⊕ Fin r → K)) :
    (Nat.card {M : SpPoint r K // M.line ≤ U} : ℂ) = pointCount K (finrank K U) := by
  have h := congrArg (fun x : ℚ => (x : ℂ)) (card_pointsLe U)
  push_cast at h
  exact h

theorem pointCount_all [Finite K] :
    (Nat.card (SpPoint r K) : ℂ) = pointCount K (2 * r) := by
  let U : Submodule K (Fin r ⊕ Fin r → K) := ⊤
  have h := pointCount_submodule U
  have e : {M : SpPoint r K // M.line ≤ U} ≃ SpPoint r K :=
    Equiv.subtypeUnivEquiv fun _ => le_top
  rw [Nat.card_congr e] at h
  simpa only [U, finrank_top, finrank_standard] using h

private theorem point_lines_inf_eq_bot {L M : SpPoint r K} (hLM : L ≠ M) :
    L.line ⊓ M.line = ⊥ := by
  by_contra h
  have h0 : 0 < finrank K (L.line ⊓ M.line : Submodule K (Fin r ⊕ Fin r → K)) :=
    Nat.pos_of_ne_zero fun h0 => h (Submodule.finrank_eq_zero.mp h0)
  have hinfL : L.line ⊓ M.line ≤ L.line := inf_le_left
  have hinfM : L.line ⊓ M.line ≤ M.line := inf_le_right
  have hL : L.line ⊓ M.line = L.line :=
    Submodule.eq_of_le_of_finrank_le hinfL (by rw [L.finrank_line]; omega)
  have hM : L.line ⊓ M.line = M.line :=
    Submodule.eq_of_le_of_finrank_le hinfM (by rw [M.finrank_line]; omega)
  exact hLM (SpPoint.ext (hL.symm.trans hM))

private theorem finrank_orthogonal_sup_line {L M : SpPoint r K} (hLM : L ≠ M) :
    finrank K ((pairedSympForm K r).orthogonal (L.line ⊔ M.line)) = 2 * r - 2 := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq L.line M.line
  rw [point_lines_inf_eq_bot hLM, finrank_bot, add_zero, L.finrank_line, M.finrank_line] at hsup
  have h := BilinForm.finrank_add_finrank_orthogonal
    pairedSympForm_isAlt.isRefl (L.line ⊔ M.line)
  rw [BilinForm.orthogonal_top_eq_bot SymplecticFlag.pairedSympForm_nondegenerate, inf_bot_eq,
    finrank_bot, add_zero, finrank_standard, hsup] at h
  omega

private theorem pointCount_orthogonal [Finite K] (L : SpPoint r K) :
    (Nat.card {M : SpPoint r K // SpOrth L M} : ℂ) = pointCount K (2 * r - 1) := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ => spOrth_iff_le_orthogonal),
    pointCount_submodule, finrank_orthogonal_line]

private theorem pointCount_common_orthogonal [Finite K] {L M : SpPoint r K} (hLM : L ≠ M) :
    (Nat.card {T : SpPoint r K // SpOrth L T ∧ SpOrth T M} : ℂ) = pointCount K (2 * r - 2) := by
  have h (T : SpPoint r K) :
      SpOrth L T ∧ SpOrth T M ↔ T.line ≤ (pairedSympForm K r).orthogonal (L.line ⊔ M.line) := by
    rw [spOrth_comm (L := T) (M := M)]
    simp only [spOrth_iff_le_orthogonal, BilinForm.orthogonal, Submodule.orthogonalBilin_sup, le_inf_iff]
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), pointCount_submodule,
    finrank_orthogonal_sup_line hLM]

private theorem sum_indicator_natCard {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] :
    (∑ i, if p i then (1 : ℂ) else 0) = Nat.card {i // p i} := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card]
  exact_mod_cast (Fintype.card_of_subtype (Finset.univ.filter p) (by simp)).symm

variable [Finite K] [Fintype (SpPoint r K)]

theorem pointIncidence_sum_row (L : SpPoint r K) :
    ∑ M, pointIncidence r K L M = pointCount K (2 * r - 1) := by
  classical
  simp only [pointIncidence_row_apply, sum_indicator_natCard, pointCount_orthogonal]

theorem pointIncidence_sum_col (M : SpPoint r K) :
    ∑ L, pointIncidence r K L M = pointCount K (2 * r - 1) := by
  calc
    ∑ L, pointIncidence r K L M = ∑ L, pointIncidence r K M L :=
      Finset.sum_congr rfl fun L _ => pointIncidence_apply_comm L M
    _ = _ := pointIncidence_sum_row M

omit [Finite K] in
theorem pointIncidence_trace : Matrix.trace (pointIncidence r K) = Nat.card (SpPoint r K) := by
  rw [Nat.card_eq_fintype_card]
  simp [Matrix.trace, Matrix.diag]

theorem pointIncidence_mul_allOnes :
    pointIncidence r K * pointAllOnes r K = pointCount K (2 * r - 1) • pointAllOnes r K := by
  ext L M
  simpa [Matrix.mul_apply, pointAllOnes] using pointIncidence_sum_row L

theorem pointAllOnes_mul_incidence :
    pointAllOnes r K * pointIncidence r K = pointCount K (2 * r - 1) • pointAllOnes r K := by
  ext L M
  simpa [Matrix.mul_apply, pointAllOnes] using pointIncidence_sum_col M

/-- The square of incidence counts common orthogonal points. A diagonal entry
has the one-line orthogonal count, while an off-diagonal entry has the
two-line orthogonal count. -/
theorem pointIncidence_mul_self [DecidableEq (SpPoint r K)] (hr : 1 ≤ r) :
    pointIncidence r K * pointIncidence r K =
      (Nat.card K : ℂ) ^ (2 * r - 2) • (1 : Matrix (SpPoint r K) (SpPoint r K) ℂ) +
        pointCount K (2 * r - 2) • pointAllOnes r K := by
  classical
  ext L M
  by_cases hLM : L = M
  · subst M
    have hdiag (T : SpPoint r K) :
        pointIncidence r K L T * pointIncidence r K T L = pointIncidence r K L T := by
      rw [pointIncidence_apply_comm T L]
      unfold pointIncidence
      split <;> simp_all
    rw [Matrix.mul_apply]
    simp only [hdiag, pointIncidence_sum_row, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, ite_true, pointAllOnes, smul_eq_mul, mul_one]
    rw [show 2 * r - 1 = (2 * r - 2) + 1 by omega, pointCount_succ]
  · have hoff (T : SpPoint r K) :
        pointIncidence r K L T * pointIncidence r K T M =
          if SpOrth L T ∧ SpOrth T M then (1 : ℂ) else 0 := by
      unfold pointIncidence
      by_cases h₁ : SpOrth L T <;> by_cases h₂ : SpOrth T M <;> simp [h₁, h₂]
    rw [Matrix.mul_apply]
    simp only [hoff, sum_indicator_natCard, pointCount_common_orthogonal hLM,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right hLM,
      pointAllOnes, smul_eq_mul, mul_one, mul_zero, zero_add]

end

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
