import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPointIncidence
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! The signed orthogonality matrix of the natural projective points. -/

namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open Module
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 1000000

variable {a : ℕ} {F : Type} [Field F]

/-- A fixed nonzero representative of a natural projective point. -/
def pointRep (L : SpPoint a F) : Fin a ⊕ Fin a → F := Classical.choose L.exists_ofVec

theorem pointRep_ne_zero (L : SpPoint a F) : pointRep L ≠ 0 :=
  Classical.choose (Classical.choose_spec L.exists_ofVec)

theorem pointRep_ofVec (L : SpPoint a F) : L = SpPoint.ofVec (pointRep L) (pointRep_ne_zero L) :=
  Classical.choose_spec (Classical.choose_spec L.exists_ofVec)

theorem pointRep_mem_line (L : SpPoint a F) : pointRep L ∈ L.line := by
  rw [congrArg SpPoint.line (pointRep_ofVec L), line_ofVec]
  exact Submodule.mem_span_singleton_self _

variable [Fintype F]

/-- The quadratic character of the symplectic pairing of the chosen
representatives. -/
def pointSignedIncidence (a : ℕ) (F : Type) [Field F] [Fintype F] :
    Matrix (SpPoint a F) (SpPoint a F) ℂ :=
  fun L M => by
    classical
    exact (quadraticChar F (pairedSympForm F a (pointRep L) (pointRep M)) : ℂ)

theorem pointSignedIncidence_apply (L M : SpPoint a F) :
    pointSignedIncidence a F L M =
      (by classical exact (quadraticChar F (pairedSympForm F a (pointRep L) (pointRep M)) : ℂ)) :=
  rfl

@[simp] theorem pointSignedIncidence_diag (L : SpPoint a F) :
    pointSignedIncidence a F L L = 0 := by
  classical
  simp only [pointSignedIncidence, pairedSympForm_self, quadraticChar_zero,
    Int.cast_zero]

private theorem ringChar_ne_two_of_card_five (hF : Nat.card F = 5) : ringChar F ≠ 2 := by
  intro h
  have he := FiniteField.even_card_iff_char_two.mp h
  rw [← Nat.card_eq_fintype_card, hF] at he
  norm_num at he

theorem pointSignedIncidence_apply_comm (hF : Nat.card F = 5) (L M : SpPoint a F) :
    pointSignedIncidence a F L M = pointSignedIncidence a F M L := by
  classical
  have hneg : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).2
      (FiniteField.isSquare_neg_one_iff.2 (by rw [← Nat.card_eq_fintype_card, hF]; decide))
  simp only [pointSignedIncidence_apply]
  rw [← SymplecticFlag.pairedSympForm_isAlt.neg_eq (pointRep L) (pointRep M),
    neg_eq_neg_one_mul, map_mul, hneg, one_mul]

omit [Fintype F] in
private theorem pointRep_pair_linearIndependent {L M : SpPoint a F} (hLM : L ≠ M) :
    LinearIndependent F ![pointRep L, pointRep M] := by
  rw [LinearIndependent.pair_iff' (pointRep_ne_zero L)]
  intro c hc
  have hcn : c ≠ 0 := fun h => pointRep_ne_zero M (by simpa [h] using hc.symm)
  apply hLM
  apply SpPoint.ext
  calc
    L.line = Submodule.span F {pointRep L} := congrArg SpPoint.line (pointRep_ofVec L)
    _ = Submodule.span F {c • pointRep L} := (Submodule.span_singleton_smul_eq hcn.isUnit _).symm
    _ = M.line := by rw [hc]; exact (congrArg SpPoint.line (pointRep_ofVec M)).symm

private def pointMap (U : (Fin a ⊕ Fin a → F) ≃ₗ[F] (Fin a ⊕ Fin a → F))
    (L : SpPoint a F) : SpPoint a F :=
  ⟨L.line.map U.toLinearMap, (U.finrank_map_eq L.line).trans L.finrank_line⟩

private def pointEquiv (U : (Fin a ⊕ Fin a → F) ≃ₗ[F] (Fin a ⊕ Fin a → F)) :
    SpPoint a F ≃ SpPoint a F where
  toFun := pointMap U
  invFun := pointMap U.symm
  left_inv L := by
    apply SpPoint.ext
    change (L.line.map U.toLinearMap).map U.symm.toLinearMap = L.line
    have h : U.symm.toLinearMap.comp U.toLinearMap = LinearMap.id :=
      LinearMap.ext U.symm_apply_apply
    rw [← Submodule.map_comp, h, Submodule.map_id]
  right_inv L := by
    apply SpPoint.ext
    change (L.line.map U.symm.toLinearMap).map U.toLinearMap = L.line
    have h : U.toLinearMap.comp U.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext U.apply_symm_apply
    rw [← Submodule.map_comp, h, Submodule.map_id]

omit [Fintype F] in
private theorem pointRep_equiv (U : (Fin a ⊕ Fin a → F) ≃ₗ[F] (Fin a ⊕ Fin a → F))
    (T : SpPoint a F) : ∃ c : F, c ≠ 0 ∧ c • U (pointRep T) = pointRep (pointEquiv U T) := by
  have H : (pointEquiv U T).line = Submodule.span F {U (pointRep T)} := by
    change T.line.map U.toLinearMap = _
    rw [congrArg SpPoint.line (pointRep_ofVec T), line_ofVec, Submodule.map_span, Set.image_singleton]
    rfl
  have h := pointRep_mem_line (pointEquiv U T)
  rw [H, Submodule.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun hn => pointRep_ne_zero (pointEquiv U T) (by simpa [hn] using hc.symm), hc⟩

private theorem pointPair_scale_equiv {L M : SpPoint a F} (hLM : L ≠ M) {c : F} (hc : c ≠ 0) :
    ∃ U : (Fin a ⊕ Fin a → F) ≃ₗ[F] (Fin a ⊕ Fin a → F),
      (∀ x, pairedSympForm F a (pointRep L) (U x) = pairedSympForm F a (pointRep L) x) ∧
      (∀ x, pairedSympForm F a (pointRep M) (U x) = c * pairedSympForm F a (pointRep M) x) := by
  let B := pairedSympForm F a
  obtain ⟨w, hw⟩ := CFSG.ClassicalGroups.Alternating.alternating_pairing_surjectivity
    (B := B) (a := ![pointRep L, pointRep M]) SymplecticFlag.pairedSympForm_nondegenerate
    (pointRep_pair_linearIndependent hLM) ![0, 1]
  have hL : B (pointRep L) w = 0 := by
    simpa only [LinearMap.pi_apply, Matrix.cons_val_zero] using congrFun hw 0
  have hM : B (pointRep M) w = 1 := by
    simpa only [LinearMap.pi_apply, Matrix.cons_val_one, Matrix.cons_val_zero] using congrFun hw 1
  let t : (Fin a ⊕ Fin a → F) →ₗ[F] (Fin a ⊕ Fin a → F) :=
    LinearMap.id + (c - 1) • (B (pointRep M)).smulRight w
  have ht (x : Fin a ⊕ Fin a → F) : t x = x + ((c - 1) * B (pointRep M) x) • w := by
    simp only [t, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, smul_smul]
  have htL (x : Fin a ⊕ Fin a → F) : B (pointRep L) (t x) = B (pointRep L) x := by
    rw [ht, map_add, map_smul, hL, smul_zero, add_zero]
  have htM (x : Fin a ⊕ Fin a → F) : B (pointRep M) (t x) = c * B (pointRep M) x := by
    rw [ht, map_add, map_smul, hM, smul_eq_mul, mul_one]
    ring
  have htinj : Function.Injective t := by
    intro x y hxy
    have h := congrArg (B (pointRep M)) hxy
    rw [htM, htM] at h
    have hpair := mul_left_cancel₀ hc h
    rw [ht, ht, hpair, add_right_cancel_iff] at hxy
    exact hxy
  let U := LinearEquiv.ofBijective t ⟨htinj, Finite.surjective_of_injective htinj⟩
  exact ⟨U, htL, htM⟩

variable [Fintype (SpPoint a F)]

theorem pointSignedIncidence_trace : Matrix.trace (pointSignedIncidence a F) = 0 := by
  simp [Matrix.trace, Matrix.diag]

private theorem pointSignedIncidence_mul_self_offDiag (hF : Nat.card F = 5)
    {L M : SpPoint a F} (hLM : L ≠ M) :
    (pointSignedIncidence a F * pointSignedIncidence a F) L M = 0 := by
  classical
  obtain ⟨c, hc⟩ := quadraticChar_exists_neg_one' (ringChar_ne_two_of_card_five hF)
  obtain ⟨U, hUL, hUM⟩ := pointPair_scale_equiv hLM c.ne_zero
  let weight (T : SpPoint a F) := pointSignedIncidence a F L T * pointSignedIncidence a F M T
  have hw (T) : weight (pointEquiv U T) = -weight T := by
    obtain ⟨b, hbn, hb⟩ := pointRep_equiv U T
    have hbχ : (quadraticChar F b : ℂ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one hbn
    have hcχ : (quadraticChar F (c : F) : ℂ) = -1 := by exact_mod_cast hc
    have hBL : pairedSympForm F a (pointRep L) (pointRep (pointEquiv U T)) =
        b * pairedSympForm F a (pointRep L) (pointRep T) := by
      rw [← hb, map_smul, hUL, smul_eq_mul]
    have hBM : pairedSympForm F a (pointRep M) (pointRep (pointEquiv U T)) =
        b * ((c : F) * pairedSympForm F a (pointRep M) (pointRep T)) := by
      rw [← hb, map_smul, hUM, smul_eq_mul]
    unfold weight
    simp only [pointSignedIncidence_apply, hBL, hBM, map_mul, Int.cast_mul, hcχ]
    linear_combination (-(quadraticChar F (pairedSympForm F a (pointRep L) (pointRep T)) : ℂ) *
      (quadraticChar F (pairedSympForm F a (pointRep M) (pointRep T)) : ℂ)) * hbχ
  have h : (∑ T, weight (pointEquiv U T)) = ∑ T, weight T := (pointEquiv U).sum_comp weight
  simp only [hw, Finset.sum_neg_distrib] at h
  have hsum : (∑ T, weight T) = 0 := by linear_combination -(1/2 : ℂ) * h
  simpa [Matrix.mul_apply, pointSignedIncidence_apply_comm hF (M := M), weight] using hsum

omit [Fintype (SpPoint a F)] in
private theorem pointSignedIncidence_sq_entry (hF : Nat.card F = 5) (L T : SpPoint a F) :
    pointSignedIncidence a F L T * pointSignedIncidence a F T L = 1 - pointIncidence a F L T := by
  classical
  have hpair : pairedSympForm F a (pointRep L) (pointRep T) = 0 ↔ SpOrth L T := by
    rw [← spOrth_ofVec_iff (pointRep_ne_zero L) (pointRep_ne_zero T),
      ← pointRep_ofVec L, ← pointRep_ofVec T]
  rw [pointSignedIncidence_apply_comm hF T L, ← pow_two]
  by_cases h : SpOrth L T
  · simp [pointSignedIncidence, pointIncidence, h, hpair.mpr h]
  · have hc : pointSignedIncidence a F L T ^ 2 = 1 := by
      simp only [pointSignedIncidence]
      exact_mod_cast quadraticChar_sq_one (hpair.not.mpr h)
    simp [pointIncidence, hc, h]

/-- Over a field of order five, the signed incidence matrix squares to
five to the power `2*a - 1` times the identity. -/
theorem pointSignedIncidence_mul_self [DecidableEq (SpPoint a F)]
    (hF : Nat.card F = 5) (ha : 1 ≤ a) :
    pointSignedIncidence a F * pointSignedIncidence a F =
      (5 : ℂ) ^ (2 * a - 1) • (1 : Matrix (SpPoint a F) (SpPoint a F) ℂ) := by
  classical
  ext L M
  by_cases hLM : L = M
  · subst M
    simp only [Matrix.mul_apply, pointSignedIncidence_sq_entry hF, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_one, pointIncidence_sum_row,
      Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, pointCount_all,
      show 2 * a = (2 * a - 1) + 1 by omega, pointCount_succ, hF]
    push_cast
    ring
  · simp [pointSignedIncidence_mul_self_offDiag hF hLM, hLM]

end

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
