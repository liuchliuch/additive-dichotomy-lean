import AdditiveDichotomyRebuild.NativeDihedralPSUForm
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpBinaryPointSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpBinaryArithmetic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixedIrreducible

/-! Binary symplectic socles are excluded in both original odd-dimensional
dihedral sectors. The small rank uses its exact catalog order, and the
larger ranks use the actual point-projector orbit. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Open CFSG.LocalAnalysis.ComponentInitial
open CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem no_psp_binary_rank_three_large_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : 2^14 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (hK : LieModel A.simpleSubgroup .PSp 3 2 1) :
    False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hQ := psp_binary_actual_projective_eq_socle A (MulEquiv.refl _) (by decide) hK
  have hOrder : Nat.card (G ⧸ Subgroup.center G) = 1451520 := by
    rw [← Subgroup.card_top,← hQ]
    have ho := (symplectic_model_outer_two_part_bound A.simpleSubgroup 3 2 1
      (hK.statedClassicalModel_of_ne_zero (by decide))).1
    rw [ho]
    decide
  have hL := degree_pow_four_le_moment_mul_projective_order ρ hm
  rw [hOrder] at hL
  have h14 : (2:ℝ)^14 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hd
  have hD : ((2:ℝ)^14)^4 ≤ (Fintype.card ι : ℝ)^4 :=
    pow_le_pow_left₀ (by positivity) h14 _
  have hUp : FiniteMoment.fourthMoment (fun g => (ρ g).val) * (1451520:ℝ) ≤ 4*1451520 :=
    mul_le_mul_of_nonneg_right hm.le (by norm_num)
  have h := hD.trans (hL.trans (by simpa only [Nat.cast_ofNat] using hUp))
  norm_num at h

private theorem binary_symplectic_rank_at_least_three
    {K : Type} [Group K] {a : ℕ} (h : LieModel K .PSp a 2 1) : 3 ≤ a := by
  have ha := h.admissible.2.2.1
  by_contra! hn
  obtain rfl : a = 2 := by omega
  exact h.admissible.2.2.2 rfl

/-- The fourth-moment-two binary symplectic exclusion uses the actual
faithful matrices and the odd physical sector dimension. -/
theorem no_psp_binary_socle_of_moment_two_odd
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^14 ≤ Fintype.card ι) (hOdd : Odd (Fintype.card ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a : ℕ}
    (hK : LieModel A.simpleSubgroup .PSp a 2 1) : False := by
  have ha := binary_symplectic_rank_at_least_three hK
  by_cases hsmall : a=3
  · subst a
    exact no_psp_binary_rank_three_large_degree ρ (by rw [hm]; norm_num) hd A hK
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have : IsIrreducible W.toRepresentation := traceZero_irreducible ρ (by omega) hm
  have hW : 1 < finrank ℂ W.toSubmodule := by
    change 1 < finrank ℂ (TraceZero ι)
    rw [finrank_traceZero]
    have h := Nat.pow_le_pow_left (show 2 ≤ Fintype.card ι by omega) 2
    omega
  have hspec := psp_binary_point_trace_cases_of_component ρ hρ W hW
    (fun β v => (traceFree (rootAverage ρ β v)).property) A (MulEquiv.refl _) (by omega) hK
  have hdim : (finrank ℂ W.toSubmodule : ℂ) = (Fintype.card ι : ℂ)^2-1 := by
    change (finrank ℂ (TraceZero ι) : ℂ) = _
    rw [finrank_traceZero,Nat.cast_sub (by have := Nat.pow_le_pow_left (show 2 ≤ Fintype.card ι by omega) 2; omega)]
    norm_num
  dsimp only at hspec
  rw [hdim] at hspec
  exact no_odd_psp_binary_point_trace hOdd (by omega) hspec

/-- The fourth-moment-three binary symplectic exclusion uses the actual
symmetric normalized form and either exact dihedral degree. -/
theorem no_psp_binary_socle_of_moment_three_dihedral
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^14 ≤ Fintype.card ι) {w : ℕ} (hw : 6 ≤ w)
    (hD : 3*(Fintype.card ι:ℤ) = (2:ℤ)^w-1 ∨
      3*(Fintype.card ι:ℤ) = (2:ℤ)^(w-1)+1)
    (B : MatUnit ι) (hBS : (B : Mat ι).transpose = (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a : ℕ}
    (hK : LieModel A.simpleSubgroup .PSp a 2 1) : False := by
  have ha := binary_symplectic_rank_at_least_three hK
  by_cases hsmall : a=3
  · subst a
    exact no_psp_binary_rank_three_large_degree ρ (by rw [hm]; norm_num) hd A hK
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) B hB
  have hBS₁ : (B : Mat ι).transpose = (1 : ℂ) • (B : Mat ι) := by rw [one_smul,hBS]
  have : IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ (by omega) B (Or.inl rfl) hBS₁ hB hm
  have hW := one_lt_finrank_formFixedTraceless B (by omega : 3 ≤ Fintype.card ι) (Or.inl rfl) hBS₁
  have hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule := by
    intro F _ _ b β v
    change (traceFree (rootAverage ρ β v)).val ∈ formFixedTraceless B
    apply (mem_formFixedTraceless B _).mpr
    refine ⟨(traceFree _).property, ?_⟩
    have hA : formAdjoint B (rootAverage ρ β v) = rootAverage ρ β v := by
      let u := matrixUnitHom ρ
      have hterm (t : F) : formAdjoint B (ρ (β (spTransvection v t))).val =
          (ρ (β (spTransvection v (-t)))).val := by
        change formAdjoint B (u (β (spTransvection v t)) : Mat ι) =
          (u (β (spTransvection v (-t))) : Mat ι)
        rw [formAdjoint_representation u B hB,←map_inv β,spTransvection_inv]
      unfold rootAverage
      simp only [map_smul,map_sum,hterm]
      congr 1
      exact Function.Bijective.sum_comp (Equiv.neg F).bijective
        (fun t : F => (ρ (β (spTransvection v t))).val)
    let M := rootAverage ρ β v
    change formAdjoint B (M-(Matrix.trace M/(Fintype.card ι:ℂ)) • 1) =
      M-(Matrix.trace M/(Fintype.card ι:ℂ)) • 1
    rw [map_sub,map_smul,formAdjoint_one,show formAdjoint B M = M from hA]
  have hspec := psp_binary_point_trace_cases_of_component ρ hρ W hW hmem A
    (MulEquiv.refl _) (by omega) hK
  have hdim : (finrank ℂ W.toSubmodule : ℂ) =
      (Fintype.card ι:ℂ)*((Fintype.card ι:ℂ)+1)/2-1 :=
    finrank_formFixedTraceless B (by norm_num) hBS₁
  dsimp only at hspec
  rw [hdim] at hspec
  exact no_dihedral_psp_binary_form_trace (by omega) hw hD hspec

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open CFSG.Blueprint SourceFormNormalization NativeResidualAlmostSimple
open NativeFiniteFourthMomentAlmostSimple NativeMultiplicityMoments
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}

/-- Exclusion for the original ordinary dihedral sector image. -/
theorem no_binary_psp_in_ordinary_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 2^14 ≤ d) (hOdd : Odd d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    {a : ℕ} (h : LieModel B.simpleSubgroup .PSp a 2 1) : False := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  exact no_psp_binary_socle_of_moment_two_odd ρ Subtype.val_injective
    (by simpa only [Fintype.card_fin] using hd) (by simpa only [Fintype.card_fin] using hOdd) hM B h

/-- Exclusion for the original normalized orthogonal dihedral sector image. -/
theorem no_binary_psp_in_normalized_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 2^14 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    {w : ℕ} (hw : 6 ≤ w)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s)))
    {a : ℕ} (h : LieModel B.simpleSubgroup .PSp a 2 1) : False := by
  let : Nonempty (Fin d) := index_nonempty s
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
  obtain ⟨T,hTS,hPres⟩ := normalized_symmetric_inverse_tensor s hSym hlt
  exact no_psp_binary_socle_of_moment_three_dihedral ρ (normalizedFormUnitary_injective s)
    (by simpa only [Fintype.card_fin] using hd) hw (by simpa only [Fintype.card_fin] using hD)
    T hTS hPres hM' B h

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
