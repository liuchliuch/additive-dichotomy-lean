import AdditiveDichotomyRebuild.NativeDihedralPSUForm
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpFourEvenPointSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpFourEvenArithmetic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixedIrreducible

/-! Even extension-field symplectic socles of rank two are
excluded in both original dihedral sectors by the actual point-projector
spectrum and the two literal sector degrees. -/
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

/-- The fourth-moment-two exclusion for rank two over an
even extension field. -/
theorem no_psp_four_even_socle_of_moment_two_dihedral
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hOdd : Odd (Fintype.card ι))
    {w : ℕ} (hw : 7 ≤ w)
    (hD : 3*(Fintype.card ι:ℤ) = (2:ℤ)^w-1 ∨
      3*(Fintype.card ι:ℤ) = (2:ℤ)^(w-1)+1)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {f : ℕ} (hf : 2 ≤ f)
    (hK : LieModel A.simpleSubgroup .PSp 2 2 f) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have : IsIrreducible W.toRepresentation := traceZero_irreducible ρ (by omega) hm
  have hW : 2 < finrank ℂ W.toSubmodule := by
    change 2 < finrank ℂ (TraceZero ι)
    rw [finrank_traceZero]
    have h := Nat.pow_le_pow_left (show 2 ≤ Fintype.card ι by omega) 2
    omega
  have hspec := psp_four_even_point_trace_cases_of_component ρ hρ hOdd W hW
    (fun β v => (traceFree (rootAverage ρ β v)).property) A (MulEquiv.refl _) hf hK
  have hdim : (finrank ℂ W.toSubmodule : ℂ) = (Fintype.card ι : ℂ)^2-1 := by
    change (finrank ℂ (TraceZero ι) : ℂ) = _
    rw [finrank_traceZero,Nat.cast_sub (by have := Nat.pow_le_pow_left (show 2 ≤ Fintype.card ι by omega) 2; omega)]
    norm_num
  dsimp only at hspec
  rw [hdim] at hspec
  apply no_dihedral_even_psp_four_scaled_trace hf hw hD ((Fintype.card ι:ℤ)^2) 1
    (Or.inl ⟨rfl,rfl⟩)
  simpa only [Int.cast_pow,Int.cast_natCast,Int.cast_one,div_one] using hspec

/-- The fourth-moment-three exclusion for the actual normalized form
over even extension fields in symplectic rank two. -/
theorem no_psp_four_even_socle_of_moment_three_dihedral
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (hOdd : Odd (Fintype.card ι)) {w : ℕ} (hw : 7 ≤ w)
    (hD : 3*(Fintype.card ι:ℤ) = (2:ℤ)^w-1 ∨
      3*(Fintype.card ι:ℤ) = (2:ℤ)^(w-1)+1)
    (B : MatUnit ι) (hBS : (B : Mat ι).transpose = (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {f : ℕ} (hf : 2 ≤ f)
    (hK : LieModel A.simpleSubgroup .PSp 2 2 f) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) B hB
  have hBS₁ : (B : Mat ι).transpose = (1 : ℂ) • (B : Mat ι) := by rw [one_smul,hBS]
  have : IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ (by omega) B (Or.inl rfl) hBS₁ hB hm
  have hdim : (finrank ℂ W.toSubmodule : ℂ) =
      (Fintype.card ι:ℂ)*((Fintype.card ι:ℂ)+1)/2-1 :=
    finrank_formFixedTraceless B (by norm_num) hBS₁
  have hW : 2 < finrank ℂ W.toSubmodule := by
    have hc : 2*((finrank ℂ W.toSubmodule:ℂ)+1)=(Fintype.card ι:ℂ)*((Fintype.card ι:ℂ)+1) := by
      rw [hdim]
      ring
    have he : 2*(finrank ℂ W.toSubmodule+1)=Fintype.card ι*(Fintype.card ι+1) := by
      exact_mod_cast hc
    have hmin : 3*4 ≤ Fintype.card ι*(Fintype.card ι+1) :=
      Nat.mul_le_mul hd (Nat.succ_le_succ hd)
    omega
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
  have hspec := psp_four_even_point_trace_cases_of_component ρ hρ hOdd W hW hmem A
    (MulEquiv.refl _) hf hK
  dsimp only at hspec
  rw [hdim] at hspec
  apply no_dihedral_even_psp_four_scaled_trace hf hw hD
    ((Fintype.card ι:ℤ)*((Fintype.card ι:ℤ)+1)) 2 (Or.inr ⟨rfl,rfl⟩)
  simpa only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one,Int.cast_ofNat] using hspec

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open CFSG.Blueprint SourceFormNormalization NativeResidualAlmostSimple
open NativeFiniteFourthMomentAlmostSimple NativeMultiplicityMoments
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}

/-- Exclusion for the original ordinary dihedral sector image. -/
theorem no_four_even_psp_in_ordinary_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 2 ≤ d) (hOdd : Odd d)
    {w : ℕ} (hw : 7 ≤ w)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    {f : ℕ} (hf : 2 ≤ f)
    (h : LieModel B.simpleSubgroup .PSp 2 2 f) : False := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  exact no_psp_four_even_socle_of_moment_two_dihedral ρ Subtype.val_injective
    (by simpa only [Fintype.card_fin] using hd) (by simpa only [Fintype.card_fin] using hOdd)
    hw (by simpa only [Fintype.card_fin] using hD) hM B hf h

/-- Exclusion for the original normalized orthogonal dihedral sector image. -/
theorem no_four_even_psp_in_normalized_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 3 ≤ d) (hOdd : Odd d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    {w : ℕ} (hw : 7 ≤ w)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s)))
    {f : ℕ} (hf : 2 ≤ f)
    (h : LieModel B.simpleSubgroup .PSp 2 2 f) : False := by
  let : Nonempty (Fin d) := index_nonempty s
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
  obtain ⟨T,hTS,hPres⟩ := normalized_symmetric_inverse_tensor s hSym hlt
  exact no_psp_four_even_socle_of_moment_three_dihedral ρ (normalizedFormUnitary_injective s)
    (by simpa only [Fintype.card_fin] using hd) (by simpa only [Fintype.card_fin] using hOdd)
    hw (by simpa only [Fintype.card_fin] using hD) T hTS hPres hM' B hf h

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
