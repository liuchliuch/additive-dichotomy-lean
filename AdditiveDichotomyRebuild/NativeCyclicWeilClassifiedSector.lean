import AdditiveDichotomyRebuild.NativeCyclicWeilDegreeExclusion
import AdditiveDichotomyRebuild.NativeFiniteLocalMomentSupportedSocles
import AdditiveDichotomyRebuild.NativeFiniteLocalMomentWireAlternating
import AdditiveDichotomyRebuild.NativeDihedralBinaryUnitaryClassified

/-! Actual binary unitary socles on the common cyclic and tetrahedral
Weil degrees, with projective images on the original finite source. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Representation SourceFormNormalization
open NativeWeilFusionCapacity NativeDihedralSocleExtraction
open NativeFiniteLocalMomentDegreesWithPairing NativeTensorAlgebraNormalizerRestriction
open NativeFiniteFourthMomentAlmostSimple
open NativeParityOrthogonalGraph NativeClassTwoOperatorSystemRepresentatives
open NativeCharacteristicPCore NativeFiniteFittingPCore
open NativeMultiplicityMoments
open SmallMomentIrreducibility NativeDyadicMomentDegrees ExactDyadicResonance
open SparseDegreeArithmetic (WeilTypeRestriction)
open CFSG.Blueprint

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {Γ F : Type} [Group Γ] [Fintype Γ] [Field F] [Finite F]

private theorem dimension_cutoff_of_cyclicDegree {cutoff m d : ℕ} {i : Bool}
    (hd : (d:ℝ)=cyclicDegree i m)
    (hLarge : ((max cutoff finiteMomentSocleCutoff : ℕ):ℝ) < cyclicDegree i m) :
    max cutoff finiteMomentSocleCutoff ≤ d := by
  have h : ((max cutoff finiteMomentSocleCutoff : ℕ):ℝ) ≤ (d:ℝ) := by
    rw [hd]
    exact hLarge.le
  exact_mod_cast h

private theorem five_le_finiteMomentSocleCutoff : 5 ≤ finiteMomentSocleCutoff := by
  unfold finiteMomentSocleCutoff
  have h : (2:ℕ)^78 ≤ max (2^78) (max (4*sporadicProjectiveOrderBound) (4*titsProjectiveOrderBound)) :=
    le_max_left _ _
  have h₂ : 5 ≤ (2:ℕ)^78 := by decide
  omega

/-- The nonidentity charge on its actual faithful unitary image. -/
structure CyclicMomentTwoSocle {d : ℕ} (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (m : ℕ) where
  image : AlmostSimpleMomentImage A.range.subtype
  rank_ge : 8 ≤ m
  degree_ge : 5 ≤ d
  lieModel : LieModel image.projectiveGroup.simpleSubgroup .PSU m 2 1
  moment : FiniteMoment.fourthMoment (fun g : A.range => g.val.val) = 2

/-- The identity charge on the actual finite normalized image,
with the invariant invertible tensor on its original coordinates. -/
structure CyclicMomentThreeSocle {d : ℕ} (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (m : ℕ) where
  source : SourceData Γ (Fin d)
  source_eq : source.representation = matrixUnits A
  image : AlmostSimpleMomentImage (normalizedFormUnitary source)
  rank_ge : 8 ≤ m
  degree_ge : 5 ≤ d
  lieModel : LieModel image.projectiveGroup.simpleSubgroup .PSU m 2 1
  moment : FiniteMoment.fourthMoment (fun g : Image source => imageMatrix source g) = 3
  tensor : MatUnit (Fin d)
  tensor_eq : tensor.val.transpose = tensor.val
  preserves : ∀ g : Image source,
    (normalizedFormUnitary source g).val * tensor.val *
      (normalizedFormUnitary source g).val.transpose = tensor.val

/-- A nonidentity charge has its actual projective simple core
at the original logical rank. -/
theorem cyclic_moment_two_socle {cutoff m d : ℕ}
    (remaining : LocalAlmostSimpleRemainingAbove cutoff)
    (hm : 6 ≤ m) (he : Even m)
    (hGood : m ∉ cyclicDegreeExceptions ∅)
    (hd : (d:ℝ)=cyclicDegree false m)
    (hLarge : ((max cutoff finiteMomentSocleCutoff : ℕ):ℝ) < cyclicDegree false m)
    (hNoTwo : ¬ ∃ a : ℕ, cyclicDegree false m = (2:ℝ)^a)
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    (hAlt : BigWireAlternating (sectorImage (matrixUnitHom A)))
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2) :
    Nonempty (CyclicMomentTwoSocle A m) := by
  let L := A.range
  letI : Fintype L := A.fintypeRange
  let ρ := L.subtype
  have hCut := dimension_cutoff_of_cyclicDegree hd hLarge
  have hd5 : 5 ≤ d := five_le_finiteMomentSocleCutoff.trans ((le_max_right _ _).trans hCut)
  have hdc : 2 ≤ Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : L => g.val.val)).symm.trans hM
  have hcores (p : ℕ) (hp : p.Prime) : pCore p L ≤ Subgroup.center L := by
    by_contra hP
    letI : Fact p.Prime := ⟨hp⟩
    let P := pCore p L
    have hn : ¬ IsMulCommutative P := by
      intro h
      letI := h
      exact hP (NativeNormalAbelianScalars.moment_two_normal_abelian_central ρ Subtype.val_injective
        hdc hM' P (fun x y => mul_comm' x y))
    let σ := MultiplicityBellForms.representation (ρ.comp P.subtype)
    letI : IsIrreducible σ := moment_two_nonabelian_normal_p_restriction_irreducible
      ρ Subtype.val_injective hdc hM' P (pCore_isPGroup p L) hn
    obtain ⟨a,_,hpow⟩ := degree_is_prime_power hp (pCore_isPGroup p L) (by omega) σ
    exact cyclic_degree_not_prime_power hm he false hd hNoTwo hp hpow
  obtain ⟨B⟩ := momentTwo_almostSimple_of_central_cores ρ Subtype.val_injective hdc hM' hcores
  have hOdd : ¬ OddBaseWeilDegree .unitary (Fintype.card (Fin d)) := by
    rw [Fintype.card_fin]
    exact cyclic_degree_not_odd_Weil hGood hd
  obtain ⟨r,hr,hModel,hD⟩ := actual_binary_unitary_socle_of_moment_two remaining
    ρ Subtype.val_injective (by simpa only [Fintype.card_fin] using hCut)
    (unitaryMoment_bigAlternating_range A hAlt) hM' B hOdd
  rw [Fintype.card_fin] at hD
  let s := -((-1:ℤ)^r)
  have hR : 3*(d:ℝ)=(2:ℝ)^r+(s:ℝ) := by
    exact_mod_cast (show 3*(d:ℤ)=(2:ℤ)^r+s by simpa only [sub_eq_add_neg] using hD)
  have hKind : WeilTypeRestriction .unitary r s := rfl
  have hEq : cyclicDegree false m = ((2:ℝ)^r+(s:ℝ))/3 := by
    rw [← hd,← hR]
    ring
  have hrm : r = m := (cyclic_binary_degree_forces_type false (by omega) he hKind hEq).1
  subst r
  exact ⟨⟨B,hr,hd5,hModel,hM'⟩⟩

/-- The identity charge yields the actual orthogonal Weil core.
Normalization retains the literal projective image of the original
representation, rather than replacing its source group. -/
theorem cyclic_moment_three_socle {cutoff m d : ℕ}
    (remaining : LocalAlmostSimpleRemainingAbove cutoff)
    (hm : 6 ≤ m) (he : Even m) (hGood : m ∉ cyclicDegreeExceptions ∅)
    (hd : (d:ℝ)=cyclicDegree true m)
    (hLarge : ((max cutoff finiteMomentSocleCutoff : ℕ):ℝ) < cyclicDegree true m)
    (hNoTwo : ¬ ∃ a : ℕ, cyclicDegree true m = (2:ℝ)^a)
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    (hAlt : BigWireAlternating (sectorImage (matrixUnitHom A)))
    (hForm : NormalizedFiniteFormImage A) :
    Nonempty (CyclicMomentThreeSocle A m) := by
  obtain ⟨s,hs,hnd,_,_,_,_,_,hM⟩ := hForm
  let L := Image s
  have hCut := dimension_cutoff_of_cyclicDegree hd hLarge
  have hd5 : 5 ≤ d := five_le_finiteMomentSocleCutoff.trans ((le_max_right _ _).trans hCut)
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let ρ := normalizedFormUnitary s
  have hρ := normalizedFormUnitary_injective s
  have hdc : 5 ≤ Fintype.card (Fin d) := by simpa only [Fintype.card_fin] using hd5
  let U : MatUnit (Fin d) := ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hnd)).unit
  let T : Mat (Fin d) := (U⁻¹ : MatUnit (Fin d)).val
  have hT : T ≠ 0 := (U⁻¹).ne_zero
  have hPres : ∀ g, (ρ g).val*T*(ρ g).val.transpose = T :=
    image_preserves_inverse_tensor s U (IsUnit.unit_spec _)
  have hcores (p : ℕ) (hp : p.Prime) : pCore p L ≤ Subgroup.center L := by
    by_contra hP
    letI : Fact p.Prime := ⟨hp⟩
    let P := pCore p L
    have hn : ¬ IsMulCommutative P := by
      intro h
      letI := h
      exact hP (NativeNormalAbelianScalars.moment_three_normal_abelian_central ρ hρ
        (by omega) T hT hPres hM P (fun x y => mul_comm' x y))
    let σ := MultiplicityBellForms.representation (ρ.comp P.subtype)
    letI : IsIrreducible σ := moment_three_nonabelian_normal_p_restriction_irreducible
      ρ hρ (by omega) T hT hPres hM P (pCore_isPGroup p L) hn
    obtain ⟨a,_,hpow⟩ := degree_is_prime_power hp (pCore_isPGroup p L) (by omega) σ
    exact cyclic_degree_not_prime_power hm he true hd hNoTwo hp hpow
  obtain ⟨B⟩ := momentThree_almostSimple_of_central_cores ρ hρ hdc T hT hPres hM hcores
  have hOdd : ¬ (OddBaseWeilDegree .orthogonal (Fintype.card (Fin d)) ∨
      OddBaseWeilDegree .symplectic (Fintype.card (Fin d))) := by
    rw [Fintype.card_fin]
    rintro (h | h) <;> exact cyclic_degree_not_odd_Weil hGood hd h
  have hAltSource : BigWireAlternating (sectorImage s.representation) := by
    rw [hs]
    exact hAlt
  obtain ⟨r,hr,hModel,hSign,hD⟩ := actual_binary_unitary_socle_of_moment_three remaining
    ρ hρ (by simpa only [Fintype.card_fin] using hCut)
    (normalizedForm_bigAlternating s hAltSource)
    hM T hT hPres B hOdd
  rw [Fintype.card_fin] at hD
  have hrm : r = m := by
    rcases Nat.even_or_odd r with hrEven | hrOdd
    · rw [hrEven.neg_one_pow,mul_one] at hD
      have hR : 3*(d:ℝ)=(2:ℝ)^r+((2:ℤ):ℝ) := by exact_mod_cast hD
      exact (cyclic_binary_degree_forces_type true (by omega) he
        (show WeilTypeRestriction .orthogonal r 2 from ⟨hrEven,rfl⟩)
        (by rw [← hd,← hR]; ring)).1
    · rw [hrOdd.neg_one_pow,mul_neg,mul_one] at hD
      have hR : 3*(d:ℝ)=(2:ℝ)^r+((-2:ℤ):ℝ) := by exact_mod_cast hD
      have hc := (cyclic_binary_degree_forces_type true (by omega) he
        (show WeilTypeRestriction .symplectic r (-2) from ⟨hrOdd,rfl⟩)
        (by rw [← hd,← hR]; ring)).2
      cases hc
  subst r
  have hSym : T.transpose = T := by simpa only [he.neg_one_pow,one_smul] using hSign
  exact ⟨⟨s,hs,B,hr,hd5,hModel,hM,U⁻¹,hSym,hPres⟩⟩

theorem CyclicMomentTwoSocle.classified {m d : ℕ} {A : Γ →* Matrix.unitaryGroup (Fin d) ℂ}
    (B : CyclicMomentTwoSocle A m) (hF : Nat.card F = 4)
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2) :
    Nonempty (ClassifiedSector F (projectivize (MultiplicityBellForms.representation A)) m) := by
  exact ordinary_dihedral_unitary_classified hF (by have := B.degree_ge; omega) B.rank_ge A
    (Representation.Equiv.refl _) hM B.image.projectiveGroup B.lieModel

theorem CyclicMomentThreeSocle.classified {m d : ℕ} {A : Γ →* Matrix.unitaryGroup (Fin d) ℂ}
    (W : CyclicMomentThreeSocle A m) (hF : Nat.card F = 4) :
    Nonempty (ClassifiedSector F (projectivize (MultiplicityBellForms.representation A)) m) := by
  let s := W.source
  let L := Image s
  let ρ := normalizedFormUnitary s
  have hρ := normalizedFormUnitary_injective s
  have hd5 := W.degree_ge
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hM : FiniteMoment.fourthMoment (fun g : L => (ρ g).val) = 3 := W.moment
  letI : IsIrreducible (MultiplicityBellForms.representation ρ) :=
    isIrreducible_of_fourthMoment_lt_four (matrixUnits ρ) (fun g => (ρ g).property.1)
      (by change FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4; rw [hM]; norm_num)
  let p := projectivize (MultiplicityBellForms.representation ρ)
  have hk : p.ker = Subgroup.center L := projectivize_ker_eq_center (by omega) ρ hρ
  let E := (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    ((QuotientGroup.quotientKerEquivRange p).trans
      (MulEquiv.subgroupCongr (normalized_form_projectivize_range_eq A s W.source_eq).symm))
  exact binary_unitary_classified_of_projective_equiv hF W.rank_ge E W.image.projectiveGroup W.lieModel

theorem cyclic_moment_two_classified {cutoff m d : ℕ}
    (remaining : LocalAlmostSimpleRemainingAbove cutoff) (hF : Nat.card F = 4)
    (hm : 6 ≤ m) (he : Even m)
    (hGood : m ∉ cyclicDegreeExceptions ∅)
    (hd : (d:ℝ)=cyclicDegree false m)
    (hLarge : ((max cutoff finiteMomentSocleCutoff : ℕ):ℝ) < cyclicDegree false m)
    (hNoTwo : ¬ ∃ a : ℕ, cyclicDegree false m = (2:ℝ)^a)
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    (hAlt : BigWireAlternating (sectorImage (matrixUnitHom A)))
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2) :
    Nonempty (ClassifiedSector F (projectivize (MultiplicityBellForms.representation A)) m) := by
  obtain ⟨B⟩ := cyclic_moment_two_socle remaining hm he hGood hd hLarge hNoTwo A hAlt hM
  exact B.classified hF hM

theorem cyclic_moment_three_classified {cutoff m d : ℕ}
    (remaining : LocalAlmostSimpleRemainingAbove cutoff) (hF : Nat.card F = 4)
    (hm : 6 ≤ m) (he : Even m)
    (hGood : m ∉ cyclicDegreeExceptions ∅)
    (hd : (d:ℝ)=cyclicDegree true m)
    (hLarge : ((max cutoff finiteMomentSocleCutoff : ℕ):ℝ) < cyclicDegree true m)
    (hNoTwo : ¬ ∃ a : ℕ, cyclicDegree true m = (2:ℝ)^a)
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    (hAlt : BigWireAlternating (sectorImage (matrixUnitHom A)))
    (hForm : NormalizedFiniteFormImage A) :
    Nonempty (ClassifiedSector F (projectivize (MultiplicityBellForms.representation A)) m) := by
  obtain ⟨B⟩ := cyclic_moment_three_socle remaining hm he hGood hd hLarge hNoTwo A hAlt hForm
  exact B.classified hF

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
