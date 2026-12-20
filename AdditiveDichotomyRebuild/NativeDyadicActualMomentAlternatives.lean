import AdditiveDichotomyRebuild.NativeParityCrossCorePaulis
import AdditiveDichotomyRebuild.NativeDihedralOddFormMoment

/-! In dyadic degree the actual moment image has the literal Pauli system
or an almost-simple projective image. Both branches use the original
source matrices and their finite ordinary or form-normalized image. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open GateSemantics NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeParitySymplecticRefinements QuadraticMap
open NativeCharacteristicPCore NativeFiniteFittingPCore NativeClassTwoOperatorSystemRepresentatives
open SourceFormNormalization NativeMultiplicityMoments NativeDihedralSocleExtraction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {Γ ι : Type} [Group Γ] [Fintype Γ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {d : ℕ}

local instance dyadicMomentPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance dyadicMomentBinaryLabel : Fact (∀ p : Label d, p*p = 1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd
    (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

/-- The original action contains and normalizes the standard-coordinate
Pauli system constructed from its actual two-core. -/
def HasLiteralPauliSystem (d : ℕ) (u : Γ →* NativeExtraspecialOperatorBasis.MatUnit ι) : Prop :=
  ∃ s : System (Label d) ι,
    (∀ p, labelProjective s p ∈ sectorImage u) ∧
    (∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)) ∧
    ∀ p q : Label d, binaryValue s p q = polar (hyperbolicForm d) p.toAdd q.toAdd

omit [DecidableEq ι] [Nonempty ι] in
private theorem prime_ne_two_not_dvd_card (a : ι ≃ Bits d) {p : ℕ}
    (hp : p.Prime) (h₂ : p ≠ 2) : ¬ p ∣ Fintype.card ι := by
  rw [Fintype.card_congr a,show Fintype.card (Bits d) = 2^d by simp [Bits,Bit]]
  intro h
  exact h₂ ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one)

/-- A faithful ordinary moment-two image on any dyadic coordinate type
has either its actual literal Pauli system or an almost-simple quotient. -/
theorem dyadic_moment_two_literal_paulis_or_almostSimple
    (A : Γ →* Matrix.unitaryGroup ι ℂ) (a : ι ≃ Bits d) (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2) :
    HasLiteralPauliSystem d (matrixUnits A) ∨ Nonempty (AlmostSimpleMomentImage A.range.subtype) := by
  let L := A.range
  let _ : Fintype L := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := L.subtype
  have hρ : Function.Injective ρ := Subtype.val_injective
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : L => g.val.val)).symm.trans hm
  by_cases h₂ : pCore 2 L ≤ Subgroup.center L
  · right
    apply momentTwo_almostSimple_of_central_cores ρ hρ hd hM
    intro p hp
    by_cases h : p = 2
    · subst p
      exact h₂
    · let _ : Fact p.Prime := ⟨hp⟩
      exact (moment_two_pCore_central_cyclic_of_not_dvd ρ hρ hd hM
        (prime_ne_two_not_dvd_card a hp h)).1
  · left
    obtain ⟨s,hs,hpair⟩ := moment_two_noncentral_core_literal_paulis ρ hρ a hd hM h₂
    have he : sectorImage (matrixUnits A) = sectorImage (matrixUnitHom ρ) := by
      ext x
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨A.rangeRestrict g,rfl⟩
      · rintro ⟨g,rfl⟩
        obtain ⟨y,rfl⟩ := A.rangeRestrict_surjective g
        exact ⟨y,rfl⟩
    obtain ⟨hP,hN⟩ := original_sector_contains_and_normalizes_core_paulis ρ (matrixUnits A)
      he (pCore 2 L) s hs
    exact ⟨s,hP,hN,hpair⟩

/-- The form-normalized finite image preserves precisely the original
projective classes also in the subgroup-valued projective quotient. -/
private theorem sectorImage_eq_normalizedForm (A : Γ →* Matrix.unitaryGroup ι ℂ)
    (s : SourceData Γ ι) (hs : s.representation = matrixUnits A) :
    sectorImage (matrixUnits A) = sectorImage (matrixUnitHom (normalizedFormUnitary s)) := by
  have hnorm (g : Image s) :
      matrixUnitHom (normalizedFormUnitary s) g = imageRepresentation s g := Units.ext rfl
  have he := image_projective_image s
  rw [hs] at he
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    have hg : FiniteFormExtension.projectiveClass (matrixUnits A g) ∈
        Set.range (fun y : Image s => FiniteFormExtension.projectiveClass (imageRepresentation s y)) :=
      he.symm ▸ ⟨g,rfl⟩
    obtain ⟨y,hy⟩ := hg
    refine ⟨y,?_⟩
    simp only [MonoidHom.comp_apply, hnorm]
    exact (project_eq_iff _ _).mpr (Quotient.exact hy)
  · rintro ⟨y,rfl⟩
    have hy : FiniteFormExtension.projectiveClass (imageRepresentation s y) ∈
        Set.range (fun g : Γ => FiniteFormExtension.projectiveClass (matrixUnits A g)) :=
      he ▸ ⟨y,rfl⟩
    obtain ⟨g,hg⟩ := hy
    refine ⟨g,?_⟩
    simp only [MonoidHom.comp_apply, hnorm]
    exact (project_eq_iff _ _).mpr (Quotient.exact hg)

/-- The same alternative holds for the actual normalized form image.
The almost-simple case retains the source form and its projective image. -/
theorem dyadic_moment_three_literal_paulis_or_almostSimple
    (A : Γ →* Matrix.unitaryGroup ι ℂ) (a : ι ≃ Bits d) (hd : 5 ≤ Fintype.card ι)
    (hF : NormalizedFiniteFormImage A) :
    HasLiteralPauliSystem d (matrixUnits A) ∨
      ∃ s : SourceData Γ ι, s.representation = matrixUnits A ∧
        FiniteMoment.IsNondegenerateForm s.form ∧
        (FiniteMoment.IsSymmetricForm s.form ∨ FiniteMoment.IsSkewSymmetricForm s.form) ∧
        sectorImage (matrixUnits A) = sectorImage (matrixUnitHom (normalizedFormUnitary s)) ∧
        Nonempty (AlmostSimpleMomentImage (normalizedFormUnitary s)) := by
  obtain ⟨s,hs,hn,ht,_,_,_,_,hM⟩ := hF
  let ρ := normalizedFormUnitary s
  have hρ := normalizedFormUnitary_injective s
  have hU : IsUnit s.form :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  let B := hU.unit
  let T : Matrix ι ι ℂ := (B⁻¹ : (Matrix ι ι ℂ)ˣ).val
  have hT : ∀ g : Image s, (ρ g).val * T * (ρ g).val.transpose = T :=
    image_preserves_inverse_tensor s B hU.unit_spec
  have hproj := sectorImage_eq_normalizedForm A s hs
  by_cases h₂ : pCore 2 (Image s) ≤ Subgroup.center (Image s)
  · right
    refine ⟨s,hs,hn,ht,hproj,?_⟩
    apply momentThree_almostSimple_of_central_cores ρ hρ hd T (B⁻¹).ne_zero hT hM
    intro p hp
    by_cases h : p = 2
    · subst p
      exact h₂
    · let _ : Fact p.Prime := ⟨hp⟩
      rw [moment_three_odd_pCore_eq_bot ρ hρ (by omega) T (B⁻¹).ne_zero hT hM h]
      exact bot_le
  · left
    obtain ⟨P,hP,hpair⟩ := moment_three_noncentral_core_literal_paulis
      ρ hρ a (by omega) T (B⁻¹).ne_zero hT hM h₂
    obtain ⟨hA,hN⟩ := original_sector_contains_and_normalizes_core_paulis ρ (matrixUnits A)
      hproj (pCore 2 (Image s)) P hP
    exact ⟨P,hA,hN,hpair⟩

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
