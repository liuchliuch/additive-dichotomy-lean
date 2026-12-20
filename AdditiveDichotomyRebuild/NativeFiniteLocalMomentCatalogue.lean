import AdditiveDichotomyRebuild.NativeFiniteLocalMomentSupportedSocles
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreCatalogue
import AdditiveDichotomyRebuild.NativeExceptionalWireAlternating

/-! Axiom's catalogue turns the remaining complex moment question into
questions about the actual representation of each remaining Lie model. -/
namespace AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing

open CFSG.Blueprint CFSG.Open NativeExtraspecialOperatorBasis NativeResidualAlmostSimple
open NativeFiniteFourthMomentAlmostSimple NativeDihedralSocleExtraction NativePauliRankThreeCore
open NativeDyadicMomentDegrees SparseDegreeArithmetic
open NativeClassTwoOperatorSystemRepresentatives NativeParityOrthogonalGraph
open CFSG.LocalAnalysis.ComponentInitial (SchreierFor)
open CFSG.ComponentClassification.OuterAutomorphisms (Outer perfect_action_inner)

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The exclusion of nonclassical Lie socles for faithful representations
of dimension at least `cutoff`, under the stated wire, moment, and socle
hypotheses. The two cases distinguish the unitary and invariant-form
conditions. -/
structure RemainingLieMomentCasesAbove (cutoff : ℕ) : Prop where
  unitary : ∀ {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ), Function.Injective ρ → cutoff ≤ Fintype.card ι →
    BigWireAlternating (sectorImage (matrixUnitHom ρ)) →
    FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 → (A : AlmostSimpleMomentImage ρ) →
    GeneralMomentSocleExclusions A.projectiveGroup.simpleSubgroup →
    (∀ n, ¬ LieModel A.projectiveGroup.simpleSubgroup .PSU n 2 1) →
    ∀ (t : StatedLieTag) (n p f : ℕ), t ∉ classicalTags →
    LieModel A.projectiveGroup.simpleSubgroup t n p f → False
  form : ∀ {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ), Function.Injective ρ → cutoff ≤ Fintype.card ι →
    BigWireAlternating (sectorImage (matrixUnitHom ρ)) →
    FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 →
    ∀ T : Mat ι, T ≠ 0 → (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) →
    (A : AlmostSimpleMomentImage ρ) → GeneralMomentSocleExclusions A.projectiveGroup.simpleSubgroup →
    (∀ n, ¬ LieModel A.projectiveGroup.simpleSubgroup .PSU n 2 1) →
    ∀ (t : StatedLieTag) (n p f : ℕ), t ∉ classicalTags →
    LieModel A.projectiveGroup.simpleSubgroup t n p f → False

private theorem remaining_lie_parameters {S : Type} [Group S]
    (H : GeneralMomentSocleExclusions S) (hU : ∀ n, ¬ LieModel S .PSU n 2 1)
    {t : StatedLieTag} {n p f : ℕ} (h : LieModel S t n p f) :
    t ∉ classicalTags := by
  intro hcl
  have had := h.admissible
  cases t with
  | PSL =>
    have hn : 2 ≤ n := had.2.2.1
    by_cases h₂ : n = 2
    · subst n
      exact H.rankOneLinear p f h
    · exact H.higherLinear n p f (by omega) h
  | PSU =>
    have hn : 3 ≤ n := had.2.2.1
    by_cases h₃ : n = 3
    · subst n
      exact H.rankOneUnitary p f h
    · by_cases hp : p = 2
      · subst p
        by_cases hf : f = 1
        · subst f
          exact hU n h
        · have hf' := had.2.1
          exact H.higherEvenUnitaryExtension n f (by omega) (by omega) h
      · exact H.higherOddUnitary n p f (by omega) hp h
  | PSp =>
    by_cases hp : p = 2
    · subst p
      exact H.evenSymplectic n f h
    · exact H.oddSymplectic n p f hp h
  | POmegaOdd => exact H.oddOrthogonal n p f h
  | POmegaPlus =>
    by_cases hp : p=2
    · subst p
      exact H.evenOrthogonal true n f h
    · exact H.oddFieldEvenOrthogonal true n p f hp h
  | POmegaMinus =>
    by_cases hp : p=2
    · subst p
      exact H.evenOrthogonal false n f h
    · exact H.oddFieldEvenOrthogonal false n p f hp h
  | G2 | F4 | E6 | E7 | E8 | twistedE6 | trialityD4 | twistedB2 | twistedG2 | twistedF4 | Tits =>
    simp [classicalTags] at hcl

private theorem actual_lie_candidate_of_catalogue
    (classify : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    {Q : Type} [Group Q] [Finite Q] (A : AlmostSimpleData Q)
    (h : GeneralMomentSocleExclusions A.simpleSubgroup) :
    ∃ (t : StatedLieTag) (n p f : ℕ), LieModel A.simpleSubgroup t n p f := by
  letI := A.simple
  rcases classify A.simpleSubgroup with ⟨p,_,⟨e⟩⟩ | ⟨n,_,en⟩ | hClassical | hException | hSporadic
  · exact (A.nonabelian (IsMulCommutative.of_comm fun x y => by
      apply e.injective
      rw [map_mul,map_mul,mul_comm])).elim
  · exact (h.alternating n en).elim
  · exact lie_model_of_catalogue_classical_or_exceptional (Or.inl hClassical)
  · exact lie_model_of_catalogue_classical_or_exceptional (Or.inr hException)
  · exact (h.sporadic hSporadic).elim

/-- Apply the catalogue only to the actual simple socle of the original
faithful almost-simple finite image. -/
theorem local_almostSimple_remaining_of_catalogue
    (classify : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    {cutoff : ℕ} (C : RemainingLieMomentCasesAbove cutoff) : LocalAlmostSimpleRemainingAbove cutoff := by
  constructor
  · intro G ι _ _ _ _ ρ hρ hd hAlt hm A H hU
    obtain ⟨t,n,p,f,h⟩ := actual_lie_candidate_of_catalogue classify A.projectiveGroup H
    exact C.unitary ρ hρ hd hAlt hm A H hU t n p f (remaining_lie_parameters H hU h) h
  · intro G ι _ _ _ _ ρ hρ hd hAlt hm T hT hPr A H hU
    obtain ⟨t,n,p,f,h⟩ := actual_lie_candidate_of_catalogue classify A.projectiveGroup H
    exact C.form ρ hρ hd hAlt hm T hT hPr A H hU t n p f (remaining_lie_parameters H hU h) h

private theorem actual_wire_alternating_in_socle
    (classify : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (schreier : SchreierFor Catalog)
    {Q : Type} [Group Q] [Finite Q] (B : AlmostSimpleData Q)
    (hQ : BigWireAlternating Q) :
    BigWireAlternating B.simpleSubgroup := by
  letI : B.simpleSubgroup.Normal := B.minimalNormal.1
  letI : IsSimpleGroup B.simpleSubgroup := B.simple
  have hNon : ∃ x y : B.simpleSubgroup, x*y ≠ y*x := by
    by_contra! h
    exact B.nonabelian (IsMulCommutative.of_comm h)
  letI : Group.IsSolvable (Outer B.simpleSubgroup) :=
    schreier B.simpleSubgroup hNon (classify B.simpleSubgroup)
  obtain ⟨a,ha⟩ := hQ
  let D := alternatingGroup (Fin wireAlternatingCutoff)
  letI : Group.IsPerfect D :=
    ⟨commutator_alternatingGroup_eq_top (by rw [Nat.card_fin]; decide)⟩
  let c := MulAut.conjNormal (H := B.simpleSubgroup)
  have hMem (x : D) : a x ∈ B.simpleSubgroup := by
    obtain ⟨y,hy⟩ := perfect_action_inner (c.comp a) x
    have he : c y.val = MulAut.conj y := by
      ext z
      rfl
    have hx : a x = y.val := B.conjugation_injective (hy.trans he.symm)
    exact hx.symm ▸ y.property
  exact ⟨a.codRestrict B.simpleSubgroup hMem,fun _ _ h => ha (congrArg Subtype.val h)⟩

/-- The actual wires exclude every remaining exceptional family.
Schreier puts the perfect alternating subgroup inside the actual socle. -/
theorem remaining_lie_moment_cases_of_wire_alternating
    (classify : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (schreier : SchreierFor Catalog) : RemainingLieMomentCasesAbove 2 := by
  constructor
  · intro G ι _ _ _ _ ρ hρ hd hAlt hm A _ _ t n p f hRest h
    letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact no_bigWireAlternating_exceptional_lieModel hRest h
      (actual_wire_alternating_in_socle classify schreier A.projectiveGroup
        (bigWireAlternating_projective_quotient ρ hρ (by rw [hm]; norm_num) hAlt))
  · intro G ι _ _ _ _ ρ hρ hd hAlt hm T hT hPr A _ _ t n p f hRest h
    letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact no_bigWireAlternating_exceptional_lieModel hRest h
      (actual_wire_alternating_in_socle classify schreier A.projectiveGroup
        (bigWireAlternating_projective_quotient ρ hρ (by rw [hm]; norm_num) hAlt))

end
end AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing
