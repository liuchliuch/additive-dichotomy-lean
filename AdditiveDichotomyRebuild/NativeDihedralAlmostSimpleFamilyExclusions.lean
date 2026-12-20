import AdditiveDichotomyRebuild.NativeDihedralSuzukiSporadic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddTits

/-! Transfer the finite family exclusions to the actual almost-simple
images constructed in the dihedral obstruction. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly NativeBulkMultiplicityRigidity FiniteTowerPreparation
open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple
open NativeMultiplicityMoments Representation FiniteCharacterMultiplicity
open CFSG.Blueprint
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- At a sufficiently large physical width, the projective socles of
the actual ordinary or normalized fourth-moment images lie outside these
three families of Axiom CFSG's catalog. -/
def NoSuzukiSporadicTits (K : Type) [Group K] : Prop :=
  (¬ ∃ p f : ℕ, SuzukiModel K p f) ∧
  (¬ NativeSporadic.SporadicRep K) ∧
  (¬ ∃ p f : ℕ, ReeTitsModel K .Tits p f)

variable {Γ : Type} [Group Γ] [Fintype Γ]

/-- The actual sector data with the permitted finite simple socles
restricted, in the original ordinary and normalized coordinates. -/
def AlmostSimpleSectorOutsideSuzukiSporadicTits {M : Type}
    [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ Γ M) : Prop :=
  ∃ d : ℕ, 5 ≤ d ∧ ∃ A : Γ →* Matrix.unitaryGroup (Fin d) ℂ,
    Nonempty (Representation.Equiv ρ (MultiplicityBellForms.representation A)) ∧
    ((FiniteMoment.fourthMoment (fun g => (A g).val) = 2 ∧
      ∃ B : AlmostSimpleMomentImage A.range.subtype,
        NoSuzukiSporadicTits B.projectiveGroup.simpleSubgroup) ∨
    (FiniteMoment.fourthMoment (fun g => (A g).val) = 3 ∧
      ∃ s : SourceFormNormalization.SourceData Γ (Fin d), s.representation = matrixUnits A ∧
        FiniteMoment.IsSymmetricForm s.form ∧
        Set.range (fun a : SourceFormNormalization.Image s =>
          FiniteFormExtension.projectiveClass (SourceFormNormalization.imageRepresentation s a)) =
          Set.range (fun g : Γ => FiniteFormExtension.projectiveClass (matrixUnits A g)) ∧
        ∃ B : AlmostSimpleMomentImage (normalizedFormUnitary s),
          NoSuzukiSporadicTits B.projectiveGroup.simpleSubgroup))

private theorem no_tits_of_moment_ordinary {d : ℕ}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    (hd : 4 * titsProjectiveOrderBound < d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range)) :
    ¬ ∃ p f : ℕ, ReeTitsModel B.simpleSubgroup .Tits p f := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  have hM : FiniteMoment.fourthMoment (fun g : A.range => g.val.val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (A.range.subtype g).val) < 4 := by
    rw [show FiniteMoment.fourthMoment (fun g => (A.range.subtype g).val) = 2 from hM]
    norm_num
  rintro ⟨p, f, h⟩
  exact no_tits_socle_of_small_fourth_moment A.range.subtype hlt
    (by simpa only [Fintype.card_fin] using hd) B (MulEquiv.refl _) h

private theorem no_tits_of_moment_normalized {d : ℕ}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    (hd : 4 * titsProjectiveOrderBound < d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceFormNormalization.SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (B : AlmostSimpleData (SourceFormNormalization.Image s ⧸
      Subgroup.center (SourceFormNormalization.Image s))) :
    ¬ ∃ p f : ℕ, ReeTitsModel B.simpleSubgroup .Tits p f := by
  let ρ := normalizedFormUnitary s
  have hM := SourceFormNormalization.image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
  rintro ⟨p, f, h⟩
  exact no_tits_socle_of_small_fourth_moment ρ hlt
    (by simpa only [Fintype.card_fin] using hd) B (MulEquiv.refl _) h

/-- One common cutoff suffices for the physical widths of all the sectors. -/
def dihedralFiniteFamilyWidthCutoff : ℕ :=
  6 * max (max 262144 (4 * sporadicProjectiveOrderBound + 1)) (4 * titsProjectiveOrderBound + 1)

private theorem momentData_exclude_families {M : Type}
    [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ Γ M)
    {n : ℕ} (hn : dihedralFiniteFamilyWidthCutoff ≤ n)
    (hdegree : ∀ (d : ℕ) (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ),
      Representation.Equiv ρ (MultiplicityBellForms.representation A) →
      Odd d ∧ 2 ^ n ≤ 6 * d)
    (hm : AlmostSimpleSectorFourthMoments ρ) :
    AlmostSimpleSectorOutsideSuzukiSporadicTits ρ := by
  obtain ⟨d, hd, A, ⟨E⟩, hM⟩ := hm
  obtain ⟨ho, hdim⟩ := hdegree d A E
  let S := max 262144 (4 * sporadicProjectiveOrderBound + 1)
  let T := 4 * titsProjectiveOrderBound + 1
  have hn' : 6 * max S T ≤ n := hn
  have hS : 6 * S ≤ n := (Nat.mul_le_mul_left 6 (le_max_left S T)).trans hn'
  have hT : 6 * T ≤ n := (Nat.mul_le_mul_left 6 (le_max_right S T)).trans hn'
  obtain ⟨hSuz, hSpo⟩ := dihedralSuzukiSporadic_width_cutoff hS hdim
  have htits : 4 * titsProjectiveOrderBound < d := by
    have hn₂ := Nat.lt_two_pow_self (n := n)
    dsimp [T] at hT
    omega
  refine ⟨d, hd, A, ⟨E⟩, ?_⟩
  rcases hM with ⟨h₂, ⟨B⟩⟩ | ⟨h₃, s, hs, hsym, hclasses, ⟨B⟩⟩
  · obtain ⟨hSuz', hSpo'⟩ := no_suzuki_or_sporadic_in_ordinary_sector_image A ho hSuz hSpo h₂
      B.projectiveGroup
    exact Or.inl ⟨h₂, B, hSuz', hSpo', no_tits_of_moment_ordinary A htits h₂ B.projectiveGroup⟩
  · obtain ⟨hSuz', hSpo'⟩ := no_suzuki_or_sporadic_in_normalized_sector_image A ho hSuz hSpo h₃ s hs
      B.projectiveGroup
    exact Or.inr ⟨h₃, s, hs, hsym, hclasses, B, hSuz', hSpo',
      no_tits_of_moment_normalized A htits h₃ s hs B.projectiveGroup⟩

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)

/-- The local dihedral sector used in the obstruction has an
almost-simple fourth-moment image outside the indicated CFSG families. -/
theorem preparedDihedralLocal_outside_suzuki_sporadic_tits
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {n : ℕ} (hn : dihedralFiniteFamilyWidthCutoff ≤ n) (hn₀ : 0 < n) (he : Even n)
    (i : Fin 3) [Fintype (widthGroup (preparedLibrary G) n)]
    (hM : AlmostSimpleSectorFourthMoments (preparedDihedralLocalAction G hf hm e n i)) :
    AlmostSimpleSectorOutsideSuzukiSporadicTits (preparedDihedralLocalAction G hf hm e n i) :=
  momentData_exclude_families _ hn
    (fun _ A E => preparedDihedralLocal_odd_degree_bound G hf hm e hn₀ he i A E) hM

abbrev dihedralPairedCarrier
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) (k : ℕ) (i : Fin 3) :=
  let R := physicalRepresentation (characterLift (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm)) k
  let τ := nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) e i
  IntertwiningMap τ (R.tprod R)

/-- The original paired dihedral action at width (k+k) satisfies the
same finite exclusions in its actual moment image. -/
theorem preparedDihedralPaired_outside_suzuki_sporadic_tits
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {k : ℕ} (hk : dihedralFiniteFamilyWidthCutoff ≤ k + k) (hk₀ : 0 < k)
    (i : Fin 3) [Fintype (widthGroup (preparedLibrary G) (k + k))]
    (hM : AlmostSimpleSectorFourthMoments (Γ := widthGroup (preparedLibrary G) (k + k))
      (M := dihedralPairedCarrier G hf hm e k i) (preparedDihedralPairedAction G hf hm e k i)) :
    AlmostSimpleSectorOutsideSuzukiSporadicTits (Γ := widthGroup (preparedLibrary G) (k + k))
      (M := dihedralPairedCarrier G hf hm e k i) (preparedDihedralPairedAction G hf hm e k i) :=
  momentData_exclude_families _ hk
    (fun _ A E => preparedDihedralPaired_odd_degree_bound G hf hm e hk₀ i A E) hM

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
