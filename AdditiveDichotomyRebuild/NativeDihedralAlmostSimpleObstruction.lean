import AdditiveDichotomyRebuild.NativeDihedralOddFormMoment

/-! Only the necessary finite classification of actual almost-simple
fourth-moment images is left as input to the original dihedral branch. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly NativeBulkMultiplicityRigidity FiniteTowerPreparation
open FiniteCharacterMultiplicity Representation SparseDegreeArithmetic Filter
open TensorProduct NativeWeilFusionCapacity
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The actual finite matrix action, with either a unitary almost-simple
image or its orthogonal normalization with the same projective classes. -/
def AlmostSimpleSectorFourthMoments {Γ M : Type} [Group Γ] [Fintype Γ]
    [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ Γ M) : Prop :=
  ∃ d : ℕ, 5 ≤ d ∧ ∃ A : Γ →* Matrix.unitaryGroup (Fin d) ℂ,
    Nonempty (Representation.Equiv ρ (MultiplicityBellForms.representation A)) ∧
    ((FiniteMoment.fourthMoment (fun g => (A g).val) = 2 ∧
        Nonempty (AlmostSimpleMomentImage A.range.subtype)) ∨
      (FiniteMoment.fourthMoment (fun g => (A g).val) = 3 ∧ OrthogonalAlmostSimpleMomentImage A))

private theorem AlmostSimpleSectorFourthMoments.ofEquiv {Γ M N : Type} [Group Γ] [Fintype Γ]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {ρ : Representation ℂ Γ M} {σ : Representation ℂ Γ N}
    (E : Representation.Equiv ρ σ) (h : AlmostSimpleSectorFourthMoments σ) :
    AlmostSimpleSectorFourthMoments ρ := by
  obtain ⟨d, hd, A, ⟨C⟩, hA⟩ := h
  exact ⟨d, hd, A, ⟨E.trans C⟩, hA⟩

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)
variable {F : Type} [Field F]

private abbrev gaugeType (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) (i : Fin 3) :=
  nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf) (preparedNonmonomial G hm)
    (preparedLibrary_hasExactUnaryCharacters G) e i

private abbrev pairCarrier (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    (k : ℕ) (i : Fin 3) :=
  let R := physicalRepresentation (characterLift (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm)) k
  IntertwiningMap (gaugeType G hf hm e i) (R.tprod R)

private theorem local_almostSimple_of_moments
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {n : ℕ} (hn : 5 ≤ n) (he : Even n) (i : Fin 3)
    (hgood : ¬ DihedralNonBinaryDegree (preparedDihedralPrimeCandidates G) 0 (decide (i = 2)) n)
    [Fintype (widthGroup (preparedLibrary G) n)]
    (hM : SectorFourthMoments (preparedDihedralLocalAction G hf hm e n i)) :
    AlmostSimpleSectorFourthMoments (preparedDihedralLocalAction G hf hm e n i) := by
  have hn' : 0 < n := by omega
  obtain ⟨d, hd, A, ⟨E⟩, hmA⟩ := hM
  have hdim : Module.finrank ℂ (multiplicitySpace (gaugeType G hf hm e i) n) = d := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using E.toLinearEquiv.finrank_eq
  have hreal := nativeDihedralMultiplicityDegree_real (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) e hn' he i
  change (Module.finrank ℂ (multiplicitySpace (gaugeType G hf hm e i) n) : ℝ) = _ at hreal
  rw [hdim] at hreal
  have hpow : (32 : ℝ) ≤ (2 : ℝ) ^ n := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hd₅ : 5 ≤ d := by
    have hd' : (5 : ℝ) ≤ d := by
      cases hi : decide (i = 2) <;> simp only [hi, dihedralDegree, Bool.false_eq_true,
        ite_false, ite_true] at hreal <;> linarith
    exact_mod_cast hd'
  refine ⟨d, hd₅, A, ⟨E⟩, ?_⟩
  rcases hmA with h₂ | ⟨h₃, hF⟩
  · exact Or.inl ⟨h₂, preparedDihedralLocalMomentTwo_almostSimple G hf hm e hn' he i
      hgood (by omega) A E h₂⟩
  · let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    exact Or.inr ⟨h₃, preparedDihedralLocalMomentThree_almostSimple G hf hm e hn' he i hd₅ A E hF⟩

private abbrev pairedEquiv (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    (k : ℕ) (i : Fin 3) :=
  pairedMultiplicityEquiv (preparedLibrary G) (preparedFinite G hf) (preparedNonmonomial G hm)
    (preparedLibrary_hasExactUnaryCharacters G) (gaugeType G hf hm e i) k

/-- The actual residual projective images are the only classification
inputs. There is no extraspecial branch or prime bound in this input. -/
structure PreparedDihedralAlmostSimpleClassification (F : Type) [Field F]
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) (bound : ℝ) (cutoff : ℕ) : Prop where
  localAlternatives : ∀ n ≥ cutoff, n % 6 = 4 →
    letI : Finite (widthGroup (preparedLibrary G) n) := prepared_widthGroup_finite G hf n
    letI : Fintype (widthGroup (preparedLibrary G) n) := Fintype.ofFinite _
    ∀ i : Fin 3,
      AlmostSimpleSectorFourthMoments (M := multiplicitySpace (gaugeType G hf hm e i) n)
        (preparedDihedralLocalAction G hf hm e n i) →
      DihedralSectorAlternatives F
        (NativeWeilFusionCapacity.projectivize (preparedDihedralLocalAction G hf hm e n i)) ∅ bound
        (Module.finrank ℂ (multiplicitySpace (gaugeType G hf hm e i) n) : ℝ)
  ambientAlternative : ∀ k ≥ cutoff, k % 6 = 4 →
    letI : Finite (widthGroup (preparedLibrary G) (k + k)) := prepared_widthGroup_finite G hf (k + k)
    letI : Fintype (widthGroup (preparedLibrary G) (k + k)) := Fintype.ofFinite _
    AlmostSimpleSectorFourthMoments (Γ := widthGroup (preparedLibrary G) (k + k))
      (M := pairCarrier G hf hm e k 0) (preparedDihedralPairedAction G hf hm e k 0) →
    DihedralSectorAlternatives F (NativeWeilFusionCapacity.projectivize
      (M := pairCarrier G hf hm e k 0) (preparedDihedralPairedAction G hf hm e k 0)) ∅ bound
      (Module.finrank ℂ (pairCarrier G hf hm e k 0) : ℝ)

private theorem DihedralSectorAlternatives.fromEmpty {P Q : Type} [Group P] [Group Q]
    {f : P →* Q} {B d : ℝ} (h : DihedralSectorAlternatives F f ∅ B d) (C : Finset ℕ) :
    DihedralSectorAlternatives F f C B d := by
  rcases h with h | ⟨p, hp, _⟩ | h | h | h
  · exact Or.inl h
  · exact (Finset.notMem_empty p hp).elim
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- In the original projectively finite residual tower, D₃ symmetry
is ruled out from the finite classification of its already constructed
almost-simple unitary or orthogonal moment images. -/
theorem no_native_dihedral_of_almostSimple_classification [Finite F] [CharP F 2]
    (hp : ¬ SatisfiesProductCondition G)
    (hr : HomogeneousRayReflection.homogeneousRaySet G = ∅)
    (hF : Nat.card F = 4) (e : UnarySymmetryGroups.H G ≃* D3Perm) (bound : ℝ) (cutoff : ℕ)
    (hc : PreparedDihedralAlmostSimpleClassification G hf hm F (preparedDihedralEquiv G e)
      bound cutoff) : False := by
  let q := preparedDihedralEquiv G e
  let C := preparedDihedralPrimeCandidates G
  obtain ⟨hDensity, hB⟩ := eventually_dihedral_only_binary C (preparedDihedralPrimeCandidates_prime G) bound
  have h₀ := (eventually_dihedral_only_binary C (preparedDihedralPrimeCandidates_prime G) 0).2
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB
  obtain ⟨R, hR⟩ := eventually_atTop.mp h₀
  obtain ⟨L, hL⟩ := eventually_atTop.mp (eventually_nativeDihedralSectorMoments G hf hm hp hr q)
  apply no_native_dihedral_rank_outputs (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) hF q
    (prepared_widthGroup_finite G hf) (dihedralDegreeExceptions C) hDensity
    (max 5 (max cutoff (max N (max R L))))
  intro k hk hk6 hgood hgood₂
  have hk₅ : 5 ≤ k := by omega
  have hk₂₅ : 5 ≤ k + k := by omega
  have hcut : cutoff ≤ k := by omega
  have hkEven : Even k := ⟨k / 2, by omega⟩
  have hk₂Even : Even (k + k) := ⟨k, rfl⟩
  have hgood_add : k + k ∉ dihedralDegreeExceptions C := by simpa only [two_mul] using hgood₂
  have hlocal (i : Fin 3) : Nonempty (ClassifiedSector F
      (sectorProjection (physicalWidthAction (preparedLibrary G) k)
        (physicalWidthAction_commutes (preparedLibrary G) (preparedFinite G hf)
          (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) k)
        (gaugeType G hf hm q i)) (sectorRank k i)) := by
    let : Finite (widthGroup (preparedLibrary G) k) := prepared_widthGroup_finite G hf k
    let : Fintype (widthGroup (preparedLibrary G) k) := Fintype.ofFinite _
    have hMom := hL k (by omega) hkEven i
    have hAS := local_almostSimple_of_moments G hf hm q hk₅ hkEven i
      (hR k (by omega) hgood (decide (i = 2))) hMom
    have h := (hc.localAlternatives k hcut hk6 i hAS).fromEmpty C
    rw [nativeDihedralMultiplicityDegree_real (preparedLibrary G) (preparedFinite G hf)
      (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) q (by omega) hkEven i] at h
    change Nonempty (ClassifiedSector F (NativeWeilFusionCapacity.projectivize
      (preparedDihedralLocalAction G hf hm (preparedDihedralEquiv G e) k i)) (sectorRank k i))
    simpa only [dihedralBinaryRank, sectorRank, decide_eq_true_eq] using
      h.classifiedRank hk₅ (hN k (by omega) hgood (decide (i = 2)))
  let : Finite (widthGroup (preparedLibrary G) (k + k)) := prepared_widthGroup_finite G hf (k + k)
  let : Fintype (widthGroup (preparedLibrary G) (k + k)) := Fintype.ofFinite _
  let E := pairedEquiv G hf hm q k 0
  have hMom := hL (k + k) (by omega) hk₂Even 0
  have hAS := local_almostSimple_of_moments G hf hm q hk₂₅ hk₂Even 0
    (hR (k + k) (by omega) hgood_add false) hMom
  have h := (hc.ambientAlternative k hcut hk6 (hAS.ofEquiv E)).fromEmpty C
  have hdim : Module.finrank ℂ (pairCarrier G hf hm q k 0) =
      Module.finrank ℂ (multiplicitySpace (gaugeType G hf hm q 0) (k + k)) :=
    E.toLinearEquiv.finrank_eq
  rw [hdim, nativeDihedralMultiplicityDegree_real (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) q (by omega) hk₂Even 0] at h
  have hAmbient := h.classifiedRank (standard := false) hk₂₅
    (hN (k + k) (by omega) hgood_add false)
  have hAmbient' : Nonempty (ClassifiedSector F
      (sectorProjection (physicalWidthActionTensor (preparedLibrary G) k)
        (physicalWidthActionTensor_commutes (preparedLibrary G) (preparedFinite G hf)
          (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) k)
        (gaugeType G hf hm q 0)) (2 * k - 1)) := by
    change Nonempty (ClassifiedSector F (NativeWeilFusionCapacity.projectivize
      (M := pairCarrier G hf hm q k 0)
      (preparedDihedralPairedAction G hf hm (preparedDihedralEquiv G e) k 0)) (2 * k - 1))
    simpa only [dihedralBinaryRank, Bool.false_eq_true, ite_false, two_mul] using hAmbient
  exact ⟨⟨fun i => (hlocal i).some, hAmbient'.some⟩⟩

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
