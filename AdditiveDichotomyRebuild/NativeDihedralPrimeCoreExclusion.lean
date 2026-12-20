import AdditiveDichotomyRebuild.NativeDihedralMomentTwoPrimeCore

/-! Outside the actual sparse width exceptions no noncentral normal
p-subgroup can occur in a moment-two dihedral sector. The result uses
the original fixed field and applies also to the paired physical action. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly NativeBulkMultiplicityRigidity
open FiniteTowerPreparation FiniteCharacterMultiplicity
open NativeCharacteristicPCore SparseDegreeArithmetic SparseWidthSeparation
open Representation Filter
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)

private abbrev preparedType (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) (i : Fin 3) :=
  nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf) (preparedNonmonomial G hm)
    (preparedLibrary_hasExactUnaryCharacters G) e i

/-- On good widths the actual moment-two finite image of any local
dihedral sector has only central normal p-subgroups. -/
theorem preparedDihedralLocal_normal_pSubgroup_le_center
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {n : ℕ} (hn : 0 < n) (he : Even n) (i : Fin 3)
    (hgood : ¬ DihedralNonBinaryDegree (preparedDihedralPrimeCandidates G) 0 (decide (i = 2)) n)
    {d : ℕ} (hd : 2 ≤ d) [Fintype (widthGroup (preparedLibrary G) n)]
    (A : widthGroup (preparedLibrary G) n →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralLocalAction G hf hm e n i)
      (MultiplicityBellForms.representation A))
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    {p : ℕ} (hp : p.Prime) (N : Subgroup A.range) [N.Normal] (hN : IsPGroup p N) :
    N ≤ Subgroup.center A.range := by
  by_contra hnoncentral
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨a, ha⟩, z, hz, b, hb⟩ := momentTwo_noncentral_normal_pSubgroup_of_equiv
    (preparedDihedralLocalAction G hf hm e n i) A E (by simpa using hd) hM N hN hnoncentral
  have hCandidate := preparedDihedralLocalPrime_mem_of_scalar G hf hm e hn he i hp hz ⟨b, hb⟩
  have hdim := nativeDihedralMultiplicityDegree_real (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) e hn he i
  have heq : dihedralDegree (decide (i = 2)) n = (p : ℝ) ^ a := by
    rw [← hdim]
    exact_mod_cast ha
  apply hgood
  by_cases h2 : p = 2
  · subst p
    exact Or.inr (Or.inr ⟨a, by simpa using heq⟩)
  · exact Or.inl (Or.inl ⟨p, Finset.mem_filter.mpr ⟨hCandidate, h2⟩, a, heq⟩)

/-- At doubled width the actual paired moment-two action has the same
central p-subgroup conclusion, using the same good-width condition. -/
theorem preparedDihedralPaired_normal_pSubgroup_le_center
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) {k : ℕ} (hk : 0 < k) (i : Fin 3)
    (hgood : ¬ DihedralNonBinaryDegree (preparedDihedralPrimeCandidates G) 0
      (decide (i = 2)) (k + k))
    {d : ℕ} (hd : 2 ≤ d) [Fintype (widthGroup (preparedLibrary G) (k + k))]
    (A : widthGroup (preparedLibrary G) (k + k) →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralPairedAction G hf hm e k i)
      (MultiplicityBellForms.representation A))
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    {p : ℕ} (hp : p.Prime) (N : Subgroup A.range) [N.Normal] (hN : IsPGroup p N) :
    N ≤ Subgroup.center A.range := by
  let T := pairedMultiplicityEquiv (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G)
    (preparedType G hf hm e i) k
  exact preparedDihedralLocal_normal_pSubgroup_le_center G hf hm e (by omega)
    ⟨k, rfl⟩ i hgood hd A (T.symm.trans E) hM hp N hN

/-- A common full-density set and threshold, independent of the sector
and of its chosen unitary coordinates. -/
theorem eventually_preparedDihedralMomentTwoPrimeCoresCentral
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) :
    HasNaturalDensityZero (dihedralDegreeExceptions (preparedDihedralPrimeCandidates G)) ∧
    ∀ᶠ n : ℕ in atTop, n ∉ dihedralDegreeExceptions (preparedDihedralPrimeCandidates G) →
      letI : Finite (widthGroup (preparedLibrary G) n) := prepared_widthGroup_finite G hf n
      letI : Fintype (widthGroup (preparedLibrary G) n) := Fintype.ofFinite _
      Even n → ∀ (i : Fin 3) (d : ℕ), 2 ≤ d →
        ∀ (A : widthGroup (preparedLibrary G) n →* Matrix.unitaryGroup (Fin d) ℂ),
        Representation.Equiv (preparedDihedralLocalAction G hf hm e n i)
          (MultiplicityBellForms.representation A) →
        FiniteMoment.fourthMoment (fun g => (A g).val) = 2 →
        ∀ (p : ℕ), p.Prime → pCore p A.range ≤ Subgroup.center A.range := by
  obtain ⟨hdens, hgood⟩ := eventually_dihedral_only_binary (preparedDihedralPrimeCandidates G)
    (preparedDihedralPrimeCandidates_prime G) 0
  refine ⟨hdens, ?_⟩
  filter_upwards [hgood, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  intro hnExc
  let : Finite (widthGroup (preparedLibrary G) n) := prepared_widthGroup_finite G hf n
  let : Fintype (widthGroup (preparedLibrary G) n) := Fintype.ofFinite _
  intro he i d hd A E hM p hp
  let : Fact p.Prime := ⟨hp⟩
  let : Finite A.range := Finite.of_surjective A.rangeRestrict A.rangeRestrict_surjective
  exact preparedDihedralLocal_normal_pSubgroup_le_center G hf hm e (by omega) he i
    (hn hnExc (decide (i = 2))) hd A E hM hp (pCore p A.range) (pCore_isPGroup p A.range)

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
