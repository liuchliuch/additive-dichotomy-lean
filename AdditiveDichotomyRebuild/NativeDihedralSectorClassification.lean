import AdditiveDichotomyRebuild.NativeDihedralOriginalModels
import AdditiveDichotomyRebuild.NativeDihedralRankArithmetic

/-! The finite design alternatives on the literal dihedral sectors
force the exact special unitary ranks on a common full-density set. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction UnarySymmetryGroups
open NativeUnaryBootstrapAssembly FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open Representation NativeFusionVisibility SparseDegreeArithmetic SparseWidthSeparation Filter
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem physicalTensor_multiplicity_finrank
    {L : Subgroup FiniteCharacterAsymptotics.U2} [Fintype L] {V : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ L V) (k : ℕ) :
    Module.finrank ℂ (IntertwiningMap τ ((physicalRepresentation L k).tprod
      (physicalRepresentation L k))) = Module.finrank ℂ (multiplicitySpace τ (k + k)) := by
  let : Invertible (Nat.card L : ℂ) := invertibleOfNonzero (by
    exact_mod_cast (Nat.card_pos (α := L)).ne')
  have h : ((physicalRepresentation L k).tprod (physicalRepresentation L k)).character =
      (physicalRepresentation L (k + k)).character := by
    funext a
    simp only [char_tensor, Pi.mul_apply, physicalRepresentation_character, pow_add]
  have h₁ := card_inv_mul_sum_char_mul_char_eq_finrank τ
    ((physicalRepresentation L k).tprod (physicalRepresentation L k))
  have h₂ := card_inv_mul_sum_char_mul_char_eq_finrank τ (physicalRepresentation L (k + k))
  rw [h] at h₁
  exact_mod_cast h₁.symm.trans h₂

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)

theorem nativeDihedralMultiplicityDegree_real (e : K G ≃* D3Perm)
    {n : ℕ} (hn : 0 < n) (hnEven : Even n) (i : Fin 3) :
    (Module.finrank ℂ (multiplicitySpace (nativeDihedralGaugeType G hf hm he e i) n) : ℝ) =
      dihedralDegree (decide (i = 2)) n := by
  obtain ⟨h₀, h₁, h₂⟩ := dihedral_multiplicity_numerators
    (nativeDihedralProjectiveEquiv G hf hm he e) (fun a => a.property.1) hn hnEven
  fin_cases i
  · have h : (6 : ℝ) * Module.finrank ℂ
        (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 0) n) = (2 : ℝ) ^ n + 2 := by
      exact_mod_cast h₀
    change (Module.finrank ℂ (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 0) n) : ℝ) = dihedralDegree false n
    simp only [dihedralDegree, Bool.false_eq_true, ite_false]
    linarith
  · have h : (6 : ℝ) * Module.finrank ℂ
        (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 1) n) = (2 : ℝ) ^ n + 2 := by
      exact_mod_cast h₁
    change (Module.finrank ℂ (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 1) n) : ℝ) = dihedralDegree false n
    simp only [dihedralDegree, Bool.false_eq_true, ite_false]
    linarith
  · have h : (6 : ℝ) * Module.finrank ℂ
        (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 2) n) + 2 = 2 * (2 : ℝ) ^ n := by
      exact_mod_cast h₂
    change (Module.finrank ℂ (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 2) n) : ℝ) = dihedralDegree true n
    simp only [dihedralDegree, ite_true]
    linarith

variable {P Q F : Type} [Group P] [Group Q] [Field F]

/-- The necessary finite-design group and degree alternatives for the
given projective sector map. Only the unitary binary case supplies a
special unitary core. -/
def DihedralSectorAlternatives (F : Type) [Field F] (f : P →* Q)
    (primes : Finset ℕ) (bound d : ℝ) : Prop :=
  d ≤ bound ∨
    (∃ p ∈ primes, ∃ a : ℕ, d = (p : ℝ) ^ a) ∨
    (∃ a : ℕ, d = ((3 : ℝ) ^ a - 1) / 2 ∨ d = ((3 : ℝ) ^ a + 1) / 2) ∨
    (∃ a : ℕ, d = ((5 : ℝ) ^ a - 1) / 2 ∨ d = ((5 : ℝ) ^ a + 1) / 2) ∨
    ∃ a : ℕ, ∃ s : ℤ, ∃ τ : NumericalRepresentationType,
      WeilTypeRestriction τ a s ∧ d = ((2 : ℝ) ^ a + (s : ℝ)) / 3 ∧
        (τ = .unitary → Nonempty (ClassifiedSector F f a))

theorem DihedralSectorAlternatives.classifiedRank {f : P →* Q} {primes : Finset ℕ} {bound : ℝ}
    {standard : Bool} {n : ℕ} (hn : 5 ≤ n) (hgood : ¬ DihedralNonBinaryDegree primes bound standard n)
    (h : DihedralSectorAlternatives F f primes bound (dihedralDegree standard n)) :
    Nonempty (ClassifiedSector F f (dihedralBinaryRank standard n)) := by
  rcases h with hb | ⟨p, hp, a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, s, τ, ht, hd, hg⟩
  · exact (hgood (Or.inr (Or.inl hb))).elim
  · by_cases hp2 : p = 2
    · subst p
      exact (hgood (Or.inr (Or.inr ⟨a, ha⟩))).elim
    · exact (hgood (Or.inl (Or.inl ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩, a, ha⟩))).elim
  · apply (hgood (Or.inl (Or.inr (Or.inl ?_)))).elim
    rcases ha with ha | ha
    · exact Or.inl ⟨a, by simpa [sub_eq_add_neg] using ha⟩
    · exact Or.inr ⟨a, by simpa using ha⟩
  · apply (hgood (Or.inl (Or.inr (Or.inr ?_)))).elim
    rcases ha with ha | ha
    · exact Or.inl ⟨a, by simpa [sub_eq_add_neg] using ha⟩
    · exact Or.inr ⟨a, by simpa using ha⟩
  · obtain ⟨hr, _, hτ⟩ := dihedral_binary_degree_forces_unitary standard hn ht hd
    exact hr ▸ hg hτ

/-- Finite design information is applied to the actual three local
projective maps and the actual trivial ambient map. Their degrees are
computed in this module from the physical representations. -/
structure NativeDihedralClassifiedAlternatives (F : Type) [Field F] (e : K G ≃* D3Perm)
    (primes : Finset ℕ) (bound : ℝ) (k : ℕ) : Prop where
  localAlternatives : ∀ i, DihedralSectorAlternatives F
    (sectorProjection (physicalWidthAction G k) (physicalWidthAction_commutes G hf hm he k)
      (nativeDihedralGaugeType G hf hm he e i)) primes bound
    (Module.finrank ℂ (multiplicitySpace (nativeDihedralGaugeType G hf hm he e i) k) : ℝ)
  ambientTrivial : DihedralSectorAlternatives F
    (sectorProjection (physicalWidthActionTensor G k)
      (physicalWidthActionTensor_commutes G hf hm he k)
      (nativeDihedralGaugeType G hf hm he e 0)) primes bound
    (Module.finrank ℂ (IntertwiningMap (nativeDihedralGaugeType G hf hm he e 0)
      ((physicalRepresentation (characterLift G hf hm) k).tprod
        (physicalRepresentation (characterLift G hf hm) k))) : ℝ)

/-- The original finite dihedral branch is impossible given the
finite-design alternatives on the physical sectors and one fixed finite
set containing the possible extraspecial primes. -/
theorem no_native_dihedral_classified_alternatives [Finite F] [CharP F 2]
    (hF : Nat.card F = 4) (e : K G ≃* D3Perm) (hfinite : ∀ n, Finite (widthGroup G n))
    (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) (bound : ℝ) (cutoff : ℕ)
    (hclass : ∀ k ≥ cutoff, k % 6 = 4 →
      NativeDihedralClassifiedAlternatives G hf hm he F e primes bound k) :
    False := by
  obtain ⟨hdensity, hg⟩ := eventually_dihedral_only_binary primes hprimes bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp hg
  apply no_native_dihedral_rank_outputs G hf hm he hF e hfinite
    (dihedralDegreeExceptions primes) hdensity (max 5 (max cutoff N))
  intro k hk hk6 hgood hgood₂
  have hk₅ : 5 ≤ k := (le_max_left ..).trans hk
  have hcut : cutoff ≤ k := (le_max_left cutoff N).trans ((le_max_right ..).trans hk)
  have hkN : N ≤ k := (le_max_right cutoff N).trans ((le_max_right ..).trans hk)
  have hk₂N : N ≤ 2 * k := by omega
  have hk₂₅ : 5 ≤ k + k := by omega
  have hkEven : Even k := ⟨k / 2, by omega⟩
  have hk₂Even : Even (k + k) := ⟨k, rfl⟩
  have H := hclass k hcut hk6
  have hlocal (i : Fin 3) :
      Nonempty (ClassifiedSector F
        (sectorProjection (physicalWidthAction G k) (physicalWidthAction_commutes G hf hm he k)
          (nativeDihedralGaugeType G hf hm he e i)) (sectorRank k i)) := by
    have q := H.localAlternatives i
    rw [nativeDihedralMultiplicityDegree_real G hf hm he e (by omega) hkEven i] at q
    simpa [dihedralBinaryRank, sectorRank] using
      q.classifiedRank hk₅ (hN k hkN hgood (decide (i = 2)))
  have q := H.ambientTrivial
  rw [physicalTensor_multiplicity_finrank,
    nativeDihedralMultiplicityDegree_real G hf hm he e (by omega) hk₂Even 0] at q
  have hambient := q.classifiedRank (standard := false) hk₂₅ (by
    rw [show k + k = 2 * k by omega]
    exact hN (2 * k) hk₂N hgood₂ false)
  have hambient' : Nonempty (ClassifiedSector F
      (sectorProjection (physicalWidthActionTensor G k)
        (physicalWidthActionTensor_commutes G hf hm he k)
        (nativeDihedralGaugeType G hf hm he e 0)) (2 * k - 1)) := by
    simpa only [dihedralBinaryRank, Bool.false_eq_true, ite_false, two_mul] using hambient
  exact ⟨⟨fun i => (hlocal i).some, hambient'.some⟩⟩

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
