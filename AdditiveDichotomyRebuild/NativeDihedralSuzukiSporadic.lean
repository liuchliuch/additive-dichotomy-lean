import AdditiveDichotomyRebuild.NativeDihedralOddPSL2
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddSporadic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddSuzuki

/-! Actual local and paired dihedral coordinates satisfy the hypotheses
of the Suzuki and sporadic family exclusions at sufficiently large widths. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly NativeBulkMultiplicityRigidity FiniteTowerPreparation
open FiniteCharacterMultiplicity Representation NativeMultiplicityMoments
open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple
open CFSG.Blueprint

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)

/-- The actual dihedral coordinates have odd dimension and retain the
uniform one-sixth proportion in their original physical width. -/
theorem preparedDihedralLocal_odd_degree_bound
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {n : ℕ} (hn : 0 < n) (hEven : Even n) (i : Fin 3) {d : ℕ}
    (A : widthGroup (preparedLibrary G) n →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralLocalAction G hf hm e n i)
      (MultiplicityBellForms.representation A)) : Odd d ∧ 2 ^ n ≤ 6 * d := by
  let G' := preparedLibrary G
  let hf' := preparedFinite G hf
  let hm' := preparedNonmonomial G hm
  let he' := preparedLibrary_hasExactUnaryCharacters G
  let τ := nativeDihedralGaugeType G' hf' hm' he' e i
  have hDim : Module.finrank ℂ (multiplicitySpace τ n) = d := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using E.toLinearEquiv.finrank_eq
  have ho := nativeDihedralMultiplicityDegree_odd G' hf' hm' he' e hn hEven i
  change Odd (Module.finrank ℂ (multiplicitySpace τ n)) at ho
  rw [hDim] at ho
  refine ⟨ho, ?_⟩
  have hdim := nativeDihedralMultiplicityDegree_real G' hf' hm' he' e hn hEven i
  change (Module.finrank ℂ (multiplicitySpace τ n) : ℝ) = _ at hdim
  rw [hDim] at hdim
  have hPow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ n by omega)
  have hreal : (2 : ℝ) ^ n ≤ 6 * (d : ℝ) := by
    cases hi : decide (i = 2) <;>
      simp only [hi, dihedralDegree, Bool.false_eq_true, ite_false, ite_true] at hdim <;>
      linarith
  exact_mod_cast hreal

/-- The same bound and parity on the actual paired sector. -/
theorem preparedDihedralPaired_odd_degree_bound
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {k : ℕ} (hk : 0 < k) (i : Fin 3) {d : ℕ}
    (A : widthGroup (preparedLibrary G) (k + k) →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralPairedAction G hf hm e k i)
      (MultiplicityBellForms.representation A)) : Odd d ∧ 2 ^ (k + k) ≤ 6 * d := by
  let τ := nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) e i
  let T := pairedMultiplicityEquiv (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) τ k
  exact preparedDihedralLocal_odd_degree_bound G hf hm e (by omega) ⟨k, rfl⟩ i A (T.symm.trans E)

section Images

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}

/-- Both new exclusions apply to the actual ordinary moment-two
image once the physical dimension bound has been established. -/
theorem no_suzuki_or_sporadic_in_ordinary_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hOdd : Odd d)
    (hd : 262144 ≤ d) (hdS : 4 * sporadicProjectiveOrderBound < d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range)) :
    (¬ ∃ p f : ℕ, SuzukiModel B.simpleSubgroup p f) ∧
      ¬ CFSG.Blueprint.NativeSporadic.SporadicRep B.simpleSubgroup := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by
    rw [hM]
    norm_num
  constructor
  · rintro ⟨p, f, h⟩
    exact no_suzuki_socle_of_small_fourth_moment_odd ρ Subtype.val_injective hlt
      (by simpa only [Fintype.card_fin] using hOdd) (by simpa only [Fintype.card_fin] using hd)
      B (MulEquiv.refl _) h
  · intro h
    exact no_sporadic_socle_of_small_fourth_moment ρ hlt
      (by simpa only [Fintype.card_fin] using hdS) B (MulEquiv.refl _) h

/-- The same two families are excluded for the literal orthogonal
normalization, with the actual moment preserved under normalization. -/
theorem no_suzuki_or_sporadic_in_normalized_sector_image
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hOdd : Odd d)
    (hd : 262144 ≤ d) (hdS : 4 * sporadicProjectiveOrderBound < d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceFormNormalization.SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (B : AlmostSimpleData (SourceFormNormalization.Image s ⧸
      Subgroup.center (SourceFormNormalization.Image s))) :
    (¬ ∃ p f : ℕ, SuzukiModel B.simpleSubgroup p f) ∧
      ¬ CFSG.Blueprint.NativeSporadic.SporadicRep B.simpleSubgroup := by
  let ρ := normalizedFormUnitary s
  have he := SourceFormNormalization.image_fourthMoment s
  rw [hs] at he
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := he.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by
    rw [hM]
    norm_num
  constructor
  · rintro ⟨p, f, h⟩
    exact no_suzuki_socle_of_small_fourth_moment_odd ρ (normalizedFormUnitary_injective s) hlt
      (by simpa only [Fintype.card_fin] using hOdd) (by simpa only [Fintype.card_fin] using hd)
      B (MulEquiv.refl _) h
  · intro h
    exact no_sporadic_socle_of_small_fourth_moment ρ hlt
      (by simpa only [Fintype.card_fin] using hdS) B (MulEquiv.refl _) h

end Images

/-- A width bound independent of the choice of sector and image.
Both dimension thresholds follow from the actual one-sixth bound. -/
theorem dihedralSuzukiSporadic_width_cutoff {n d : ℕ}
    (hn : 6 * (max 262144 (4 * sporadicProjectiveOrderBound + 1)) ≤ n)
    (hd : 2 ^ n ≤ 6 * d) :
    262144 ≤ d ∧ 4 * sporadicProjectiveOrderBound < d := by
  have hp := n.lt_two_pow_self
  have h₁ := Nat.mul_le_mul_left 6 (le_max_left 262144 (4 * sporadicProjectiveOrderBound + 1))
  have h₂ := Nat.mul_le_mul_left 6 (le_max_right 262144 (4 * sporadicProjectiveOrderBound + 1))
  exact ⟨by omega, by omega⟩

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
