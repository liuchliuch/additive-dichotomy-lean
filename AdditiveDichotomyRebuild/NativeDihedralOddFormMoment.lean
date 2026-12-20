import AdditiveDichotomyRebuild.NativeDihedralResidualAlmostSimple

/-! Every actual even-width dihedral degree is odd. Therefore any
normalized moment-three form is symmetric, and all prime cores of that
finite isometry image are central. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly NativeBulkMultiplicityRigidity
open FiniteTowerPreparation FiniteCharacterMultiplicity
open NativeCharacteristicPCore NativeFiniteFittingPCore
open NativeMultiplicityMoments SourceFormNormalization Representation
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)
variable (he : HasExactUnaryCharacters G)

/-- All three literal physical multiplicity dimensions are odd at
positive even widths. -/
theorem nativeDihedralMultiplicityDegree_odd (e : UnarySymmetryGroups.K G ≃* D3Perm)
    {n : ℕ} (hn : 0 < n) (hnEven : Even n) (i : Fin 3) :
    Odd (Module.finrank ℂ (multiplicitySpace (nativeDihedralGaugeType G hf hm he e i) n)) := by
  obtain ⟨h₀, h₁, h₂⟩ := dihedral_multiplicity_numerators
    (nativeDihedralProjectiveEquiv G hf hm he e) (fun a => a.property.1) hn hnEven
  have hn₂ : 2 ≤ n := by obtain ⟨a, ha⟩ := hnEven; omega
  have hdiv : 4 ∣ (2 : ℕ) ^ n := by
    refine ⟨2 ^ (n - 2), ?_⟩
    calc
      (2 : ℕ) ^ n = 2 ^ (2 + (n - 2)) := by rw [show 2 + (n - 2) = n by omega]
      _ = 4 * 2 ^ (n - 2) := by rw [pow_add]; rfl
  have hmod := Nat.mod_eq_zero_of_dvd hdiv
  change 6 * Module.finrank ℂ
    (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 0) n) = 2 ^ n + 2 at h₀
  change 6 * Module.finrank ℂ
    (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 1) n) = 2 ^ n + 2 at h₁
  change 6 * Module.finrank ℂ
    (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 2) n) + 2 = 2 * 2 ^ n at h₂
  fin_cases i
  · change Odd (Module.finrank ℂ (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 0) n))
    rw [Nat.odd_iff]
    omega
  · change Odd (Module.finrank ℂ (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 1) n))
    rw [Nat.odd_iff]
    omega
  · change Odd (Module.finrank ℂ (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 2) n))
    rw [Nat.odd_iff]
    omega

section Form

variable {Γ ι : Type*} [Group Γ] [Fintype Γ] [Fintype ι] [DecidableEq ι]
  [Nonempty ι]

/-- The normalized ordinary matrix image with its checked unitarity. -/
def normalizedFormUnitary (s : SourceData Γ ι) : Image s →* Matrix.unitaryGroup ι ℂ where
  toFun g := ⟨imageMatrix s g, image_unitary s g⟩
  map_one' := by
    apply Subtype.ext
    exact congrArg Units.val ((imageRepresentation s).map_one)
  map_mul' a b := by
    apply Subtype.ext
    exact congrArg Units.val ((imageRepresentation s).map_mul a b)

omit [Nonempty ι] in
theorem normalizedFormUnitary_injective (s : SourceData Γ ι) :
    Function.Injective (normalizedFormUnitary s) := by
  intro a b h
  apply imageRepresentation_injective s
  apply Units.ext
  exact congrArg Subtype.val h

omit [Nonempty ι] in
private theorem symmetric_of_odd_nonsingular
    (B : Matrix ι ι ℂ) (hd : Odd (Fintype.card ι))
    (hn : FiniteMoment.IsNondegenerateForm B)
    (h : FiniteMoment.IsSymmetricForm B ∨ FiniteMoment.IsSkewSymmetricForm B) :
    FiniteMoment.IsSymmetricForm B := by
  rcases h with h | h
  · exact h
  · change B.transpose = -B at h
    have hz := congrArg Matrix.det h
    rw [Matrix.det_transpose, Matrix.det_neg, hd.neg_one_pow, neg_one_mul] at hz
    apply False.elim
    apply hn
    linear_combination hz / 2

/-- Actual symmetric form, original projective classes, and the
almost-simple normalized finite image. -/
def OrthogonalAlmostSimpleMomentImage (A : Γ →* Matrix.unitaryGroup ι ℂ) : Prop :=
  ∃ s : SourceData Γ ι, s.representation = matrixUnits A ∧
    FiniteMoment.IsSymmetricForm s.form ∧
    Set.range (fun a : Image s =>
      FiniteFormExtension.projectiveClass (imageRepresentation s a)) =
      Set.range (fun g : Γ => FiniteFormExtension.projectiveClass (matrixUnits A g)) ∧
    Nonempty (AlmostSimpleMomentImage (normalizedFormUnitary s))

/-- A normalized odd-dimensional form image of moment three is
orthogonal and has an actual almost-simple projective quotient. -/
theorem normalizedOddForm_almostSimple
    (A : Γ →* Matrix.unitaryGroup ι ℂ)
    (hd : 5 ≤ Fintype.card ι) (hOdd : Odd (Fintype.card ι))
    (hF : NormalizedFiniteFormImage A) : OrthogonalAlmostSimpleMomentImage A := by
  obtain ⟨s, hs, hn, ht, _, _, _, hclasses, hM⟩ := hF
  refine ⟨s, hs, symmetric_of_odd_nonsingular s.form hOdd hn ht, hclasses, ?_⟩
  have hunit : IsUnit s.form :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  let B := hunit.unit
  have hB : (B : Matrix ι ι ℂ) = s.form := hunit.unit_spec
  let T : Matrix ι ι ℂ := ((B⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)
  let ρ := normalizedFormUnitary s
  have hρ := normalizedFormUnitary_injective s
  have hT : ∀ g : Image s, (ρ g).val * T * (ρ g).val.transpose = T :=
    image_preserves_inverse_tensor s B hB
  have hthird : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM
  apply momentThree_almostSimple_of_central_cores ρ hρ hd T (B⁻¹).ne_zero hT hthird
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  by_cases h₂ : p = 2
  · subst p
    have hnd : ¬ 2 ∣ Fintype.card ι := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hmod := Nat.odd_iff.mp hOdd
      omega
    exact (moment_three_pCore_central_cyclic_of_not_dvd ρ hρ (by omega)
      T (B⁻¹).ne_zero hT hthird hnd).1
  · rw [moment_three_odd_pCore_eq_bot ρ hρ (by omega) T (B⁻¹).ne_zero hT hthird h₂]
    exact bot_le

end Form


/-- A local actual dihedral moment-three sector has the orthogonal
almost-simple conclusion in its normalized image. -/
theorem preparedDihedralLocalMomentThree_almostSimple
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {n : ℕ} (hn : 0 < n) (hnEven : Even n) (i : Fin 3)
    {d : ℕ} [Nonempty (Fin d)] (hd : 5 ≤ d) [Fintype (widthGroup (preparedLibrary G) n)]
    (A : widthGroup (preparedLibrary G) n →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralLocalAction G hf hm e n i)
      (MultiplicityBellForms.representation A))
    (hF : NormalizedFiniteFormImage A) : OrthogonalAlmostSimpleMomentImage A := by
  apply normalizedOddForm_almostSimple A (by simpa only [Fintype.card_fin] using hd) _ hF
  have hodd := nativeDihedralMultiplicityDegree_odd (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) e hn hnEven i
  rw [E.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card] at hodd
  exact hodd

/-- Ordered two-block coordinates carry the same orthogonal conclusion
for the literal ambient multiplicity. -/
theorem preparedDihedralPairedMomentThree_almostSimple
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) {k : ℕ} (hk : 0 < k) (i : Fin 3)
    {d : ℕ} [Nonempty (Fin d)] (hd : 5 ≤ d) [Fintype (widthGroup (preparedLibrary G) (k + k))]
    (A : widthGroup (preparedLibrary G) (k + k) →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralPairedAction G hf hm e k i)
      (MultiplicityBellForms.representation A))
    (hF : NormalizedFiniteFormImage A) : OrthogonalAlmostSimpleMomentImage A := by
  let τ := nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) e i
  let T := pairedMultiplicityEquiv (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) τ k
  exact preparedDihedralLocalMomentThree_almostSimple G hf hm e (by omega)
    ⟨k, rfl⟩ i hd A (T.symm.trans E) hF

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
