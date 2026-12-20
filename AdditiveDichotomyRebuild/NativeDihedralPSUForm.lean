import AdditiveDichotomyRebuild.NativeDihedralSectorDegreeExact
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUFormSpectrum

/-! The actual orthogonal dihedral normalization excludes the binary
unitary socle by its literal integral sector degree. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open Matrix
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple NativeMultiplicityMoments
open SourceFormNormalization CFSG.Blueprint

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem transpose_invariant_form_isUnit
    {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (B : Matrix ι ι ℂ) (hB : B ≠ 0)
    (hpres : ∀ g : G, (ρ g).val.transpose * B * (ρ g).val = B) :
    IsUnit B := by
  let u := matrixUnitHom ρ
  let σ := MultiplicityBellForms.representation ρ
  have hu (g : G) : ((u g : Matrix ι ι ℂ)).conjTranspose * (u g : Matrix ι ι ℂ) = 1 := (ρ g).property.1
  let : Representation.IsIrreducible σ :=
    SmallMomentIrreducibility.isIrreducible_of_fourthMoment_lt_four u hu hm
  have hcomm (g : G) : B * (ρ g).val = (ρ g⁻¹).val.transpose * B := by
    have hInv : (ρ g⁻¹).val.transpose * (ρ g).val.transpose = 1 := by
      rw [← Matrix.transpose_mul,← Matrix.UnitaryGroup.mul_val,← map_mul,mul_inv_cancel,map_one]
      change (1 : Matrix ι ι ℂ).transpose = 1
      exact Matrix.transpose_one
    calc
      _ = ((ρ g⁻¹).val.transpose * (ρ g).val.transpose) * (B * (ρ g).val) := by
        rw [hInv,Matrix.one_mul]
      _ = (ρ g⁻¹).val.transpose * ((ρ g).val.transpose * B * (ρ g).val) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hpres g]
  let W : Subrepresentation σ := ⟨(Matrix.toLin' B).ker,fun g v hv => by
    have hv' : Matrix.toLin' B v = 0 := LinearMap.mem_ker.mp hv
    change Matrix.toLin' B (Matrix.toLin' (ρ g).val v) = 0
    have he := LinearMap.congr_fun (congrArg Matrix.toLin' (hcomm g)) v
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul] at he
    exact he.trans (by
      change Matrix.toLin' (ρ g⁻¹).val.transpose (Matrix.toLin' B v) = 0
      rw [hv',map_zero])⟩
  have hW : W ≠ ⊤ := by
    intro he
    apply hB
    have hker : (Matrix.toLin' B).ker = ⊤ := congrArg Subrepresentation.toSubmodule he
    apply Matrix.toLin'.injective
    rw [map_zero]
    apply LinearMap.ext
    intro v
    exact (hker.symm ▸ Submodule.mem_top : v ∈ (Matrix.toLin' B).ker)
  have hbot := (eq_bot_or_eq_top W).resolve_right hW
  have hker : (Matrix.toLin' B).ker = ⊥ := congrArg Subrepresentation.toSubmodule hbot
  have hunit := (LinearMap.isUnit_iff_ker_eq_bot (Matrix.toLin' B)).mpr hker
  have he := hunit.map Matrix.toLinAlgEquiv'.symm.toMonoidHom
  change IsUnit (Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' B)) at he
  rwa [AlgEquiv.symm_apply_apply] at he

variable {Γ : Type*} [Group Γ] [Fintype Γ] {d : ℕ}

/-- The original normalized unitary image preserves a literal symmetric
invertible tensor obtained from its invariant bilinear form. -/
theorem normalized_symmetric_inverse_tensor [Nonempty (Fin d)]
    (s : SourceData Γ (Fin d)) (hSym : FiniteMoment.IsSymmetricForm s.form)
    (hm : FiniteMoment.fourthMoment (fun g => (normalizedFormUnitary s g).val) < 4) :
    ∃ T : (Matrix (Fin d) (Fin d) ℂ)ˣ,
      (T : Matrix (Fin d) (Fin d) ℂ).transpose = (T : Matrix (Fin d) (Fin d) ℂ) ∧
      ∀ g : Image s, (normalizedFormUnitary s g).val * (T : Matrix (Fin d) (Fin d) ℂ) *
        (normalizedFormUnitary s g).val.transpose = (T : Matrix (Fin d) (Fin d) ℂ) := by
  let ρ := normalizedFormUnitary s
  have hB : IsUnit s.form := transpose_invariant_form_isUnit ρ hm s.form s.form_ne_zero
    (image_preserves_form s)
  let B := hB.unit
  have hB' : (B : Matrix (Fin d) (Fin d) ℂ) = s.form := hB.unit_spec
  have hTrans : (B : Matrix (Fin d) (Fin d) ℂ).transpose = (B : Matrix (Fin d) (Fin d) ℂ) := by
    simpa only [hB',FiniteMoment.IsSymmetricForm] using hSym
  let T : (Matrix (Fin d) (Fin d) ℂ)ˣ := B⁻¹
  have hTB : (T : Matrix (Fin d) (Fin d) ℂ) * (B : Matrix (Fin d) (Fin d) ℂ) = 1 := congrArg Units.val (inv_mul_cancel B)
  have hBT : (B : Matrix (Fin d) (Fin d) ℂ) * (T : Matrix (Fin d) (Fin d) ℂ).transpose = 1 := by
    simpa only [Matrix.transpose_mul, hTrans, Matrix.transpose_one] using congrArg Matrix.transpose hTB
  have hTS : (T : Matrix (Fin d) (Fin d) ℂ).transpose = (T : Matrix (Fin d) (Fin d) ℂ) := by
    calc
      _ = ((T : Matrix (Fin d) (Fin d) ℂ) * (B : Matrix (Fin d) (Fin d) ℂ)) * (T : Matrix (Fin d) (Fin d) ℂ).transpose := by
        rw [hTB,Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc,hBT,Matrix.mul_one]
  exact ⟨T,hTS,image_preserves_inverse_tensor s B hB'⟩

/-- The literal finite normalization has no binary unitary socle at
either integral dihedral degree in a sufficiently large width. -/
theorem no_psu_two_in_dihedral_normalized_form
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (hd : 2^14 ≤ d) {w : ℕ} (hw : 4 ≤ w)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (P : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s))) :
    ∀ n : ℕ, ¬ LieModel P.simpleSubgroup .PSU n 2 1 := by
  intro n h
  let : Nonempty (Fin d) := index_nonempty s
  let ρ := normalizedFormUnitary s
  have he := image_fourthMoment s
  rw [hs] at he
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := he.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM]; norm_num
  have hn : 4 ≤ n := by
    obtain ⟨-, -, hn, hbad⟩ := h.admissible
    by_contra! hw
    have h3 : n = 3 := by omega
    exact hbad (Prod.ext h3 rfl)
  by_cases hn8 : 8 ≤ n
  · obtain ⟨T,hTS,hpres⟩ := normalized_symmetric_inverse_tensor s hSym hlt
    exact no_psu_two_large_socle_of_moment_three_dihedral ρ
      (normalizedFormUnitary_injective s) (by simpa only [Fintype.card_fin] using (show 3 ≤ d by omega))
      hw (by simpa only [Fintype.card_fin] using hD) T hTS
      hpres hM P (MulEquiv.refl _) hn8 h
  · exact no_small_psu_two_socle_of_small_fourth_moment ρ hlt
      (by simpa only [Fintype.card_fin] using hd) P (MulEquiv.refl _) hn (by omega) h

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly NativeBulkMultiplicityRigidity FiniteTowerPreparation
open FiniteCharacterMultiplicity Representation

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)

theorem no_psu_two_in_prepared_dihedral_local_form
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {n : ℕ} (hn : 6 * 2^14 ≤ n) (hEven : Even n) (i : Fin 3)
    [Fintype (widthGroup (preparedLibrary G) n)] {d : ℕ}
    (A : widthGroup (preparedLibrary G) n →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralLocalAction G hf hm e n i)
      (MultiplicityBellForms.representation A))
    (s : SourceData (widthGroup (preparedLibrary G) n) (Fin d))
    (hs : s.representation = matrixUnits A) (hSym : FiniteMoment.IsSymmetricForm s.form)
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (P : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s))) :
    ∀ m : ℕ, ¬ LieModel P.simpleSubgroup .PSU m 2 1 := by
  have hD := preparedDihedralLocal_exact_degree G hf hm e (by omega) hEven i A E
  have hsize := (preparedDihedralLocal_odd_degree_bound G hf hm e (by omega) hEven i A E).2
  have hd : 2^14 ≤ d := by
    have := n.lt_two_pow_self
    omega
  exact no_psu_two_in_dihedral_normalized_form A s hs hSym hM hd (by omega) hD P

theorem no_psu_two_in_prepared_dihedral_paired_form
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {k : ℕ} (hk : 6 * 2^14 ≤ k) (i : Fin 3)
    [Fintype (widthGroup (preparedLibrary G) (k+k))] {d : ℕ}
    (A : widthGroup (preparedLibrary G) (k+k) →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralPairedAction G hf hm e k i)
      (MultiplicityBellForms.representation A))
    (s : SourceData (widthGroup (preparedLibrary G) (k+k)) (Fin d))
    (hs : s.representation = matrixUnits A) (hSym : FiniteMoment.IsSymmetricForm s.form)
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (P : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s))) :
    ∀ m : ℕ, ¬ LieModel P.simpleSubgroup .PSU m 2 1 := by
  let τ := nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) e i
  let T := pairedMultiplicityEquiv (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) τ k
  exact no_psu_two_in_prepared_dihedral_local_form G hf hm e (by omega) ⟨k,rfl⟩ i A
    (T.symm.trans E) s hs hSym hM P

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
