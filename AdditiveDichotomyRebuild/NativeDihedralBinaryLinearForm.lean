import AdditiveDichotomyRebuild.NativeDihedralPSUForm
import AdditiveDichotomyRebuild.NativeDihedralBinaryLinear
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormAntiFixed

/-! The negative form-adjoint constituent of the normalized dihedral
action transmits the large primitive prime dividing the odd degree. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open CFSG.Blueprint CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open NativeMultiplicityMoments Representation Module
open SourceFormNormalization (SourceData Image image_fourthMoment)
open FiniteMomentCommutant

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The doubled skew-adjoint constituent degree divides twice
the actual projective order for a symmetric moment-three form. -/
theorem symmetric_antiFixed_doubled_degree_dvd_twice_projective_order
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (B : MatUnit ι) (hSym : (B : Mat ι).transpose = B)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    Fintype.card ι*(Fintype.card ι-1) ∣ 2*Nat.card (G ⧸ Subgroup.center G) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hm]; norm_num
  have hsB : (B : Mat ι).transpose = (1 : ℂ) • (B : Mat ι) := by simpa using hSym
  let W := formAntiFixedSubrep (matrixUnitHom ρ) B hB
  let d := Fintype.card ι
  have hcard : 2 * finrank ℂ W.toSubmodule = d * (d-1) := by
    change 2 * finrank ℂ (formAntiFixed B) = d * (d-1)
    apply Nat.cast_injective (R := ℂ)
    have h1 : 1 ≤ d := by omega
    push_cast [Nat.cast_sub h1]
    rw [finrank_formAntiFixed B (s := 1) (by norm_num) hsB]
    ring
  have hdim : 0 < finrank ℂ W.toSubmodule := by
    have hgt : 0 < d * (d-1) := Nat.mul_pos (by omega) (by omega)
    omega
  let : Nontrivial W.toSubmodule := Module.finrank_pos_iff.mp hdim
  let : IsIrreducible W.toRepresentation :=
    formAntiFixed_irreducible_of_moment_three ρ hd B (Or.inl rfl) hsB hB hm
  let π := QuotientGroup.mk' (Subgroup.center G)
  let V : Subrepresentation (projectiveConjugation ρ hlt) :=
    ⟨W.toSubmodule, fun q x hx => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
      rw [projectiveConjugation_mk]
      exact W.apply_mem_toSubmodule g hx⟩
  let : Nontrivial V.toSubmodule := ‹Nontrivial W.toSubmodule›
  have hcomm : commutant V.toRepresentation = commutant W.toRepresentation := by
    ext X
    rw [mem_commutant_iff, mem_commutant_iff]
    constructor
    · intro h g
      exact h (π g)
    · intro h q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
      exact h g
  let : Fintype (G ⧸ Subgroup.center G) := Fintype.ofFinite _
  let : IsIrreducible V.toRepresentation :=
    SmallMomentIrreducibility.isIrreducible_of_finrank_commutant_eq_one V.toRepresentation
      (by rw [hcomm]; exact (SmallMomentIrreducibility.isIrreducible_iff_finrank_commutant_eq_one _).mp ‹_›)
  change d*(d-1) ∣ 2*Nat.card (G ⧸ Subgroup.center G)
  rw [← hcard]
  exact Nat.mul_dvd_mul_left 2 (CFSG.FeitThompson.Representation.finrank_dvd_card V.toRepresentation)

private theorem odd_symmetric_degree_dvd_projective_order
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (hOdd : Odd (Fintype.card ι)) (B : MatUnit ι) (hSym : (B : Mat ι).transpose = B)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    Fintype.card ι ∣ Nat.card (G ⧸ Subgroup.center G) := by
  have h := symmetric_antiFixed_doubled_degree_dvd_twice_projective_order ρ hd B hSym hB hm
  exact (Nat.coprime_two_right.mpr hOdd).dvd_of_dvd_mul_left ((dvd_mul_right _ _).trans h)

/-- Both literal normalized D3 degrees exclude every binary linear socle. -/
theorem no_binary_linear_in_normalized_dihedral_sector
    {Γ : Type} [Group Γ] [Fintype Γ] {d w m : ℕ}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hw : 7 ≤ w) (hd : 3 ≤ d) (hOdd : Odd d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s)))
    (h : LieModel B.simpleSubgroup .PSL m 2 1) : False := by
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
  obtain ⟨T, hTS, hT⟩ := normalized_symmetric_inverse_tensor s hSym hlt
  have hdQ : d ∣ Nat.card (Image s ⧸ Subgroup.center (Image s)) := by
    simpa only [Fintype.card_fin] using odd_symmetric_degree_dvd_projective_order ρ
      (by simpa only [Fintype.card_fin] using hd) (by simpa only [Fintype.card_fin] using hOdd)
      T hTS hT hM'
  have hm3 : 3 ≤ m := by
    obtain ⟨_, _, hm2, hneq, _⟩ := h.admissible
    by_contra! hh
    exact hneq (Prod.ext (by omega) rfl)
  have hperiod : ∃ k, w ≤ k ∧ ∃ r, IsPrimitivePrimeDivisor r k ∧ r ∣ 3*d := by
    rcases hD with hD | hD
    · obtain ⟨r, hr⟩ := exists_isPrimitivePrimeDivisor (k := w) (by omega) (by omega)
      have h2 : (1 : ℕ) ≤ 2^w := Nat.one_le_two_pow
      have he : 3*d = (2:ℕ)^w-1 := by exact_mod_cast hD
      exact ⟨w, le_rfl, r, hr, he ▸ hr.dvd⟩
    · let b := w-1
      have hb : 6 ≤ b := by dsimp [b]; omega
      obtain ⟨r, hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*b) (by omega) (by omega)
      have hp : r ∣ 2^b + 1 := (hr.dvd_add_one_iff (by omega) b).mpr
        ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
      have he : 3*d = (2:ℕ)^b+1 := by exact_mod_cast hD
      exact ⟨2*b, by omega, r, hr, he ▸ hp⟩
  obtain ⟨k, hk, r, hr, hrd⟩ := hperiod
  have h3 : ¬ r ∣ 3 := fun hv => hr.2.2 2 (by omega) (by omega) (by simpa using hv)
  have hrQ := ((hr.prime.dvd_mul.mp hrd).resolve_left h3).trans hdQ
  have hM := primitive_binary_linear_socle_rank B hm3 (by omega) h hr hrQ
  have hlo := degree_lower_binary_linear ρ (normalizedFormUnitary_injective s) B (by omega) h
  rw [Fintype.card_fin] at hlo
  have hPow : (2:ℕ)^(w-1) ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsmall : d < (2:ℕ)^(w-1)-1 := by
    have hbase : 4 ≤ (2:ℕ)^(w-1) :=
      (by decide : 4 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rcases hD with hD | hD
    · rw [show w = (w-1)+1 by omega, pow_succ] at hD
      have he : 3*d+1 = (2:ℕ)^(w-1)*2 := by
        exact_mod_cast (show 3*(d:ℤ)+1 = (2:ℤ)^(w-1)*2 by linarith)
      omega
    · have he : 3*d = (2:ℕ)^(w-1)+1 := by exact_mod_cast hD
      omega
  omega

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
