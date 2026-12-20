import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSp4
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixedIrreducible

/-! The ordinary form-fixed traceless constituent descends to the
actual projective quotient. Its dimension divides the projective order. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives FiniteMomentCommutant
open Representation Module

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The original form-fixed traceless representation acts through the
literal center quotient, where its irreducible degree divides the order. -/
theorem formFixedTraceless_degree_dvd_projective_order
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (B : MatUnit ι) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (hsB : (B : Mat ι).transpose = s • (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    finrank ℂ (formFixedTraceless B) ∣ Nat.card (G ⧸ Subgroup.center G) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hm]; norm_num
  let π := QuotientGroup.mk' (Subgroup.center G)
  let _ : Nontrivial (formFixedTraceless B) :=
    Module.finrank_pos_iff.mp (lt_trans Nat.zero_lt_one (one_lt_finrank_formFixedTraceless B hd hs hsB))
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) B hB
  let V : Subrepresentation (projectiveConjugation ρ hlt) :=
    ⟨formFixedTraceless B,fun q x hx => by
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
      rw [projectiveConjugation_mk]
      exact W.apply_mem_toSubmodule g hx⟩
  have hW : IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ hd B hs hsB hB hm
  have hcomm : commutant V.toRepresentation = commutant W.toRepresentation := by
    ext X
    rw [mem_commutant_iff,mem_commutant_iff]
    constructor
    · intro h g
      exact h (π g)
    · intro h q
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
      exact h g
  let _ : Fintype (G ⧸ Subgroup.center G) := Fintype.ofFinite _
  let _ : IsIrreducible V.toRepresentation :=
    SmallMomentIrreducibility.isIrreducible_of_finrank_commutant_eq_one V.toRepresentation
      (by rw [hcomm]; exact (SmallMomentIrreducibility.isIrreducible_iff_finrank_commutant_eq_one _).mp hW)
  exact CFSG.FeitThompson.Representation.finrank_dvd_card V.toRepresentation

/-- At dyadic degree at least 32 the actual PSp₄(3) and PSp₄(5)
socles are excluded for both preserved form types. -/
theorem no_psp_four_small_socle_of_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (B : Mat ι) (hB : B ≠ 0) (hpres : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    {j : ℕ} (hj : 5 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {p : ℕ} (hp : p = 3 ∨ p = 5) (hK : LieModel K .PSp 2 p 1) : False := by
  have h32 : 32 ≤ Fintype.card ι := by
    rw [hd]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let Q := G ⧸ Subgroup.center G
  have hcases : Nat.card Q ∣ 103680 ∨ Nat.card Q ∣ 18720000 :=
    psp_four_small_projective_order_divisor A e hp hK
  have hmax : Nat.card Q ≤ 18720000 := by
    rcases hcases with h | h
    · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    · exact Nat.le_of_dvd (by decide) h
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hm]; norm_num
  have hmoment := degree_pow_four_le_moment_mul_projective_order ρ hlt
  rw [hm] at hmoment
  have hsize : Fintype.card ι ^ 4 ≤ 3 * Nat.card Q := by exact_mod_cast hmoment
  have hj6 : j ≤ 6 := by
    by_contra hn
    have h128 : 128 ≤ Fintype.card ι := by
      rw [hd]
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 7 ≤ j by omega)
    have h := Nat.pow_le_pow_left h128 4
    norm_num at h
    omega
  obtain ⟨hUnit,hform⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB hpres hm
  let U := hUnit.unit
  have hU : (U : Mat ι) = B := hUnit.unit_spec
  obtain ⟨s,hs,hsB⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (U : Mat ι).transpose = s • (U : Mat ι) := by
    rw [hU]
    rcases hform with h | h
    · exact ⟨1,Or.inl rfl,by simpa only [one_smul] using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [neg_smul,one_smul] using h⟩
  have hpres' : ∀ g, (ρ g).val * (U : Mat ι) * (ρ g).val.transpose = (U : Mat ι) := by
    simpa only [hU] using hpres
  have hdeg := formFixedTraceless_degree_dvd_projective_order ρ (by omega) U hs hsB hpres' hm
  have hD := hcases.imp hdeg.trans hdeg.trans
  have hs2 : s^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hfin := finrank_formFixedTraceless U hs2 hsB
  rcases hs with rfl | rfl <;> interval_cases j
  all_goals
    norm_num [hd] at hfin
    norm_cast at hfin
    rw [hfin] at hD
    exact (by decide : ¬ (_ ∣ 103680 ∨ _ ∣ 18720000)) hD

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
