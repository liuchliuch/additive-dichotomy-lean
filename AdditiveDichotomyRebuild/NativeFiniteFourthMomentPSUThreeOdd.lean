import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeDefiningCover
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeProjection
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeDegreeArithmetic

/-! The full odd-field rank-one unitary family is excluded in the
ordinary and symmetric odd-degree fourth-moment cases. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open NativeResidualAlmostSimple NativeClassTwoOperatorSystemRepresentatives
open NativeExtraspecialOperatorBasis NativePauliMomentOrbits Module Representation

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- No actual odd-dimensional faithful moment-two image of degree at
least five has an odd-field PSU(3) simple socle. -/
theorem no_odd_psu_three_socle_of_odd_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (ho : Odd (Fintype.card ι)) (hd : 5 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hp₂ : p ≠ 2) (hM : LieModel A.simpleSubgroup .PSU 3 p f) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F,hField,h,⟨e⟩⟩ := nonempty_psu_three_hyp_model A hM
  let : Field F := hField
  let : Finite F := h.finite
  let : Fintype F := Fintype.ofFinite F
  let : Fact p.Prime := ⟨h.prime⟩
  let : CharP F p := charP_of_card_eq_prime_pow (f := f*2)
    (by rw [← Nat.card_eq_fintype_card,h.card_eq_sq,← pow_mul])
  let : Fintype (Multiplicative h.traceZero) := Fintype.ofFinite _
  let : Finite (UnitaryThreePoint h) := finite_hypIsotropicLines_one h
  let : Fintype (UnitaryThreePoint h) := Fintype.ofFinite _
  have hc := psu_three_socleLift_kernel_coprime A hp₂ hM
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have hW : 1 < finrank ℂ W.toSubmodule := by
    change 1 < finrank ℂ (TraceZero ι)
    rw [finrank_traceZero]
    have := Nat.pow_le_pow_left hd 2
    omega
  have hdim := psu_three_odd_projection_finrank A h e hc ρ hp₂ hρ ho
    W (traceZero_irreducible ρ (by omega) hm) hW (fun x => (traceFree _).property)
  change finrank ℂ (TraceZero ι) = (p^f)^3 at hdim
  rw [finrank_traceZero,← pow_mul] at hdim
  exact no_traceless_square_prime_power hd h.prime hdim

/-- The actual odd-dimensional symmetric moment-three image also
excludes every odd-field PSU(3) simple socle. -/
theorem no_odd_psu_three_socle_of_odd_symmetric_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (ho : Odd (Fintype.card ι)) (hd : 8 ≤ Fintype.card ι)
    (B : MatUnit ι) (hSym : (B : Mat ι).transpose = (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hp₂ : p ≠ 2) (hM : LieModel A.simpleSubgroup .PSU 3 p f) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F,hField,h,⟨e⟩⟩ := nonempty_psu_three_hyp_model A hM
  let : Field F := hField
  let : Finite F := h.finite
  let : Fintype F := Fintype.ofFinite F
  let : Fact p.Prime := ⟨h.prime⟩
  let : CharP F p := charP_of_card_eq_prime_pow (f := f*2)
    (by rw [← Nat.card_eq_fintype_card,h.card_eq_sq,← pow_mul])
  let : Fintype (Multiplicative h.traceZero) := Fintype.ofFinite _
  let : Finite (UnitaryThreePoint h) := finite_hypIsotropicLines_one h
  let : Fintype (UnitaryThreePoint h) := Fintype.ofFinite _
  have hc := psu_three_socleLift_kernel_coprime A hp₂ hM
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) B hB
  have hsB : (B : Mat ι).transpose = (1 : ℂ) • (B : Mat ι) := by rwa [one_smul]
  have hWi : W.toRepresentation.IsIrreducible :=
    formFixedTraceless_irreducible_of_moment_three ρ (by omega) B (Or.inl rfl) hsB hB hm
  have hW : 1 < finrank ℂ W.toSubmodule :=
    one_lt_finrank_formFixedTraceless B (by omega) (Or.inl rfl) hsB
  have hdim := psu_three_odd_projection_finrank A h e hc ρ hp₂ hρ ho W hWi hW (fun x => by
    apply (mem_formFixedTraceless _ _).mpr
    exact ⟨(traceFree _).property,psuThreeRootAverage_formAdjoint A h e hc ρ B hB x⟩)
  have hC := finrank_formFixedTraceless B (s := 1) (by norm_num) hsB
  change (finrank ℂ W.toSubmodule : ℂ) = _ at hC
  have heC : 2*(finrank ℂ W.toSubmodule : ℂ)+2 =
      (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + 1) := by
    linear_combination 2*hC
  have he : 2*finrank ℂ W.toSubmodule+2 = Fintype.card ι * (Fintype.card ι + 1) := by
    exact_mod_cast heC
  rw [← pow_mul] at hdim
  have hf : Fintype.card ι * (Fintype.card ι + 1) / 2 - 1 = p^(f*3) := by
    rw [← he]
    omega
  exact no_symmetric_traceless_square_prime_power hd h.prime hf

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
