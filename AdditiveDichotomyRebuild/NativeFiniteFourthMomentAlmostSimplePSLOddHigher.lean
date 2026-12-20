import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSLOddHigherOrbit
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSLOddHigherArithmetic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSL2Orders

/-! The comparison between the original line-radical degree and its
projective index excludes higher-rank odd linear socles in odd degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial NativeResidualAlmostSimple
open NativeResidualAlmostSimpleOuter NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module Matrix
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem no_psl_three_over_three_of_large_degree (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hd : 15 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {p f : ℕ}
    (hq : p^f=3) (hK : LieModel A.simpleSubgroup .PSL 3 p f) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hp := hK.admissible.1
  have hf := hK.admissible.2.1
  have hf1 : f=1 := by
    by_contra h
    have he := (Nat.pow_le_pow_left hp.two_le 2).trans
      (Nat.pow_le_pow_right hp.pos (show 2 ≤ f by omega))
    rw [hq] at he
    norm_num at he
  obtain ⟨hcard,-,-,-,hout⟩ := linear_model_outer_two_part_bound A.simpleSubgroup 3 p f
    (hK.statedClassicalModel (by decide))
  have hS : Nat.card A.simpleSubgroup = 5616 := by
    rw [hcard,hq]
    decide
  have hindex : A.simpleSubgroup.index ≤ 2 := by
    have hdiv := (index_dvd_card_outer A).trans (hout le_rfl)
    rw [hq,hf1] at hdiv
    exact Nat.le_of_dvd (by decide) hdiv
  have hQ : Nat.card (G ⧸ Subgroup.center G) ≤ 11232 := by
    rw [← A.simpleSubgroup.card_mul_index,hS]
    exact Nat.mul_le_mul_left _ hindex
  have hQpos : (0 : ℝ) < Nat.card (G ⧸ Subgroup.center G) := Nat.cast_pos.mpr Nat.card_pos
  have hD : Fintype.card ι ^ 4 < 4 * Nat.card (G ⧸ Subgroup.center G) := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hm).trans_lt
      (mul_lt_mul_of_pos_right hm hQpos)
  have hl := Nat.pow_le_pow_left hd 4
  exact (by decide : ¬ (15:ℕ)^4 < 4*11232)
    ((hl.trans_lt hD).trans_le (Nat.mul_le_mul_left _ hQ))

/-- In odd degree at least fifteen, the actual moment-two image has no
linear socle in odd characteristic of dimension at least three. -/
theorem no_odd_linear_higher_socle_of_odd_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 15 ≤ Fintype.card ι) (hodd : Odd (Fintype.card ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {n p f : ℕ}
    (hn : 3 ≤ n) (hp2 : p ≠ 2) (hK : LieModel A.simpleSubgroup .PSL n p f) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_cases hsmall : p^f = 3 ∧ n = 3
  · obtain ⟨hq,rfl⟩ := hsmall
    exact no_psl_three_over_three_of_large_degree ρ hd (by rw [hm]; norm_num) A hq hK
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+2 := ⟨n-2,by omega⟩
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have : IsIrreducible W.toRepresentation := traceZero_irreducible ρ (by omega) hm
  obtain ⟨hdim,N,hN,hupper⟩ :=
    psl_higher_odd_original_component_bound (m := m) (p := p) (f := f)
      ρ hρ hodd W A (by omega) hp2
      (by intro hq; by_contra! h; exact hsmall ⟨hq,by omega⟩) hK
      (fun β => (traceFree (slRowAverageMat ρ β)).property)
  have hmin : (Fintype.card ι : ℚ) * ((Fintype.card ι : ℚ)-1) / 2 - 1 ≤
      (finrank ℂ W.toSubmodule : ℚ) := by
    change (Fintype.card ι : ℚ) * ((Fintype.card ι : ℚ)-1) / 2 - 1 ≤
      (finrank ℂ (TraceZero ι) : ℚ)
    rw [finrank_traceZero,Nat.cast_sub (by have := Nat.pow_le_pow_left hd 2; omega)]
    push_cast
    have hpos : (0 : ℚ) ≤ Fintype.card ι := by positivity
    nlinarith only [hpos,sq_nonneg (Fintype.card ι : ℚ)]
  exact psl_odd_higher_line_index_clash hn hK.admissible.1 hp2 hK.admissible.2.1
    (by intro hq; by_contra! h; exact hsmall ⟨hq,by omega⟩)
    (by simpa only [show m+2-1 = m+1 by omega] using hdim) hupper hN hmin

/-- The same exclusion holds in the original form-preserving moment-three
image in odd degree at least fifteen. -/
theorem no_odd_linear_higher_socle_of_odd_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 15 ≤ Fintype.card ι) (hodd : Odd (Fintype.card ι))
    (B : Mat ι) (hB0 : B ≠ 0) (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {n p f : ℕ}
    (hn : 3 ≤ n) (hp2 : p ≠ 2) (hK : LieModel A.simpleSubgroup .PSL n p f) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_cases hsmall : p^f = 3 ∧ n = 3
  · obtain ⟨hq,rfl⟩ := hsmall
    exact no_psl_three_over_three_of_large_degree ρ hd (by rw [hm]; norm_num) A hq hK
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+2 := ⟨n-2,by omega⟩
  obtain ⟨⟨u,rfl⟩,hsgn⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB hm
  obtain ⟨s,hs,hsB⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (u : Mat ι).transpose = (s : ℂ) • (u : Mat ι) := by
    rcases hsgn with h | h
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one,one_smul] using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using h⟩
  have hsC : (s : ℂ) = 1 ∨ (s : ℂ) = -1 := by rcases hs with rfl | rfl <;> norm_num
  have hsC2 : (s : ℂ)^2=1 := by rcases hs with rfl | rfl <;> norm_num
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) u hB
  have : IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ (by omega) u hsC hsB hB hm
  have hmem : ∀ {F : Type} [Field F] [Fintype F] (β : SL(m+2,F) →* G),
      (traceFree (slRowAverageMat ρ β)).val ∈ W.toSubmodule := by
    intro F _ _ β
    apply (mem_formFixedTraceless u _).mpr
    refine ⟨(traceFree _).property,?_⟩
    let M := slRowAverageMat ρ β
    change formAdjoint u (M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1) =
      M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1
    rw [map_sub,map_smul,formAdjoint_one,show formAdjoint u M = M from
      slRowAverageMat_formAdjoint_fixed ρ β u hB]
  obtain ⟨hdim,N,hN,hupper⟩ :=
    psl_higher_odd_original_component_bound (m := m) (p := p) (f := f)
      ρ hρ hodd W A (by omega) hp2
      (by intro hq; by_contra! h; exact hsmall ⟨hq,by omega⟩) hK hmem
  have hD : (finrank ℂ W.toSubmodule : ℚ) =
      (Fintype.card ι : ℚ) * ((Fintype.card ι : ℚ) + (s : ℚ)) / 2 - 1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact finrank_formFixedTraceless u hsC2 hsB
  have hmin : (Fintype.card ι : ℚ) * ((Fintype.card ι : ℚ)-1) / 2 - 1 ≤
      (finrank ℂ W.toSubmodule : ℚ) := by
    rw [hD]
    have hsQ : (-1 : ℚ) ≤ s := by rcases hs with rfl | rfl <;> norm_num
    have hprod := mul_nonneg (show (0 : ℚ) ≤ Fintype.card ι by positivity)
      (show (0 : ℚ) ≤ (s : ℚ)+1 by linarith)
    nlinarith only [hprod]
  exact psl_odd_higher_line_index_clash hn hK.admissible.1 hp2 hK.admissible.2.1
    (by intro hq; by_contra! h; exact hsmall ⟨hq,by omega⟩)
    (by simpa only [show m+2-1 = m+1 by omega] using hdim) hupper hN hmin

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
