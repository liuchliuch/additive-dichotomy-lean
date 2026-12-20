import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFieldWeightedOrbit
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPrimitiveArith
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormAntiFixed

/-! The primitive weighted and unsigned point orbits exclude symplectic
socles over odd fields of order at least seven at fourth moments two and three. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The only odd defining field orders below seven are the two small prime fields. -/
theorem psp_odd_field_order_cases {p f : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f) :
    (f = 1 ∧ (p = 3 ∨ p = 5)) ∨ 7 ≤ p^f := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases he : f = 1
  · subst f
    by_cases h7 : 7 ≤ p
    · exact Or.inr (by simpa only [pow_one] using h7)
    · obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
      exact Or.inl ⟨rfl, by omega⟩
  · have h2 : 2 ≤ f := by omega
    exact Or.inr ((by decide : 7 ≤ (3 : ℕ)^2).trans
      ((Nat.pow_le_pow_left hp3 2).trans (Nat.pow_le_pow_right hp.pos h2)))

/-- A symplectic socle of rank at least two over an odd field of order
at least seven is incompatible with fourth moment two. -/
theorem no_psp_odd_field_socle_of_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p f : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : 1 ≤ f) (h7 : 7 ≤ p^f) (hK : LieModel K .PSp a p f) :
    False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have : IsIrreducible W.toRepresentation := traceZero_irreducible ρ hd hm
  let T : Module.End ℂ (Mat ι) := LinearMap.id - formTraceScalar
  have hTV (M : Mat ι) : T M = (traceFree M).val := by
    change M - formTraceScalar M = M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1
    rw [formTraceScalar_apply, div_eq_inv_mul]
  have hT (g : G) (M : Mat ι) :
      conjugationRepresentation (matrixUnitHom ρ) g (T M) =
        T (conjugationRepresentation (matrixUnitHom ρ) g M) := by
    rw [hTV, hTV, traceFree_conjugation]
  have hT0 (M : Mat ι) (hM : ∀ z : ℂ, M ≠ z • 1) : T M ≠ 0 := by
    intro h
    rw [hTV] at h
    exact hM _ (sub_eq_zero.mp h)
  have hmem : ∀ {F : Type} [Field F] [Fintype F] {r : ℕ}
      (η : MulChar F ℂ) (_ : η (-1) = -1) (β : StatedSp r F →* G) (v : LongRootSpace r F),
      T (primitiveWeightedRoot η ρ β v) ∈ W.toSubmodule := by
    intro F _ _ r η _ β v
    rw [hTV]
    exact (traceFree _).property
  obtain ⟨m,hm1,hmf,hfull⟩ :=
    psp_odd_field_weighted_trace_multiple ρ hρ W T hT hT0 hmem A e ha hp hp2 hf h7 hK
  have hdim : (finrank ℂ W.toSubmodule : ℂ) = (Fintype.card ι : ℂ) ^ 2 - 1 := by
    change (finrank ℂ (TraceZero ι) : ℂ) = _
    rw [finrank_traceZero, Nat.cast_sub (by have := Nat.pow_le_pow_left hd 2; omega)]
    norm_num
  rw [hdim] at hfull
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hmlt := psp_odd_field_weight_multiplicity_lt hp3 hf hmf
  have hnd := psp_odd_field_moment_two_not_dvd h7 ha hmlt hfull
  have hndPow : ¬ (p^f)^(a-1) ∣ Fintype.card ι :=
    fun h => hnd ((dvd_pow_self (p^f) (by omega : a-1 ≠ 0)).trans h)
  have hW : 1 < finrank ℂ W.toSubmodule := by
    change 1 < finrank ℂ (TraceZero ι)
    rw [finrank_traceZero]
    have := Nat.pow_le_pow_left hd 2
    norm_num at this
    omega
  have hu := psp_odd_field_point_trace_cases_of_component ρ hρ W hW
    (fun β v => (traceFree (rootAverage ρ β v)).property)
    A e ha hp hp2 hf (by omega) hK hndPow
  dsimp only at hu
  rw [hdim] at hu
  exact psp_odd_field_moment_two_trace_clash h7 ha hm1 hfull hu

/-- A symplectic socle of rank at least two over an odd field of order
at least seven is incompatible with fourth moment three and an actual
invariant bilinear form. -/
theorem no_psp_odd_field_socle_of_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p f : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : 1 ≤ f) (h7 : 7 ≤ p^f) (hK : LieModel K .PSp a p f) :
    False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨u, rfl⟩, hsgn⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB hm
  obtain ⟨s, hs, hsB⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (u : Mat ι).transpose = (s : ℂ) • (u : Mat ι) := by
    rcases hsgn with h | h
    · exact ⟨1, Or.inl rfl, by simpa only [Int.cast_one,one_smul] using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using h⟩
  have hsC : (s : ℂ) = 1 ∨ (s : ℂ) = -1 := by rcases hs with rfl | rfl <;> norm_num
  have hsC2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let W := formAntiFixedSubrep (matrixUnitHom ρ) u hB
  have : IsIrreducible W.toRepresentation :=
    formAntiFixed_irreducible_of_moment_three ρ hd u hsC hsB hB hm
  have hmem : ∀ {F : Type} [Field F] [Fintype F] {r : ℕ}
      (η : MulChar F ℂ) (_ : η (-1) = -1) (β : StatedSp r F →* G) (v : LongRootSpace r F),
      primitiveWeightedRoot η ρ β v ∈ W.toSubmodule := by
    intro F _ _ r η hηneg β v
    change primitiveWeightedRoot η ρ β v ∈ formAntiFixed u
    exact (mem_formAntiFixed _ _).mpr
      (primitiveWeightedRoot_formAdjoint_neg η hηneg ρ β u hB v)
  obtain ⟨m,hm1,hmf,hfull⟩ :=
    psp_odd_field_weighted_trace_multiple ρ hρ W LinearMap.id
      (fun _ _ => rfl)
      (fun _ hM => by simpa only [LinearMap.id_apply, zero_smul] using hM 0)
      hmem A e ha hp hp2 hf h7 hK
  have hdim : (finrank ℂ W.toSubmodule : ℂ) =
      (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) - (s : ℂ)) / 2 :=
    finrank_formAntiFixed u hsC2 hsB
  rw [hdim] at hfull
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hmlt := psp_odd_field_weight_multiplicity_lt hp3 hf hmf
  have hodd : Odd (p^f) := (hp.odd_of_ne_two hp2).pow
  have hnd := psp_odd_field_moment_three_not_dvd h7 hodd ha hm1 (by omega) hfull
  have hndPow : ¬ (p^f)^(a-1) ∣ Fintype.card ι :=
    fun h => hnd ((dvd_pow_self (p^f) (by omega : a-1 ≠ 0)).trans h)
  have hu := psp_odd_field_moment_three_form_trace_cases ρ hρ hd u hB hsC hsB hm
    A e ha hp hp2 hf (by omega) hK hndPow
  exact psp_odd_field_moment_three_trace_clash h7 ha hd hs hm1 hfull hu

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
