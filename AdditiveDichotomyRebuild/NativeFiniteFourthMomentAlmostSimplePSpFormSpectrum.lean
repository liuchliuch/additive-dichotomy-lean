import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFieldUnsigned
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixedIrreducible

/-! The literal long-root averages belong to the form-adjoint-fixed
irreducible summand. The established point projection therefore gives
its precise alternative trace formulas under fourth moment three. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint
open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open FiniteMomentCommutant NativeClassTwoOperatorSystemRepresentatives Representation Module
open CFSG.RankThree.PartOne.KCSpFull
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

private theorem rootAverage_formAdjoint_fixed (ρ : G →* Matrix.unitaryGroup ι ℂ) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    {F : Type} [Field F] [Fintype F] {a : ℕ}
    (β : StatedSp a F →* G) (v : LongRootSpace a F) :
    formAdjoint B (rootAverage ρ β v) = rootAverage ρ β v := by
  let u := matrixUnitHom ρ
  have hterm (t : F) : formAdjoint B (ρ (β (spTransvection v t))).val =
      (ρ (β (spTransvection v (-t)))).val := by
    change formAdjoint B (u (β (spTransvection v t)) : Mat ι) =
      (u (β (spTransvection v (-t))) : Mat ι)
    rw [formAdjoint_representation u B hB, ← map_inv β, spTransvection_inv]
  unfold rootAverage
  simp only [map_smul, map_sum, hterm]
  congr 1
  exact Function.Bijective.sum_comp (Equiv.neg F).bijective
    (fun t : F => (ρ (β (spTransvection v t))).val)

/-- The rank-three point trace formulas for the actual moment-three form
constituent, with either transpose sign. -/
theorem psp_odd_field_moment_three_form_trace_cases [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    {s : ℂ} (hs : s = 1 ∨ s = -1) (hsB : (B : Mat ι).transpose = s • (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p f : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : 1 ≤ f) (hsmall : p^f = 3 → 3 ≤ a) (hK : LieModel K .PSp a p f)
    (hnd : ¬ (p^f)^(a-1) ∣ Fintype.card ι) :
    let x := (((p^f : ℕ) : ℂ) ^ a)
    let N := (x ^ 2 - 1) / (((p^f : ℕ) : ℂ) - 1)
    let D := (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + s) / 2 - 1
    D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) B hB
  have : IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ hd B hs hsB hB hm
  have hW : 1 < finrank ℂ W.toSubmodule := one_lt_finrank_formFixedTraceless B hd hs hsB
  have hmemb : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule := by
    intro F _ _ b β v
    change (traceFree (rootAverage ρ β v)).val ∈ formFixedTraceless B
    apply (mem_formFixedTraceless B _).mpr
    refine ⟨(traceFree _).property, ?_⟩
    let M := rootAverage ρ β v
    change formAdjoint B (M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1) =
      M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1
    rw [map_sub, map_smul, formAdjoint_one, show formAdjoint B M = M from
      rootAverage_formAdjoint_fixed ρ B hB β v]
  have hc := psp_odd_field_point_trace_cases_of_component ρ hρ W hW hmemb A e ha hp hp2 hf hsmall hK hnd
  have he : (finrank ℂ W.toSubmodule : ℂ) = _ := finrank_formFixedTraceless B hs2 hsB
  dsimp only at hc ⊢
  rwa [he] at hc

/-- The prime-field case of the unsigned form trace formulas. -/
theorem psp_odd_prime_moment_three_form_trace_cases [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    {s : ℂ} (hs : s = 1 ∨ s = -1) (hsB : (B : Mat ι).transpose = s • (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hsmall : p = 3 → 3 ≤ a) (hK : LieModel K .PSp a p 1) (hnd : ¬ p^(a-1) ∣ Fintype.card ι) :
    let x := (p : ℂ) ^ a
    let N := (x ^ 2 - 1) / ((p : ℂ) - 1)
    let D := (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + s) / 2 - 1
    D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x := by
  have htrace := psp_odd_field_moment_three_form_trace_cases (f := 1)
    ρ hρ hd B hB hs hsB hm A e ha hp hp2 le_rfl
    (by simpa only [pow_one] using hsmall) hK (by simpa only [pow_one] using hnd)
  simpa only [pow_one] using htrace

/-- The actual positive constituent in defining prime three or five. -/
theorem psp_higher_moment_three_form_trace_cases_of_pow_not_dvd [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    {s : ℂ} (hs : s = 1 ∨ s = -1) (hsB : (B : Mat ι).transpose = s • (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) (hnd : ¬ p^(a-1) ∣ Fintype.card ι) :
    let x := (p : ℂ) ^ a
    let N := (x ^ 2 - 1) / ((p : ℂ) - 1)
    let D := (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + s) / 2 - 1
    D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x :=
  psp_odd_prime_moment_three_form_trace_cases ρ hρ hd B hB hs hsB hm A e (by omega)
    (by rcases hp with rfl|rfl <;> decide) (by omega) (fun _ => ha) hK hnd

/-- The actual positive constituent at a degree prime to the defining prime. -/
theorem psp_higher_moment_three_form_trace_cases [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    {s : ℂ} (hs : s = 1 ∨ s = -1) (hsB : (B : Mat ι).transpose = s • (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) (hnd : ¬ p ∣ Fintype.card ι) :
    let x := (p : ℂ) ^ a
    let N := (x ^ 2 - 1) / ((p : ℂ) - 1)
    let D := (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + s) / 2 - 1
    D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x :=
  psp_higher_moment_three_form_trace_cases_of_pow_not_dvd ρ hρ hd B hB hs hsB hm A e ha hp hK
    (fun h => hnd ((dvd_pow_self p (by omega : a-1 ≠ 0)).trans h))

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
