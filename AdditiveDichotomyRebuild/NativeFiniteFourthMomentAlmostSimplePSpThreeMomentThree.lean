import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpThreeMomentTwo
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpThreeFormArithmetic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormAntiFixed

/-! The two actual form constituents give incompatible prime-three point traces. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix
noncomputable section
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

private theorem traceFree_three_root_difference_mem_antiFixed [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    {F : Type} [Field F] {r : ℕ} (β : StatedSp r F →* G) (v : LongRootSpace r F) :
    (traceFree (threeRootDifference ρ β v)).val ∈ formAntiFixed B := by
  let u := matrixUnitHom ρ
  have ht (t : F) : formAdjoint B (ρ (β (spTransvection v t))).val =
      (ρ (β (spTransvection v (-t)))).val := by
    change formAdjoint B (u (β (spTransvection v t)) : Mat ι) =
      (u (β (spTransvection v (-t))) : Mat ι)
    rw [formAdjoint_representation u B hB, ← map_inv β, spTransvection_inv]
  let M := threeRootDifference ρ β v
  have hm : formAdjoint B M = -M := by
    dsimp only [M,threeRootDifference]
    rw [map_sub,ht 1,ht (-1),neg_neg,neg_sub]
  have hs := formAdjoint_trace B M
  rw [hm,Matrix.trace_neg] at hs
  have htrace : M.trace = 0 := by linear_combination (-1/2) * hs
  have htFree : (traceFree M).val = M := by
    change M - (M.trace/(Fintype.card ι : ℂ)) • 1 = M
    simp only [htrace,zero_div,zero_smul,sub_zero]
  change (traceFree M).val ∈ formAntiFixed B
  rw [htFree]
  exact (mem_formAntiFixed B M).mpr hm

private theorem one_lt_finrank_formAntiFixed (B : MatUnit ι) (hd : 3 ≤ Fintype.card ι)
    {s : ℂ} (hs : s=1 ∨ s=-1) (hsB : (B : Mat ι).transpose = s • (B : Mat ι)) :
    1 < finrank ℂ (formAntiFixed B) := by
  have hs2 : s^2=1 := by rcases hs with rfl|rfl <;> norm_num
  have hfin := finrank_formAntiFixed B hs2 hsB
  have he : 2*(finrank ℂ (formAntiFixed B) : ℂ) =
      (Fintype.card ι : ℂ)*((Fintype.card ι : ℂ)-s) := by linear_combination 2*hfin
  rcases hs with rfl|rfl
  · have hc : ((Fintype.card ι-1 : ℕ) : ℂ) = (Fintype.card ι : ℂ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι),Nat.cast_one]
    rw [← hc] at he
    have hn : 2*finrank ℂ (formAntiFixed B)=Fintype.card ι*(Fintype.card ι-1) := by
      exact_mod_cast he
    have hsize := Nat.mul_le_mul hd (show 2 ≤ Fintype.card ι-1 by omega)
    omega
  · rw [sub_neg_eq_add] at he
    have hn : 2*finrank ℂ (formAntiFixed B)=Fintype.card ι*(Fintype.card ι+1) := by
      exact_mod_cast he
    have hsize := Nat.mul_le_mul hd (show 4 ≤ Fintype.card ι+1 by omega)
    omega

/-- A higher-rank prime-three symplectic socle cannot have fourth moment
three with either literal invariant form, in any represented degree. -/
theorem no_psp_three_socle_of_moment_three [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a : ℕ} (ha : 3 ≤ a)
    (hK : LieModel K .PSp a 3 1) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨u,rfl⟩,hsgn⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB hm
  obtain ⟨s,hs,hsB⟩ : ∃ s : ℤ, (s=1 ∨ s=-1) ∧ (u : Mat ι).transpose = (s : ℂ) • (u : Mat ι) := by
    rcases hsgn with h|h
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one,one_smul] using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using h⟩
  have hsC : (s : ℂ)=1 ∨ (s : ℂ)=-1 := by rcases hs with rfl|rfl <;> norm_num
  have hsC2 : (s : ℂ)^2=1 := by rcases hs with rfl|rfl <;> norm_num
  let W := formAntiFixedSubrep (matrixUnitHom ρ) u hB
  have : IsIrreducible W.toRepresentation :=
    formAntiFixed_irreducible_of_moment_three ρ hd u hsC hsB hB hm
  have hW : 1 < finrank ℂ W.toSubmodule := one_lt_finrank_formAntiFixed u hd hsC hsB
  have hneg := psp_three_root_difference_point_trace_cases_of_component ρ hρ W hW
    (fun β v => traceFree_three_root_difference_mem_antiFixed ρ u hB β v) A e ha hK
  have he : (finrank ℂ W.toSubmodule : ℂ) =
      (Fintype.card ι : ℂ)*((Fintype.card ι : ℂ)-(s : ℂ))/2 :=
    finrank_formAntiFixed u hsC2 hsB
  dsimp only at hneg
  rw [he] at hneg
  have h9 := three_form_not_nine_dvd_of_negative_trace ha hd hs hneg
  have hdiv : 9 ∣ (3 : ℕ)^(a-1) := pow_dvd_pow 3 (by omega : 2 ≤ a-1)
  have hnd : ¬ (3 : ℕ)^(a-1) ∣ Fintype.card ι := fun h => h9 (hdiv.trans h)
  have hpos := psp_higher_moment_three_form_trace_cases_of_pow_not_dvd ρ hρ hd u hB hsC hsB
    hm A e ha (Or.inl rfl) hK hnd
  apply no_three_positive_and_negative_form_traces ha hd hs hneg
  dsimp only at hpos
  simpa only [Nat.cast_ofNat, show (3 : ℂ)-1=2 by norm_num] using hpos

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
