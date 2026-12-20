import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddPSL2Degree

/-! Odd-field rank-one linear socles are excluded beyond one uniform
degree bound in all three finite fourth-moment cases. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial CFSG.Open.StatedAPI
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- The diagonal-outer factor of two cancels the factor of two in the
order of the simple group. -/
theorem projective_order_le_psl_two_odd {Q : Type*} [Group Q] [Finite Q]
    (A : AlmostSimpleData Q) {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {p s : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hK : LieModel K .PSL 2 p s) :
    Nat.card Q ≤ s * (p ^ s) ^ 3 := by
  obtain ⟨F, _, _, hF, ⟨e₀⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel hK
  let h := hK.statedClassicalModel (by decide)
  have hs : 1 ≤ s := h.1.2.1
  let e' := (e.trans e₀).trans (LinearCover.projectiveSpecialLinearEquivProjectiveSL 2 F).symm
  have hout : Nat.card (Outer A.simpleSubgroup) ∣ s * Nat.gcd 2 (p ^ s - 1) := by
    change Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer A.simpleSubgroup) ∣ _
    rw [Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e').toEquiv]
    exact (linear_two_outer_order_divisor hp F hF).1
  have hEven : Even (p ^ s - 1) := Nat.Odd.sub_odd (hp.odd_of_ne_two hp₂).pow odd_one
  rw [Nat.gcd_eq_left (even_iff_two_dvd.mp hEven)] at hout
  have hidx : A.simpleSubgroup.index ≤ s * 2 :=
    Nat.le_of_dvd (by omega) ((index_dvd_card_outer A).trans hout)
  have hcard : Nat.card A.simpleSubgroup * 2 = p ^ s * ((p ^ s) ^ 2 - 1) := by
    rw [Nat.card_congr e.toEquiv]
    exact card_mul_two_of_statedClassicalModel_psl_two_odd hp hp₂ h
  calc
    Nat.card Q = Nat.card A.simpleSubgroup * A.simpleSubgroup.index :=
      A.simpleSubgroup.card_mul_index.symm
    _ ≤ Nat.card A.simpleSubgroup * (s * 2) := Nat.mul_le_mul_left _ hidx
    _ = s * (p ^ s * ((p ^ s) ^ 2 - 1)) := by rw [← hcard]; ring
    _ ≤ s * (p ^ s * (p ^ s) ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = s * (p ^ s) ^ 3 := by ring

private theorem field_size_lower_of_large_extension {s : ℕ} (hs : 8 ≤ s) :
    324 * s ≤ 3 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ n hn hi =>
      rw [pow_succ]
      omega

/-- The original faithful finite representation excludes every odd
PSL₂(p^s) socle in degree at least 1024. The bounded-field cases
include the small exceptions to the central-cover theorem. -/
theorem no_psl_two_odd_socle_of_small_fourth_moment
    {G : Type*} {ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : 1024 ≤ Fintype.card ι) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {p s : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hK : LieModel K .PSL 2 p s) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let q := p ^ s
  let d := Fintype.card ι
  let Q := G ⧸ Subgroup.center G
  have hqpos : 0 < q := pow_pos hp.pos _
  have hq3 : 3 ^ s ≤ q := Nat.pow_le_pow_left (by have := hp.two_le; omega) _
  have hQpos : 0 < (Nat.card Q : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hstrict : d ^ 4 < 4 * Nat.card Q := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hm).trans_lt
      (mul_lt_mul_of_pos_right hm hQpos)
  have hQ : Nat.card Q ≤ s * q ^ 3 := projective_order_le_psl_two_odd A e hp hp₂ hK
  have hbound : d ^ 4 < 4 * (s * q ^ 3) := hstrict.trans_le (Nat.mul_le_mul_left _ hQ)
  have hsmall : s ≤ 7 ∧ q ≤ 2268 := by
    by_cases hle : q ≤ 9
    · have hs : s ≤ 7 := by
        by_contra h
        have hbig := (Nat.pow_le_pow_right (by decide : 0 < 3) (show 8 ≤ s by omega)).trans hq3
        norm_num at hbig
        omega
      exact ⟨hs, by omega⟩
    · have hdim : q - 1 ≤ 2 * d := degree_lower_psl_two_odd ρ hρ A e hp hp₂
        (by omega) (by omega) hK
      have hqd : q ≤ 3 * d := by omega
      have hqpow : q * q ^ 3 < (324 * s) * q ^ 3 := calc
        q * q ^ 3 = q ^ 4 := by ring
        _ ≤ (3 * d) ^ 4 := Nat.pow_le_pow_left hqd 4
        _ = 81 * d ^ 4 := by ring
        _ < 81 * (4 * (s * q ^ 3)) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
        _ = (324 * s) * q ^ 3 := by ring
      have hqlt : q < 324 * s := by
        by_contra! h
        exact (not_lt_of_ge (Nat.mul_le_mul_right _ h)) hqpow
      have hs : s ≤ 7 := by
        by_contra! h
        exact (not_lt_of_ge ((field_size_lower_of_large_extension (by omega)).trans hq3)) hqlt
      exact ⟨hs, by omega⟩
  have hmax : 4 * (s * q ^ 3) ≤ 4 * (7 * 2268 ^ 3) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hsmall.1 (Nat.pow_le_pow_left hsmall.2 3))
  have hmin : 1024 ^ 4 ≤ d ^ 4 := Nat.pow_le_pow_left hd 4
  exact (by decide : ¬ 1024 ^ 4 < 4 * (7 * 2268 ^ 3))
    ((hmin.trans_lt hbound).trans_le hmax)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
