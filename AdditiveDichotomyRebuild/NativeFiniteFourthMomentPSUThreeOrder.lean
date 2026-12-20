import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSL2Orders
import CFSG.Adapters.LieModelUnitaryOuter
import CFSG.GH74.GLS.IVK.Proofs2.Lemma44bOrd

/-! The exact unitary rank-one group order cancels the diagonal
outer factor in the actual projective fourth-moment bound. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.GH74.GLS.IVK.Proofs2.Lemma44bOrd
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter

noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- The unitary rank-one socle order, including its actual scalar factor. -/
theorem card_psu_three_mul_diagonal {S : Type} [Group S] {p f : ℕ}
    (h : LieModel S .PSU 3 p f) :
    Nat.card S * Nat.gcd 3 (p^f+1) = (p^f)^3 * ((p^f)^2-1) * ((p^f)^3+1) := by
  obtain ⟨⟨hp,hf,-,-⟩,K,hK,hfin,hcard,⟨e⟩⟩ := h.statedClassicalModel_of_ne_zero (by decide)
  let : Field K := hK
  let : Finite K := hfin
  have hU : UnitaryFieldData p f K := ⟨hp,hf,by rw [hcard,← pow_mul,mul_comm]⟩
  rw [Nat.card_congr e.toEquiv]
  exact card_statedProj_statedSU_three_mul hU

/-- Bound the original almost-simple projective image by the exact
rank-one unitary order times the field and graph factor. -/
theorem projective_order_le_psu_three {Q : Type} [Group Q] [Finite Q]
    (A : AlmostSimpleData Q) {p f : ℕ} (h : LieModel A.simpleSubgroup .PSU 3 p f) :
    Nat.card Q ≤ 2*f*((p^f)^3 * ((p^f)^2-1) * ((p^f)^3+1)) := by
  have hne : p^f ≠ 2 := fun he => h.admissible.2.2.2 (Prod.ext rfl he)
  have hout := h.card_outer_psu (by decide : 3 ≤ 3) (by simp [hne])
  have hidx : A.simpleSubgroup.index ≤ 2*f*Nat.gcd 3 (p^f+1) := by
    have hs := h.admissible.2.1
    have hpos : 0 < Nat.gcd 3 (p^f+1) := Nat.gcd_pos_of_pos_left _ (by decide)
    have hh := index_dvd_card_outer A
    change A.simpleSubgroup.index ∣ Nat.card
      (CFSG.ComponentClassification.OuterAutomorphisms.Outer A.simpleSubgroup) at hh
    rw [hout] at hh
    exact Nat.le_of_dvd (by positivity) hh
  calc
    Nat.card Q = Nat.card A.simpleSubgroup * A.simpleSubgroup.index :=
      A.simpleSubgroup.card_mul_index.symm
    _ ≤ Nat.card A.simpleSubgroup * (2*f*Nat.gcd 3 (p^f+1)) :=
      Nat.mul_le_mul_left _ hidx
    _ = 2*f*((p^f)^3 * ((p^f)^2-1) * ((p^f)^3+1)) := by
      rw [← card_psu_three_mul_diagonal h]
      ring

/-- All unitary rank-one socles over fields of size at most 64 are
absent in faithful degree at least (2^{14}) and fourth moment below four. -/
theorem no_small_field_psu_three_socle_of_small_fourth_moment
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : 2^14 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hq : p^f ≤ 64) (h : LieModel A.simpleSubgroup .PSU 3 p f) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let Q := G ⧸ Subgroup.center G
  have hh := (Nat.pow_le_pow_left h.admissible.1.two_le f).trans hq
  have hf : f ≤ 6 := by
    by_contra! hf
    have h2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 7 ≤ f by omega)
    omega
  have hcard : Nat.card Q ≤ 2*6*(64^3*((64:ℕ)^2-1)*(64^3+1)) :=
    (projective_order_le_psu_three A h).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hf)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hq _)
        (Nat.sub_le_sub_right (Nat.pow_le_pow_left hq _) _)) (Nat.add_le_add_right
          (Nat.pow_le_pow_left hq _) _)))
  have hn : 0 < (Nat.card Q : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hlt : (Fintype.card ι)^4 < 4 * Nat.card Q := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hm).trans_lt
      (mul_lt_mul_of_pos_right hm hn)
  have hmin : (2^14 : ℕ)^4 ≤ (Fintype.card ι)^4 := Nat.pow_le_pow_left hd 4
  exact (by decide : ¬ (2^14 : ℕ)^4 < 4*(2*6*(64^3*(64^2-1)*(64^3+1))))
    ((hmin.trans_lt hlt).trans_le (Nat.mul_le_mul_left _ hcard))

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
