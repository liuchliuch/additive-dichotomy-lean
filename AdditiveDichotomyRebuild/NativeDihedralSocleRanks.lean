import AdditiveDichotomyRebuild.NativeWeilFusionCapacityCenterless
import AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
import CFSG.GH74.GLS.Stage2.Final.ModelOrd

/-! The two unitary ranks in the dihedral sectors give different actual
simple groups. The proof uses the pinned unitary order formula. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits CFSG.LocalAnalysis.ComponentInitial
open CFSG.GH74.GLS.Stage2.Final.ModelOrd NativeWeilFusionCapacity
open scoped MatrixGroups

noncomputable section

variable {K : Type} [Field K] [Finite K]

/-- The actual standard special unitary orders are strictly increasing
between successive ranks at the four-element coefficient field. -/
theorem card_su_two_lt_succ (hK : Nat.card K = 4) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (StatedSU n 2 K) < Nat.card (StatedSU (n + 1) 2 K) := by
  let h : UnitaryFieldData 2 1 K := ⟨Nat.prime_two, by omega, by simpa using hK⟩
  let f (i : ℕ) : ℤ := (2 : ℤ) ^ i - (-1 : ℤ) ^ i
  have h1 : (Nat.card (StatedSU n 2 K) : ℤ) =
      (2 : ℤ) ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 2 n, f i := by
    simpa [f] using card_statedSU_int h hn
  have h2 : (Nat.card (StatedSU (n + 1) 2 K) : ℤ) =
      (2 : ℤ) ^ ((n + 1) * (n + 1 - 1) / 2) * ∏ i ∈ Finset.Icc 2 (n + 1), f i := by
    simpa [f] using card_statedSU_int h (n := n + 1) (by omega)
  have hmul : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  have htri : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
    rw [hmul]
    omega
  rw [Finset.prod_Icc_succ_top (by omega) f, htri, pow_add] at h2
  have he : (Nat.card (StatedSU (n + 1) 2 K) : ℤ) =
      (Nat.card (StatedSU n 2 K) : ℤ) * ((2 : ℤ) ^ n * f (n + 1)) := by
    rw [h1, h2]
    ring
  have hn' : (1 : ℤ) < (2 : ℤ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have hn'' : (1 : ℤ) < (2 : ℤ) ^ (n + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hf : 1 ≤ f (n + 1) := by
    unfold f
    rcases neg_one_pow_eq_or ℤ (n + 1) with hh | hh <;> rw [hh] <;> omega
  have hfac : 1 < (2 : ℤ) ^ n * f (n + 1) :=
    hn'.trans_le (le_mul_of_one_le_right (by positivity) hf)
  have hpos : 0 < (Nat.card (StatedSU n 2 K) : ℤ) := by
    exact_mod_cast (Nat.card_pos (α := StatedSU n 2 K))
  have hlt := lt_mul_of_one_lt_right hpos hfac
  rw [← he] at hlt
  exact_mod_cast hlt

/-- The quotient group at the smaller rank has strictly smaller order
than the centerless quotient group at the larger rank. -/
theorem no_psu_succ_equiv_of_centerless (hK : Nat.card K = 4) {n : ℕ} (hn : 1 ≤ n)
    (hc : Nat.gcd (n + 1) 3 = 1) :
    ¬ Nonempty (StatedProj (StatedSU n 2 K) ≃* StatedProj (StatedSU (n + 1) 2 K)) := by
  intro h
  obtain ⟨e⟩ := h
  let eq := centerlessProjectiveToSU hK (R := n + 1) (by omega) hc
  have hsurj : Nat.card (StatedProj (StatedSU n 2 K)) ≤ Nat.card (StatedSU n 2 K) :=
    Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)
  have he := Nat.card_congr (e.trans eq).toEquiv
  have hlt := card_su_two_lt_succ hK hn
  omega

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
