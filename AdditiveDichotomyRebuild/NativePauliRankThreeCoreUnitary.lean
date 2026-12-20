import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOrder
import CFSG.ClassicalGroups.Unitary.Finite

/-! Hermitian norm levels of the natural unitary group over the actual
four-element field. Transitivity is the existing CFSG special-unitary result. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

abbrev sigmaFour (K : Type) [Field K] [Finite K] [CharP K 2] :=
  unitaryInvolution K 2 1

abbrev naturalSU (K : Type) [Field K] [Finite K] [CharP K 2] (n : ℕ) :=
  SUid (sigmaFour K) n

def binaryHermitianNorm {n : ℕ} (x : Fin n → K) : ZMod 2 :=
  ∑ i, if x i = 0 then 0 else 1

omit [Fintype K] [CharP K 2] in
@[simp] theorem binaryHermitianNorm_zero (n : ℕ) :
    binaryHermitianNorm (0 : Fin n → K) = 0 := by simp [binaryHermitianNorm]

def hermitianZero {n : ℕ} : Finset (Fin n → K) :=
  Finset.univ.filter fun x => binaryHermitianNorm x = 0

def hermitianNonzero {n : ℕ} : Finset (Fin n → K) :=
  Finset.univ.filter fun x => binaryHermitianNorm x ≠ 0

private theorem norm_coordinate (hK : Fintype.card K = 4) (c : K) :
    sigmaFour K c * c = if c = 0 then 0 else 1 := by
  by_cases hc : c = 0
  · subst c
    simp
  · rw [ite_eq_right hc, sigmaFour, unitaryInvolution_apply, pow_one, ← pow_succ]
    have h := FiniteField.pow_card_sub_one_eq_one c hc
    simpa only [hK] using h

theorem herm_binary_norm (hK : Fintype.card K = 4) {n : ℕ} (x : Fin n → K) :
    herm (sigmaFour K) x x = ZMod.castHom (m := 2) (n := 2) dvd_rfl K (binaryHermitianNorm x) := by
  rw [herm_def,binaryHermitianNorm,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_coordinate hK]
  split_ifs <;> simp

/-- Actual transitivity of the special unitary matrices, on both nonzero
Hermitian norm levels, after restriction to the binary norm values. -/
theorem naturalSU_transitive_hermitian_level (hK : Fintype.card K = 4)
    {n : ℕ} (hn : 4 ≤ n) {x y : Fin n → K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : binaryHermitianNorm x = binaryHermitianNorm y) :
    ∃ g : naturalSU K n, g • x = y := by
  have hK' : Nat.card K = (2^1)^2 := by simp [Nat.card_eq_fintype_card,hK]
  have hσ : IsUnitaryInvolution (sigmaFour K) := isUnitaryInvolution_unitaryInvolution hK'
  have hbin : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hbin (binaryHermitianNorm x) with h₀ | h₁
  · have hx₀ : herm (sigmaFour K) x x = 0 := by
      simpa only [h₀, map_zero] using herm_binary_norm hK x
    have hy₀ : herm (sigmaFour K) y y = 0 := by
      simpa only [← hxy, h₀, map_zero] using herm_binary_norm hK y
    obtain ⟨g,_,he⟩ := exists_mem_T_smul_eq_of_iso hσ (by omega) hx hx₀ hy hy₀
    exact ⟨g,he⟩
  · have hx₁ : herm (sigmaFour K) x x = 1 := by
      simpa only [h₁, map_one] using herm_binary_norm hK x
    have hy₁ : herm (sigmaFour K) y y = 1 := by
      simpa only [← hxy, h₁, map_one] using herm_binary_norm hK y
    obtain ⟨g,_,he⟩ := exists_mem_T_smul_eq_of_norm_one hσ (Or.inl hn) hx₁ hy₁
    exact ⟨g,he⟩

private def binarySign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

private theorem binarySign_add (x y : ZMod 2) :
    binarySign (x+y) = binarySign x * binarySign y := by
  revert x y
  decide

omit [Fintype K] [CharP K 2] in
private theorem sum_sign {n : ℕ} (s : Finset (Fin n)) (x : Fin n → K) :
    binarySign (∑ i ∈ s, if x i = 0 then 0 else 1) =
      ∏ i ∈ s, if x i = 0 then (1:ℤ) else -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [binarySign]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,binarySign_add,ih]
    by_cases h : x i = 0 <;> simp [binarySign,h]

omit [CharP K 2] in
private theorem hermitian_signed_sum (hK : Fintype.card K = 4) (n : ℕ) :
    (∑ x : Fin n → K, binarySign (binaryHermitianNorm x)) = (-2:ℤ)^n := by
  classical
  have hx (x : Fin n → K) : binarySign (binaryHermitianNorm x) =
      ∏ i, if x i = 0 then (1:ℤ) else -1 := sum_sign Finset.univ x
  simp only [hx]
  have hdelta : (∑ c : K, if c = 0 then (1:ℤ) else -1) = -2 := by
    calc
      _ = (∑ c : K, if c = 0 then (2:ℤ) else 0) - ∑ c : K, (1:ℤ) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : c = 0 <;> simp [hc]
      _ = _ := by simp [hK]
  simpa only [Fintype.piFinset_univ,hdelta,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Finset.sum_prod_piFinset (ι := Fin n) (Finset.univ : Finset K)
      (fun _ c => if c = 0 then (1:ℤ) else -1))

omit [CharP K 2] in
/-- The signed difference of the two Hermitian norm level sizes is the
product of the signed counts in the four-element coordinates. -/
theorem hermitian_signed_counts (hK : Fintype.card K = 4) (n : ℕ) :
    ((hermitianZero (K := K) (n := n)).card:ℤ) -
      ((hermitianNonzero (K := K) (n := n)).card:ℤ) = (-2:ℤ)^n := by
  classical
  rw [← hermitian_signed_sum hK n]
  simp [binarySign, Finset.sum_ite, hermitianZero, hermitianNonzero, sub_eq_add_neg]

omit [CharP K 2] in
theorem hermitian_level_cardinalities (hK : Fintype.card K = 4) (k : ℕ) :
    ((hermitianZero (K := K) (n := k+1)).card:ℤ) =
      2^(2*k+1) + (if Even (k+1) then (2:ℤ)^k else -2^k) ∧
    ((hermitianNonzero (K := K) (n := k+1)).card:ℤ) =
      2^(2*k+1) - (if Even (k+1) then (2:ℤ)^k else -2^k) := by
  have htotal : ((hermitianZero (K := K) (n := k+1)).card:ℤ) +
      ((hermitianNonzero (K := K) (n := k+1)).card:ℤ) = (4:ℤ)^(k+1) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k+1) → K))) (fun x => binaryHermitianNorm x = 0)
    have hcard : Fintype.card (Fin (k+1) → K) = 4^(k+1) := by
      simp [hK]
    rw [Finset.card_univ,hcard] at h
    exact_mod_cast h
  have hs := hermitian_signed_counts hK (k+1)
  rw [show (4:ℤ) = 2^2 by norm_num,← pow_mul,show 2*(k+1) = 2*k+1+1 by omega,pow_succ'] at htotal
  by_cases he : Even (k+1)
  · rw [he.neg_pow (2:ℤ),pow_succ'] at hs
    simp only [ite_eq_left he]
    constructor <;> omega
  · have ho : Odd (k+1) := Nat.not_even_iff_odd.mp he
    rw [ho.neg_pow (2:ℤ),pow_succ'] at hs
    simp only [ite_eq_right he]
    constructor <;> omega

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
