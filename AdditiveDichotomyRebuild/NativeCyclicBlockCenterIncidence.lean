import AdditiveDichotomyRebuild.GateSemantics
import Mathlib.Data.ZMod.Basic

/-! The size-k coordinate incidence vectors span the literal sum-zero
hyperplane over the field of three elements. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev Exponents (n : ℕ) := Fin n → ZMod 3

def sumCoordinates (n : ℕ) : Exponents n →ₗ[ZMod 3] ZMod 3 where
  toFun t := ∑ i, t i
  map_add' t s := by simp [Finset.sum_add_distrib]
  map_smul' a t := by simp [Finset.mul_sum, smul_eq_mul]

def sumZero (n : ℕ) : Submodule (ZMod 3) (Exponents n) :=
  (sumCoordinates n).ker

def incidence {n : ℕ} (S : Finset (Fin n)) : Exponents n :=
  fun i => if i ∈ S then 1 else 0

def blockIncidenceSpan (n k : ℕ) : Submodule (ZMod 3) (Exponents n) :=
  Submodule.span (ZMod 3) (Set.range (fun S : {S : Finset (Fin n) // S.card = k} => incidence S.val))

theorem sumCoordinates_incidence {n : ℕ} (S : Finset (Fin n)) :
    sumCoordinates n (incidence S) = (S.card : ZMod 3) := by
  classical
  change (∑ i : Fin n, if i ∈ S then (1 : ZMod 3) else 0) = (S.card : ZMod 3)
  rw [Finset.sum_boole]
  congr 2
  ext i
  simp

private theorem blockIncidenceSpan_le_sumZero {n k : ℕ} (hk : 3 ∣ k) :
    blockIncidenceSpan n k ≤ sumZero n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S,rfl⟩
  change sumCoordinates n (incidence S.val) = 0
  rw [sumCoordinates_incidence, S.property]
  obtain ⟨m,rfl⟩ := hk
  rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem incidence_insert_sub {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (S : Finset (Fin n)) (hi : i ∉ S) (hj : j ∉ S) :
    incidence (insert i S) - incidence (insert j S) =
      Pi.single i (1 : ZMod 3) - Pi.single j (1 : ZMod 3) := by
  classical
  funext l
  by_cases he : l = i
  · subst l
    simp [incidence, hij, hi, Pi.single_eq_of_ne]
  · by_cases hej : l = j
    · subst l
      simp [incidence, Ne.symm hij, hj, Pi.single_eq_of_ne]
    · by_cases hs : l ∈ S <;> simp [incidence, he, hej, hs, Pi.single_eq_of_ne]

theorem single_sub_single_mem_blockIncidenceSpan {n k : ℕ} (hk₁ : 1 ≤ k) (hk : k < n)
    (i j : Fin n) :
    Pi.single i (1 : ZMod 3) - Pi.single j (1 : ZMod 3) ∈ blockIncidenceSpan n k := by
  classical
  by_cases h : i = j
  · subst j
    simp
  let all : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩
  have hall : all.card = n-1-1 := by
    rw [show all = (Finset.univ.erase i).erase j from rfl, Finset.card_erase_of_mem hj,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  obtain ⟨S,hsub,hS⟩ := Finset.exists_subset_card_eq
    (show k-1 ≤ all.card by rw [hall]; omega)
  have hni : i ∉ S := by
    intro hi
    exact (Finset.notMem_erase i Finset.univ) (Finset.mem_erase.mp (hsub hi)).2
  have hnj : j ∉ S := fun he => (Finset.notMem_erase j _) (hsub he)
  have hci : (insert i S).card = k := by rw [Finset.card_insert_of_notMem hni, hS]; omega
  have hcj : (insert j S).card = k := by rw [Finset.card_insert_of_notMem hnj, hS]; omega
  rw [← incidence_insert_sub i j h S hni hnj]
  apply (blockIncidenceSpan n k).sub_mem
  · exact Submodule.subset_span ⟨⟨insert i S,hci⟩,rfl⟩
  · exact Submodule.subset_span ⟨⟨insert j S,hcj⟩,rfl⟩

theorem blockIncidenceSpan_eq_sumZero {n k : ℕ} (hk₁ : 1 ≤ k) (hk : k < n) (h₃ : 3 ∣ k) :
    blockIncidenceSpan n k = sumZero n := by
  classical
  refine le_antisymm (blockIncidenceSpan_le_sumZero h₃) ?_
  intro t ht
  let a : Fin n := ⟨0, by omega⟩
  have hsum : ∑ i, t i = 0 := ht
  have he : t = ∑ i : Fin n, t i • (Pi.single i (1 : ZMod 3) - Pi.single a (1 : ZMod 3)) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hsum, zero_mul, sub_zero, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact single_sub_single_mem_blockIncidenceSpan hk₁ hk i a

theorem map_blockIncidenceSpan_le_closure {Γ : Type*} [Group Γ] {n k : ℕ}
    (F : Multiplicative (Exponents n) →* Γ) {t : Exponents n} (ht : t ∈ blockIncidenceSpan n k) :
    F (Multiplicative.ofAdd t) ∈ Subgroup.closure
      (Set.range (fun S : {S : Finset (Fin n) // S.card = k} =>
        F (Multiplicative.ofAdd (incidence S.val)))) := by
  let H := Subgroup.closure (Set.range (fun S : {S : Finset (Fin n) // S.card = k} =>
    F (Multiplicative.ofAdd (incidence S.val))))
  change F (Multiplicative.ofAdd t) ∈ H
  induction ht using Submodule.span_induction with
  | mem t ht =>
    rcases ht with ⟨S,rfl⟩
    exact Subgroup.subset_closure ⟨S,rfl⟩
  | zero =>
    exact (map_one F).symm ▸ H.one_mem
  | add t s ht hs ihT ihS =>
    change F (Multiplicative.ofAdd t * Multiplicative.ofAdd s) ∈ H
    rw [map_mul]
    exact H.mul_mem ihT ihS
  | smul z t ht ih =>
    have hZ : (z.val : ZMod 3) = z := ZMod.natCast_zmod_val z
    rw [← hZ, Nat.cast_smul_eq_nsmul]
    change F ((Multiplicative.ofAdd t) ^ z.val) ∈ H
    rw [map_pow]
    exact H.pow_mem ih _

/-- Every represented sum-zero element belongs to the subgroup generated
by the represented size-k block centers. -/
theorem sumZero_mem_blockCenterClosure {Γ : Type*} [Group Γ] {n k : ℕ}
    (hk₁ : 1 ≤ k) (hk : k < n) (h₃ : 3 ∣ k)
    (F : Multiplicative (Exponents n) →* Γ) {t : Exponents n} (ht : t ∈ sumZero n) :
    F (Multiplicative.ofAdd t) ∈ Subgroup.closure
      (Set.range (fun S : {S : Finset (Fin n) // S.card = k} =>
        F (Multiplicative.ofAdd (incidence S.val)))) :=
  map_blockIncidenceSpan_le_closure F ((blockIncidenceSpan_eq_sumZero hk₁ hk h₃).symm ▸ ht)

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
