import AdditiveDichotomyRebuild.TransverseControlReductionSimple

namespace AdditiveDichotomyRebuild.TransverseControlReduction
open GateSemantics PauliSamplingCoordinates
open OneSitePauliAlgebra hiding UnaryMatrix
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000

def binaryDet (v w : Bit → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0

def realProductTensor {n : ℕ} (c : ℝ) (v : Fin n → Bit → ℝ) : RealBinaryTensor n :=
  fun x => c * ∏ i, v i (x i)

def swapProductSum {n : ℕ} (c : ℝ) (v : Fin n → Bit → ℝ) (i j : Fin n) :
    RealBinaryTensor n := fun x => realProductTensor c v x +
      realProductTensor c (fun k => v (Equiv.swap i j k)) x

def spectatorProduct {n : ℕ} (v : Fin n → Bit → ℝ) (i j : Fin n) (x : Bits n) : ℝ :=
  ∏ k ∈ (Finset.univ.erase i).erase j, v k (x k)

theorem product_two_sites {n : ℕ} (v : Fin n → Bit → ℝ) (i j : Fin n) (hij : i ≠ j)
    (x : Bits n) :
    (∏ k, v k (x k)) = v i (x i) * v j (x j) * spectatorProduct v i j x := by
  rw [← Finset.mul_prod_erase Finset.univ (fun k => v k (x k)) (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => v k (x k))
    (show j ∈ Finset.univ.erase i by simp [hij.symm])]
  simp only [spectatorProduct, mul_assoc]

theorem spectatorProduct_swap {n : ℕ} (v : Fin n → Bit → ℝ) (i j : Fin n) (x : Bits n) :
    spectatorProduct (fun k => v (Equiv.swap i j k)) i j x = spectatorProduct v i j x := by
  apply Finset.prod_congr rfl
  intro k hk
  have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
  have hkj : k ≠ j := Finset.ne_of_mem_erase hk
  dsimp
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem swapProductSum_formula {n : ℕ} (c : ℝ) (v : Fin n → Bit → ℝ)
    (i j : Fin n) (hij : i ≠ j) (x : Bits n) :
    swapProductSum c v i j x = c * spectatorProduct v i j x *
      (v i (x i) * v j (x j) + v j (x i) * v i (x j)) := by
  simp only [swapProductSum, realProductTensor, product_two_sites v i j hij,
    product_two_sites (fun k => v (Equiv.swap i j k)) i j hij,
    Equiv.swap_apply_left, Equiv.swap_apply_right, spectatorProduct_swap]
  ring

theorem spectatorProduct_update {n : ℕ} (v : Fin n → Bit → ℝ) (i j : Fin n)
    (x : Bits n) (a b : Bit) :
    spectatorProduct v i j (Function.update (Function.update x j b) i a) =
      spectatorProduct v i j x := by
  apply Finset.prod_congr rfl
  intro k hk
  have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
  have hkj : k ≠ j := Finset.ne_of_mem_erase hk
  simp [Function.update_of_ne hki, Function.update_of_ne hkj]

theorem swapProductSum_update {n : ℕ} (c : ℝ) (v : Fin n → Bit → ℝ)
    (i j : Fin n) (hij : i ≠ j) (x : Bits n) (a b : Bit) :
    swapProductSum c v i j (Function.update (Function.update x j b) i a) =
      c * spectatorProduct v i j x * (v i a * v j b + v j a * v i b) := by
  rw [swapProductSum_formula c v i j hij, spectatorProduct_update]
  simp [hij, hij.symm]

/-- Heterogeneous simple factors cannot stay simple after adding the
same control with these two ordered ports exchanged. -/
theorem heterogeneous_swap_sum_not_simple {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (v : Fin n → Bit → ℝ) (hv : ∀ i, v i ≠ 0) (i j : Fin n)
    (hd : binaryDet (v i) (v j) ≠ 0) : ¬ IsSimpleRealTensor (swapProductSum c v i j) := by
  have hij : i ≠ j := by intro h; subst j; exact hd (by unfold binaryDet; ring)
  obtain ⟨base, hb⟩ : ∃ base : Bits n, ∀ k, v k (base k) ≠ 0 := by
    have he (k : Fin n) : ∃ b : Bit, v k b ≠ 0 := by
      by_contra h
      push Not at h
      exact hv k (funext h)
    choose base hb using he
    exact ⟨base, hb⟩
  have hr : spectatorProduct v i j base ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => hb k)
  intro hs
  have hm := portMinorsVanish_of_isSimpleRealTensor hs i
    (Function.update base j 0) (Function.update base j 1) 0 1
  simp only [swapProductSum_update c v i j hij] at hm
  have he : (c * spectatorProduct v i j base) ^ 2 * binaryDet (v i) (v j) ^ 2 = 0 := by
    dsimp [binaryDet]
    nlinarith [hm]
  exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hc hr)) (pow_ne_zero 2 hd) he

/-- A zero 2×2 determinant extracts an actual real proportionality factor. -/
theorem binaryDet_zero_proportional {v w : Bit → ℝ} (hv : v ≠ 0)
    (hd : binaryDet v w = 0) : ∃ r : ℝ, w = r • v := by
  obtain ⟨b, hb⟩ : ∃ b : Bit, v b ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  refine ⟨w b / v b, ?_⟩
  funext a
  simp only [Pi.smul_apply, smul_eq_mul]
  apply mul_left_cancel₀ hb
  field_simp
  fin_cases a <;> fin_cases b <;> dsimp [binaryDet] at hd ⊢ <;> nlinarith [hd]

/-- If all factor lines coincide, one actual common real factor and a
nonzero global scalar give the homogeneous tensor. -/
theorem all_binaryDet_zero_homogeneous {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (v : Fin (n + 1) → Bit → ℝ) (hv : ∀ i, v i ≠ 0)
    (hd : ∀ i j, binaryDet (v i) (v j) = 0) :
    ∃ (d : ℝ) (w : Bit → ℝ), d ≠ 0 ∧ w ≠ 0 ∧
      realProductTensor c v = realProductTensor d (fun _ => w) := by
  have he (i : Fin (n + 1)) : ∃ r : ℝ, v i = r • v 0 :=
    binaryDet_zero_proportional (hv 0) (hd 0 i)
  choose r hr using he
  have hn (i : Fin (n + 1)) : r i ≠ 0 := by
    intro hz
    exact hv i (by rw [hr i, hz, zero_smul])
  refine ⟨c * ∏ i, r i, v 0, mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)),
    hv 0, ?_⟩
  funext x
  simp only [realProductTensor]
  have hprod : (∏ i, v i (x i)) = ∏ i, r i * v 0 (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact congrFun (hr i) (x i)
  rw [hprod, Finset.prod_mul_distrib]
  ring

end
end AdditiveDichotomyRebuild.TransverseControlReduction
