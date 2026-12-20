import AdditiveDichotomyRebuild.NativeTetrahedralCubic
import AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

/-! A symmetric state on five wires cannot stay symmetric under the cubic
on its first three wires. The six exact weight-coordinate constraints
are sufficient, and ordered placement propagates this fact to larger
registers by fixing the spectator string. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics PauliSamplingCoordinates NumberConservingTower
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def leadingPlacement (k m : ℕ) : Placement k (k + m) :=
  ⟨Fin.castAdd m, Fin.castAdd_injective k m⟩

theorem fill_leadingPlacement {k m : ℕ} (x : Bits k) (z : Bits m) (u : Bits k) :
    fillPlacement (leadingPlacement k m) (Fin.append x z) u = Fin.append u z := by
  apply eq_of_restrict_eq_of_agreeOff
  · rw [restrict_fillPlacement]
    funext i
    exact (Fin.append_left _ _ i).symm
  · intro i hi
    rw [fillPlacement_agreeOff _ _ _ i hi]
    induction i using Fin.addCases with
    | left i => exact False.elim (hi ⟨i, rfl⟩)
    | right i => rw [Fin.append_right, Fin.append_right]

theorem applyMatrix_place_fiber {k n : ℕ} (p : Placement k n)
    (A : QubitMatrix k) (ψ : State n) (y : Bits n) :
    applyMatrix (place p A) ψ y =
      ∑ x : Bits k, A (restrict p y) x * ψ (fillPlacement p y x) := by
  classical
  calc
    _ = ∑ x : Bits n, if AgreeOff p x y then
          A (restrict p y) (restrict p x) * ψ (fillPlacement p y (restrict p x)) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : AgreeOff p x y
      · rw [place, ite_eq_left hx.symm, ite_eq_left hx, fillPlacement_restrict p y x hx]
      · have hy : ¬ AgreeOff p y x := fun h => hx h.symm
        simp only [place, ite_eq_right hx, ite_eq_right hy, zero_mul]
    _ = _ := sum_agreeOff p y (fun x => A (restrict p y) x * ψ (fillPlacement p y x))

theorem applyMatrix_leading_append {k m : ℕ} (A : QubitMatrix k)
    (ψ : State (k + m)) (x : Bits k) (z : Bits m) :
    applyMatrix (place (leadingPlacement k m) A) ψ (Fin.append x z) =
      applyMatrix A (fun u => ψ (Fin.append u z)) x := by
  rw [applyMatrix_place_fiber]
  have hx : restrict (leadingPlacement k m) (Fin.append x z) = x := by
    funext i
    exact Fin.append_left _ _ i
  simp only [hx, fill_leadingPlacement, applyMatrix]

def fiveWireCubic : QubitMatrix 5 := place (leadingPlacement 3 2) cubic

def WeightSymmetric {n : ℕ} (ψ : State n) : Prop :=
  ∀ x y : Bits n, weight x = weight y → ψ x = ψ y

theorem weightSymmetric_of_wireAction {n : ℕ} {ψ : State n}
    (h : ∀ σ : Equiv.Perm (Fin n), ∀ x, ψ (ProjectiveTower.wireAction σ x) = ψ x) :
    WeightSymmetric ψ := by
  intro x y hxy
  obtain ⟨σ, rfl⟩ := NativeCyclicChargeNormalizer.exists_wireAction_of_weight_eq hxy
  exact (h σ x).symm

private theorem weight_append {k m : ℕ} (x : Bits k) (z : Bits m) :
    weight (Fin.append x z) = weight x + weight z := by
  simp only [weight, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private def weightIndex (x : Bits 5) : Fin 6 :=
  ⟨weight x, by
    apply Nat.lt_succ_of_le
    calc
      weight x ≤ ∑ _ : Fin 5, 1 := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.le_of_lt_succ (x i).isLt
      _ = 5 := by simp⟩

private def initialBits (w : Fin 6) : Bits 5 :=
  fun i => if i.val < w.val then 1 else 0

private theorem weight_initialBits (w : Fin 6) : weight (initialBits w) = w.val := by
  have h : ∀ j : Fin 6, weight (initialBits j) = j.val := by decide
  exact h w

private def weightState (c : Fin 6 → ℂ) : State 5 := fun x => c (weightIndex x)

private def axisEntry : Fin 4 → Matrix Bit Bit ℤ :=
  ![1, !![0, 1; 1, 0], !![0, -1; 1, 0], !![1, 0; 0, -1]]

private def axisPhase (a : Fin 4) : ℂ := if a = 2 then Complex.I else 1

private theorem unary_entry (a : Fin 4) (y x : Bit) :
    unaryPauli a y x = axisPhase a * (axisEntry a y x : ℂ) := by
  fin_cases a <;> fin_cases y <;> fin_cases x <;>
    simp [axisEntry, axisPhase, unaryPauli, pauliX, pauliY, pauliZ]

private def cubicImag (y x : Bits 3) : ℤ :=
  (∑ p ∈ labelOrbit (representative 4), ∏ i, axisEntry (p i) (y i) (x i)) +
    ∑ p ∈ labelOrbit (representative 5), ∏ i, axisEntry (p i) (y i) (x i)

private theorem cubic_imaginary (y x : Bits 3) : cubic y x = Complex.I * (cubicImag y x : ℂ) := by
  have hy (j : Fin 6) (hj : j = 4 ∨ j = 5) (p : Label 3)
      (hp : p ∈ labelOrbit (representative j)) :
      ∏ i, axisPhase (p i) = Complex.I := by
    have hc : ∀ (k : Fin 6) (q : Label 3), (k = 4 ∨ k = 5) →
        q ∈ labelOrbit (representative k) →
        (Finset.univ.filter (fun i : Fin 3 => q i = 2)).card = 1 := by decide +kernel
    simp only [axisPhase, Finset.prod_ite, Finset.prod_const, one_pow, mul_one,
      hc j p hj hp, pow_one]
  have hentry (j : Fin 6) (hj : j = 4 ∨ j = 5) (p : Label 3)
      (hp : p ∈ labelOrbit (representative j)) :
      pauli p y x = Complex.I * ((∏ i, axisEntry (p i) (y i) (x i) : ℤ) : ℂ) := by
    simp only [pauli, tensor, unary_entry, Finset.prod_mul_distrib, Int.cast_prod, hy j hj p hp]
  simp only [cubic, cubicImag, orbitMatrix, Matrix.add_apply, Matrix.sum_apply,
    Int.cast_add, Int.cast_sum, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl (hentry 4 (Or.inl rfl))
  · exact Finset.sum_congr rfl (hentry 5 (Or.inr rfl))

private def leftBits (y : Bits 5) : Bits 3 := fun i => y (Fin.castAdd 2 i)

private def rightBits (y : Bits 5) : Bits 2 := fun i => y (Fin.natAdd 3 i)

private theorem append_bits (y : Bits 5) : Fin.append (leftBits y) (rightBits y) = y := by
  funext i
  induction i using Fin.addCases with
  | left i => exact Fin.append_left _ _ i
  | right i => exact Fin.append_right _ _ i

private def rowCoefficient (y : Bits 5) (w : Fin 6) : ℤ :=
  ∑ x : Bits 3, if weightIndex (Fin.append x (rightBits y)) = w then
    cubicImag (leftBits y) x else 0

private theorem cubic_weightState (c : Fin 6 → ℂ) (y : Bits 5) :
    applyMatrix fiveWireCubic (weightState c) y =
      Complex.I * ∑ w, (rowCoefficient y w : ℂ) * c w := by
  conv_lhs => rw [← append_bits y]
  rw [fiveWireCubic, applyMatrix_leading_append]
  simp only [applyMatrix, weightState, cubic_imaginary, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [rowCoefficient, Int.cast_sum, Int.cast_ite, Int.cast_zero,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private def witness : Fin 6 → Bits 5 × Bits 5 :=
  ![(![0,0,0,0,1], ![0,0,1,0,0]), (![0,0,0,1,1], ![0,0,1,0,1]),
    (![0,1,1,0,1], ![1,1,1,0,0]), (![0,1,1,1,1], ![1,1,1,0,1]),
    (![0,0,1,0,1], ![0,1,1,0,0]), (![0,0,1,1,1], ![0,1,1,0,1])]

private def witnessMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, -8, 0, 0; 0, 0, 0, 0, -8, 0; 0, 8, 0, 0, 0, 0;
    0, 0, 8, 0, 0, 0; -2, 0, 0, 0, 2, 0; 0, -2, 0, 0, 0, 2]

private theorem witness_weight (i : Fin 6) : weight (witness i).1 = weight (witness i).2 := by
  have h : ∀ j : Fin 6, weight (witness j).1 = weight (witness j).2 := by decide
  exact h i

private theorem witness_coefficients (i j : Fin 6) :
    rowCoefficient (witness i).1 j - rowCoefficient (witness i).2 j = witnessMatrix i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The two symmetry constraints have trivial common kernel at five wires. -/
theorem symmetric_cubic_kernel_five (ψ : State 5)
    (hψ : WeightSymmetric ψ) (hF : WeightSymmetric (applyMatrix fiveWireCubic ψ)) : ψ = 0 := by
  let c (i : Fin 6) := ψ (initialBits i)
  have hstate : ψ = weightState c := by
    funext x
    apply hψ
    rw [weight_initialBits]
    rfl
  rw [hstate] at hF
  have hrows (i : Fin 6) : ∑ j, (witnessMatrix i j : ℂ) * c j = 0 := by
    have h := hF (witness i).1 (witness i).2 (witness_weight i)
    rw [cubic_weightState, cubic_weightState] at h
    have he := mul_left_cancel₀ Complex.I_ne_zero h
    rw [← sub_eq_zero] at he
    rw [← Finset.sum_sub_distrib] at he
    simpa only [← sub_mul, ← Int.cast_sub, witness_coefficients] using he
  have h0 := hrows 0
  have h1 := hrows 1
  have h2 := hrows 2
  have h3 := hrows 3
  have h4 := hrows 4
  have h5 := hrows 5
  norm_num [witnessMatrix, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
  have c3 : c 3 = 0 := h0
  have c4 : c 4 = 0 := h1
  have c1 : c 1 = 0 := h2
  have c2 : c 2 = 0 := h3
  have c0 : c 0 = 0 := by linear_combination (-1 / 2 : ℂ) * h4 + c4
  have c5 : c 5 = 0 := by linear_combination (1 / 2 : ℂ) * h5 + c1
  rw [hstate]
  funext x
  change c (weightIndex x) = 0
  generalize weightIndex x = i
  fin_cases i <;> assumption

/-- A block of five wires gives the same kernel condition at any larger
width. No restriction is imposed on the spectators of that block. -/
theorem symmetric_cubic_kernel_leading (m : ℕ) (ψ : State (5 + m))
    (hψ : WeightSymmetric ψ)
    (hF : WeightSymmetric (applyMatrix (place (leadingPlacement 5 m) fiveWireCubic) ψ)) :
    ψ = 0 := by
  have hz (z : Bits m) : (fun x : Bits 5 => ψ (Fin.append x z)) = 0 := by
    apply symmetric_cubic_kernel_five
    · intro x y h
      apply hψ
      rw [weight_append, weight_append, h]
    · intro x y h
      rw [← applyMatrix_leading_append, ← applyMatrix_leading_append]
      apply hF
      rw [weight_append, weight_append, h]
  funext y
  let x : Bits 5 := fun i => y (Fin.castAdd m i)
  let z : Bits m := fun i => y (Fin.natAdd 5 i)
  have he : Fin.append x z = y := by
    funext i
    induction i using Fin.addCases with
    | left i => exact Fin.append_left _ _ i
    | right i => exact Fin.append_right _ _ i
  exact he ▸ congrFun (hz z) x

end
end AdditiveDichotomyRebuild.NativeTetrahedral
