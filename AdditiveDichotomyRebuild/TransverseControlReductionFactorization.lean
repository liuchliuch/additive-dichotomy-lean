import AdditiveDichotomyRebuild.GateSemantics

namespace AdditiveDichotomyRebuild.TransverseControlReduction
open GateSemantics
open scoped BigOperators
noncomputable section

/-- The actual real coefficient array in the X/Y tensor basis. -/
abbrev RealBinaryTensor (n : ℕ) := Bits n → ℝ

/-- Every two by two minor of every one-port flattening vanishes. -/
def PortMinorsVanish {n : ℕ} (f : RealBinaryTensor n) : Prop :=
  ∀ (i : Fin n) (x y : Bits n) (a b : Bit),
    f (Function.update x i a) * f (Function.update y i b) =
      f (Function.update x i b) * f (Function.update y i a)

/-- A scalar times an actual product of real unary coefficient vectors. -/
def IsSimpleRealTensor {n : ℕ} (f : RealBinaryTensor n) : Prop :=
  ∃ (c : ℝ) (v : Fin n → Bit → ℝ), ∀ x, f x = c * ∏ i, v i (x i)

/-- The nonzero pivot determines each unary factor without any choices. -/
def pivotFactors {n : ℕ} (f : RealBinaryTensor n) (base : Bits n) :
    Fin n → Bit → ℝ := fun i b => f (Function.update base i b) / f base

@[simp] theorem pivotFactors_at_base {n : ℕ} {f : RealBinaryTensor n} {base : Bits n}
    (hb : f base ≠ 0) (i : Fin n) : pivotFactors f base i (base i) = 1 := by
  simp [pivotFactors, hb]

theorem pivotFactors_nonzero {n : ℕ} {f : RealBinaryTensor n} {base : Bits n}
    (hb : f base ≠ 0) (i : Fin n) : pivotFactors f base i ≠ 0 := by
  intro hz
  have h := congrFun hz (base i)
  exact one_ne_zero (by simpa only [pivotFactors_at_base hb, Pi.zero_apply] using h)

/-- The minor equation supplies the next update whenever that port still
has its original pivot value. This is the local step in the product proof. -/
theorem pivot_update_step {n : ℕ} {f : RealBinaryTensor n}
    (hm : PortMinorsVanish f) {base : Bits n} (hb : f base ≠ 0)
    (z : Bits n) (i : Fin n) (b : Bit) (hi : z i = base i) :
    f (Function.update z i b) = pivotFactors f base i b * f z := by
  have h := hm i base z (base i) b
  rw [Function.update_eq_self, ← hi, Function.update_eq_self] at h
  unfold pivotFactors
  apply (mul_left_cancel₀ hb)
  calc
    f base * f (Function.update z i b) = f (Function.update base i b) * f z := h
    _ = f base * (f (Function.update base i b) / f base * f z) := by field_simp

/-- Updating the finite set of ports proves the factorization directly,
including the empty tensor and every zero coefficient away from the pivot. -/
theorem factorization_at_nonzero_pivot {n : ℕ} {f : RealBinaryTensor n}
    (hm : PortMinorsVanish f) {base : Bits n} (hb : f base ≠ 0) (x : Bits n) :
    f x = f base * ∏ i, pivotFactors f base i (x i) := by
  classical
  have h (s : Finset (Fin n)) :
      f (s.piecewise x base) = f base * ∏ i ∈ s, pivotFactors f base i (x i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.piecewise_insert]
        rw [pivot_update_step hm hb _ i (x i) (by simp [hi])]
        rw [ih, Finset.prod_insert hi]
        ring
  simpa using h Finset.univ

/-- Vanishing one-port minors force a genuine simple real tensor. Each
factor has value one at its selected pivot coordinate, hence is nonzero. -/
theorem all_port_minors_factorization {n : ℕ} {f : RealBinaryTensor n}
    (hm : PortMinorsVanish f) (hf : f ≠ 0) :
    ∃ base : Bits n, f base ≠ 0 ∧
      (∀ i, pivotFactors f base i (base i) = 1) ∧
      (∀ i, pivotFactors f base i ≠ 0) ∧
      ∀ x, f x = f base * ∏ i, pivotFactors f base i (x i) := by
  obtain ⟨base, hb⟩ : ∃ base, f base ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  exact ⟨base, hb, pivotFactors_at_base hb, pivotFactors_nonzero hb,
    factorization_at_nonzero_pivot hm hb⟩

theorem zero_isSimpleRealTensor (n : ℕ) : IsSimpleRealTensor (0 : RealBinaryTensor n) :=
  ⟨0, fun _ _ => 1, by simp⟩

theorem isSimpleRealTensor_of_portMinorsVanish {n : ℕ} {f : RealBinaryTensor n}
    (hm : PortMinorsVanish f) : IsSimpleRealTensor f := by
  by_cases hf : f = 0
  · rw [hf]
    exact zero_isSimpleRealTensor n
  · obtain ⟨base, hb, _, _, he⟩ := all_port_minors_factorization hm hf
    exact ⟨f base, pivotFactors f base, he⟩

/-- A nonsimple coefficient tensor supplies an actual nonvanishing port
minor; the port and four computational coefficient entries are witnesses. -/
theorem not_simple_exists_port_minor {n : ℕ} {f : RealBinaryTensor n}
    (hf : ¬ IsSimpleRealTensor f) :
    ∃ (i : Fin n) (x y : Bits n) (a b : Bit),
      f (Function.update x i a) * f (Function.update y i b) ≠
        f (Function.update x i b) * f (Function.update y i a) := by
  by_contra h
  push Not at h
  exact hf (isSimpleRealTensor_of_portMinorsVanish h)

/-- The actual coefficient slice at a specified port. -/
def coefficientPortSlice {n : ℕ} (f : RealBinaryTensor (n + 1))
    (i : Fin (n + 1)) (b : Bit) : RealBinaryTensor n :=
  fun x => f (Fin.insertNth (α := fun _ => Bit) i b x)

/-- A nonzero two by two minor proves independence of the actual X and Y
coefficient slices as real functions on the remaining ports. -/
theorem nonzero_minor_independent_slices {n : ℕ} {f : RealBinaryTensor (n + 1)}
    (i : Fin (n + 1)) (x y : Bits n)
    (hm : coefficientPortSlice f i 0 x * coefficientPortSlice f i 1 y ≠
      coefficientPortSlice f i 1 x * coefficientPortSlice f i 0 y) :
    LinearIndependent ℝ ![coefficientPortSlice f i 0, coefficientPortSlice f i 1] := by
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
  constructor
  · intro hz
    apply hm
    simp [hz]
  · intro c hc
    have hx := congrFun hc x
    have hy := congrFun hc y
    simp only [Pi.smul_apply, smul_eq_mul] at hx hy
    apply hm
    rw [← hx, ← hy]
    ring

/-- In a binary coefficient tensor, any nonzero port minor uses its two
distinct labels. Thus nonsimplicity selects actual independent X/Y slices. -/
theorem not_simple_exists_independent_port {n : ℕ} {f : RealBinaryTensor (n + 1)}
    (hf : ¬ IsSimpleRealTensor f) :
    ∃ i : Fin (n + 1),
      LinearIndependent ℝ ![coefficientPortSlice f i 0, coefficientPortSlice f i 1] := by
  obtain ⟨i, x, y, a, b, hm⟩ := not_simple_exists_port_minor hf
  have he (z : Bits (n + 1)) (c : Bit) :
      f (Function.update z i c) = coefficientPortSlice f i c (Fin.removeNth i z) := by
    simp only [coefficientPortSlice, Fin.insertNth_removeNth]
  rw [he x a, he y b, he x b, he y a] at hm
  refine ⟨i, ?_⟩
  fin_cases a <;> fin_cases b
  · exact False.elim (hm rfl)
  · exact nonzero_minor_independent_slices i (Fin.removeNth i x) (Fin.removeNth i y) hm
  · exact nonzero_minor_independent_slices i (Fin.removeNth i x) (Fin.removeNth i y) hm.symm
  · exact False.elim (hm rfl)

/-- If no actual port has independent slices, the real coefficient tensor
is simple. This derives the decomposition rather than assuming it. -/
theorem simple_of_no_independent_port {n : ℕ} {f : RealBinaryTensor (n + 1)}
    (h : ∀ i : Fin (n + 1),
      ¬ LinearIndependent ℝ ![coefficientPortSlice f i 0, coefficientPortSlice f i 1]) :
    IsSimpleRealTensor f := by
  by_contra hf
  obtain ⟨i, hi⟩ := not_simple_exists_independent_port hf
  exact h i hi

/-- A useful source-facing dichotomy for the literal real coefficient
array, with no supplied rank or Schmidt decomposition. -/
theorem simple_or_independent_port {n : ℕ} (f : RealBinaryTensor (n + 1)) :
    IsSimpleRealTensor f ∨ ∃ i : Fin (n + 1),
      LinearIndependent ℝ ![coefficientPortSlice f i 0, coefficientPortSlice f i 1] := by
  by_cases hf : IsSimpleRealTensor f
  · exact Or.inl hf
  · exact Or.inr (not_simple_exists_independent_port hf)

theorem unary_product_update {n : ℕ} (v : Fin n → Bit → ℝ)
    (x : Bits n) (i : Fin n) (a : Bit) :
    (∏ j, v j (Function.update x i a j)) =
      v i a * ∏ j ∈ Finset.univ.erase i, v j (x j) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun j => v j (Function.update x i a j))
    (Finset.mem_univ i)]
  rw [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Actual product tensors have vanishing one-port minors. -/
theorem portMinorsVanish_of_isSimpleRealTensor {n : ℕ} {f : RealBinaryTensor n}
    (hf : IsSimpleRealTensor f) : PortMinorsVanish f := by
  obtain ⟨c, v, hf⟩ := hf
  intro i x y a b
  simp only [hf, unary_product_update]
  ring

theorem isSimpleRealTensor_iff_portMinorsVanish {n : ℕ} (f : RealBinaryTensor n) :
    IsSimpleRealTensor f ↔ PortMinorsVanish f :=
  ⟨portMinorsVanish_of_isSimpleRealTensor, isSimpleRealTensor_of_portMinorsVanish⟩

/-- Nonzero simple tensors have nonzero scalar and nonzero local factors;
this is not an additional premise on the decomposition. -/
theorem nonzero_simple_normalized_factorization {n : ℕ} {f : RealBinaryTensor n}
    (hf : IsSimpleRealTensor f) (hne : f ≠ 0) :
    ∃ base : Bits n, f base ≠ 0 ∧
      (∀ i, pivotFactors f base i (base i) = 1) ∧
      (∀ i, pivotFactors f base i ≠ 0) ∧
      ∀ x, f x = f base * ∏ i, pivotFactors f base i (x i) :=
  all_port_minors_factorization (portMinorsVanish_of_isSimpleRealTensor hf) hne

end
end AdditiveDichotomyRebuild.TransverseControlReduction
