import AdditiveDichotomyRebuild.NumberConservingTower
import AdditiveDichotomyRebuild.OneSitePauliAlgebra

/-! Exact physical transposition traces in the tensor-Z parity sectors.
Two equal swapped bits use one free coordinate. An untouched wire is
then uniquely determined by the specified parity. -/
namespace AdditiveDichotomyRebuild.NativeParityTranspositionTrace

open GateSemantics ProjectiveTower NumberConservingTower OneSitePauliAlgebra
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The original computational eigenbasis of the tensor-Z parity sector. -/
abbrev parityLabels (n : ℕ) (e : Bit) := {x : Bits n // weight x % 2 = e.val}

def tensorZParityRestriction {n : ℕ} (e : Bit) (U : QubitMatrix n) :
    Matrix (parityLabels n e) (parityLabels n e) ℂ :=
  U.submatrix Subtype.val Subtype.val

private theorem pauliZ_diag (b : Bit) : pauliZ b b = (-1 : ℂ)^b.val := by
  fin_cases b <;> norm_num [pauliZ]

private theorem pauliZ_offDiag {a b : Bit} (h : a ≠ b) : pauliZ a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [pauliZ]

theorem tensorZ_apply {n : ℕ} (y x : Bits n) :
    tensorPower pauliZ n y x = if y = x then (-1 : ℂ)^weight x else 0 := by
  by_cases h : y = x
  · subst y
    simp only [tensorPower,ite_eq_left rfl,pauliZ_diag,weight]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (pauliZ_offDiag hi)

theorem tensorZ_diag_eq_iff_parity {n : ℕ} (x : Bits n) (e : Bit) :
    tensorPower pauliZ n x x = (-1:ℂ)^e.val ↔ weight x % 2 = e.val := by
  rw [tensorZ_apply,ite_eq_left rfl]
  have hp : (-1:ℂ)^weight x = (-1:ℂ)^(weight x % 2) := by
    nth_rw 1 [← Nat.mod_add_div (weight x) 2]
    rw [pow_add,pow_mul]
    norm_num
  rw [hp]
  constructor
  · intro h
    have hx := Nat.mod_lt (weight x) (by decide : 0 < 2)
    have he := e.isLt
    by_contra hne
    have hc : (weight x % 2 = 0 ∧ e.val = 1) ∨
        (weight x % 2 = 1 ∧ e.val = 0) := by omega
    rcases hc with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> norm_num [ha,hb] at h
  · intro h
    rw [h]

/-- Every wire permutation preserves both actual parity sectors. -/
theorem wireAction_preserves_parity {n : ℕ} (σ : Equiv.Perm (Fin n))
    (e : Bit) (x : parityLabels n e) : weight (wireAction σ x.val) % 2 = e.val := by
  rw [weight_wireAction]
  exact x.property

private theorem wireAction_swap_fixed_iff {n : ℕ} (a b : Fin n) (x : Bits n) :
    wireAction (Equiv.swap a b) x = x ↔ x a = x b := by
  constructor
  · intro h
    have hh := congrFun h a
    simpa using hh.symm
  · intro h
    funext i
    by_cases ha : i = a
    · subst i
      simp [h]
    · by_cases hb : i = b
      · subst i
        simp [h]
      · simp [Equiv.swap_apply_of_ne_of_ne ha hb]

private abbrev FreeWires {n : ℕ} (b c : Fin n) := {i : Fin n // i ≠ b ∧ i ≠ c}

private theorem card_freeWires {n : ℕ} (b c : Fin n) (hcb : c ≠ b) :
    Fintype.card (FreeWires b c) = n-2 := by
  classical
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun i : Fin n => i ≠ b ∧ i ≠ c)) =
      ((Finset.univ : Finset (Fin n)).erase b).erase c := by
    ext i
    simp [and_comm]
  rw [he,Finset.card_erase_of_mem (by simpa using hcb),
    Finset.card_erase_of_mem (Finset.mem_univ b),Finset.card_univ,Fintype.card_fin]
  omega

private def mergeExtend {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (f : FreeWires b c → Bit) : Bits n := fun i =>
  if hic : i = c then 0 else if hib : i = b then f ⟨a,hab,hac⟩ else f ⟨i,hib,hic⟩

private def erasedWeight {n : ℕ} (c : Fin n) (x : Bits n) : ℕ :=
  ∑ i ∈ Finset.univ.erase c, (x i).val

private theorem weight_eq_erasedWeight {n : ℕ} (c : Fin n) (x : Bits n) :
    weight x = erasedWeight c x+(x c).val :=
  (Finset.sum_erase_add _ _ (Finset.mem_univ c)).symm

private theorem erasedWeight_congr {n : ℕ} (c : Fin n) {x y : Bits n}
    (h : ∀ i, i ≠ c → x i = y i) : erasedWeight c x = erasedWeight c y := by
  unfold erasedWeight
  exact Finset.sum_congr rfl fun i hi => congrArg Fin.val (h i (Finset.ne_of_mem_erase hi))

private def parityExtend {n : ℕ} (e : Bit) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (f : FreeWires b c → Bit) : Bits n :=
  let x := mergeExtend a b c hab hac f
  Function.update x c ⟨(e.val+erasedWeight c x)%2,Nat.mod_lt _ (by decide)⟩

private theorem parityExtend_parity {n : ℕ} (e : Bit) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (f : FreeWires b c → Bit) :
    weight (parityExtend e a b c hab hac f)%2 = e.val := by
  let x := mergeExtend a b c hab hac f
  let y := parityExtend e a b c hab hac f
  have h : erasedWeight c y = erasedWeight c x :=
    erasedWeight_congr c (fun i hi => Function.update_of_ne hi _ _)
  have hc : (y c).val = (e.val+erasedWeight c x)%2 := by
    simp only [y,parityExtend,Function.update_self,x]
  have he := e.isLt
  change weight y % 2 = e.val
  rw [weight_eq_erasedWeight c,h,hc]
  omega

private theorem parityExtend_equal {n : ℕ} (e : Bit) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : FreeWires b c → Bit) :
    parityExtend e a b c hab hac f a = parityExtend e a b c hab hac f b := by
  simp only [parityExtend,Function.update_of_ne hac,Function.update_of_ne hbc,mergeExtend,
    dite_eq_right hac,dite_eq_right hab,dite_eq_right hbc,dite_true]

/-- Fix the swapped pair by reading its common value only at `a`, and
solve the requested parity by writing the unused wire `c`. -/
private def fixedParityEquiv {n : ℕ} (e : Bit) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    {x : parityLabels n e // x.val a = x.val b} ≃ (FreeWires b c → Bit) where
  toFun x := fun i => x.val.val i.val
  invFun f := ⟨⟨parityExtend e a b c hab hac f,parityExtend_parity e a b c hab hac f⟩,
    parityExtend_equal e a b c hab hac hbc f⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    let f : FreeWires b c → Bit := fun i => x.val.val i.val
    let base := mergeExtend a b c hab hac f
    have hs (i : Fin n) (hi : i ≠ c) : base i = x.val.val i := by
      by_cases hb : i = b
      · subst i
        simpa only [base,mergeExtend,dite_eq_right hbc,dite_true,f] using x.property
      · simp only [base,mergeExtend,dite_eq_right hi,dite_eq_right hb,f]
    have hw : weight x.val.val = erasedWeight c base + (x.val.val c).val := by
      rw [weight_eq_erasedWeight c,erasedWeight_congr c hs]
    have hx := x.val.property
    change weight x.val.val % 2 = e.val at hx
    rw [hw] at hx
    change parityExtend e a b c hab hac f = x.val.val
    funext i
    by_cases hi : i = c
    · subst i
      apply Fin.ext
      simp only [parityExtend,Function.update_self]
      change (e.val+erasedWeight c base)%2 = (x.val.val c).val
      have he := e.isLt
      have hc := (x.val.val c).isLt
      omega
    · rw [parityExtend,Function.update_of_ne hi]
      exact hs i hi
  right_inv f := by
    funext i
    simp only [parityExtend,Function.update_of_ne i.property.2,mergeExtend,
      dite_eq_right i.property.2,dite_eq_right i.property.1]

/-- The actual complex trace of a distinct-wire physical transposition
on either tensor-Z sector. The untouched wire is the only size premise. -/
theorem trace_transposition_parity {n : ℕ} (e : Bit) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Matrix.trace (tensorZParityRestriction e (physicalPermutation (Equiv.swap a b))) =
      (2:ℂ)^(n-2) := by
  classical
  have hbit : Fintype.card Bit = 2 := Fintype.card_fin _
  have hcount : Fintype.card {x : parityLabels n e // x.val a = x.val b} = 2^(n-2) := by
    rw [Fintype.card_congr (fixedParityEquiv e a b c hab hac hbc),
      Fintype.card_fun,hbit,card_freeWires b c hbc.symm]
  have hdiag (x : parityLabels n e) :
      physicalPermutation (Equiv.swap a b) x.val x.val =
        (if x.val a = x.val b then (1:ℂ) else 0) := by
    have hfixed : x.val = wireAction (Equiv.swap a b) x.val ↔ x.val a = x.val b :=
      eq_comm.trans (wireAction_swap_fixed_iff a b x.val)
    simp only [physicalPermutation,permutationMatrix,hfixed]
  simp only [tensorZParityRestriction,Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,hdiag]
  rw [Finset.sum_boole,← Fintype.card_subtype,hcount]
  norm_cast

theorem norm_trace_transposition_parity_sq {n : ℕ} (e : Bit) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ‖Matrix.trace (tensorZParityRestriction e (physicalPermutation (Equiv.swap a b)))‖^2 =
      (2:ℝ)^(2*(n-2)) := by
  rw [trace_transposition_parity e a b c hab hac hbc,norm_pow,
    show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,← pow_mul,Nat.mul_comm (n-2) 2]

end
end AdditiveDichotomyRebuild.NativeParityTranspositionTrace
