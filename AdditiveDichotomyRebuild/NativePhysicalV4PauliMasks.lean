import AdditiveDichotomyRebuild.NativePhysicalV4PairIntrinsic

/-! Binary masks of the original physical Pauli labels. On the joint
sector, regular labels are exactly the zero-sum masks. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics PauliSamplingCoordinates Matrix
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev PauliMask := ZMod 2 × ZMod 2

def pauliMaskByte : Fin 4 ≃ PauliMask where
  toFun t := (xMask t,zMask t)
  invFun v := if v.1 = 0 then (if v.2 = 0 then 0 else 3) else (if v.2 = 0 then 1 else 2)
  left_inv t := by fin_cases t <;> decide
  right_inv v := by
    obtain ⟨x,y⟩ := v
    have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> decide

@[simp] theorem pauliMaskByte_zero : pauliMaskByte 0 = 0 := rfl

theorem pauliMaskByte_factorProduct (p q : Fin 4) :
    pauliMaskByte (factorProduct p q) = pauliMaskByte p + pauliMaskByte q := by
  fin_cases p <;> fin_cases q <;> decide

def labelMask {n : ℕ} (p : Label n) : Fin n → PauliMask := fun t => pauliMaskByte (p t)

def labelOfMask {n : ℕ} (p : Fin n → PauliMask) : Label n := fun t => pauliMaskByte.symm (p t)

@[simp] theorem labelMask_labelOfMask {n : ℕ} (p : Fin n → PauliMask) : labelMask (labelOfMask p) = p := by
  funext t
  exact pauliMaskByte.apply_symm_apply _

@[simp] theorem labelOfMask_labelMask {n : ℕ} (p : Label n) : labelOfMask (labelMask p) = p := by
  funext t
  exact pauliMaskByte.symm_apply_apply _

theorem labelMask_injective {n : ℕ} : Function.Injective (labelMask (n := n)) :=
  Function.LeftInverse.injective labelOfMask_labelMask

theorem labelMask_labelProduct {n : ℕ} (p q : Label n) :
    labelMask (labelProduct p q) = labelMask p + labelMask q :=
  funext fun t => pauliMaskByte_factorProduct (p t) (q t)

theorem labelOfMask_add {n : ℕ} (x y : Fin n → PauliMask) :
    labelOfMask (x+y) = labelProduct (labelOfMask x) (labelOfMask y) := by
  apply labelMask_injective
  simp [labelMask_labelProduct]

private def binaryMaskSign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

private theorem binaryMaskSign_add (x y : ZMod 2) : binaryMaskSign (x+y) = binaryMaskSign x * binaryMaskSign y := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h0 : binaryMaskSign 0 = 1 := rfl
  have h1 : binaryMaskSign 1 = -1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
    simp only [zero_add,add_zero,h11,h0,h1,one_mul,mul_one,neg_mul_neg]

private theorem binaryMaskSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ t ∈ s, binaryMaskSign (f t)) = binaryMaskSign (∑ t ∈ s, f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [binaryMaskSign]
  | insert t s ht ih => rw [Finset.prod_insert ht,Finset.sum_insert ht,binaryMaskSign_add,ih]

private theorem binaryMaskSign_eq_one (x : ZMod 2) : binaryMaskSign x = 1 ↔ x = 0 := by
  by_cases h : x = 0 <;> norm_num [binaryMaskSign,h]

private theorem factorConjugationSign_globalX (t : Fin 4) :
    factorConjugationSign 1 t = binaryMaskSign (pauliMaskByte t).2 := by
  fin_cases t <;> norm_num [factorConjugationSign,binaryMaskSign,pauliMaskByte,zMask]

private theorem factorConjugationSign_globalZ (t : Fin 4) :
    factorConjugationSign 3 t = binaryMaskSign (pauliMaskByte t).1 := by
  fin_cases t <;> norm_num [factorConjugationSign,binaryMaskSign,pauliMaskByte,xMask]

private theorem scalar_eq_one_of_smul_pauli_eq {n : ℕ} (p : Label n) {c : ℂ}
    (h : c • pauli p = pauli p) : c = 1 := by
  have hs := congrArg (fun T : QubitMatrix n => T * pauli p) h
  rw [smul_mul_assoc,pauli_square] at hs
  let x : Bits n := fun _ => 0
  simpa using congrFun (congrFun hs x) x

private theorem commute_globalPauli_iff_phase {n : ℕ} (p : Label n) (a : Fin 4) :
    Commute (pauli p) (globalPauli n a) ↔ (∏ t : Fin n, factorConjugationSign a (p t)) = 1 := by
  constructor
  · intro hc
    apply scalar_eq_one_of_smul_pauli_eq p
    rw [← globalPauli_conjugate_label,← hc.eq,Matrix.mul_assoc,globalPauli_square,mul_one]
  · intro hs
    have h := globalPauli_conjugate_label a p
    rw [hs,one_smul] at h
    have he := congrArg (fun T : QubitMatrix n => T * globalPauli n a) h
    change pauli p * globalPauli n a = globalPauli n a * pauli p
    rw [Matrix.mul_assoc (globalPauli n a * pauli p),globalPauli_square,mul_one] at he
    exact he.symm

/-- Commutation with both physical global Paulis is exactly the two
zero-sum parity equations on their literal X/Z masks. -/
theorem commutesWithGlobals_iff_mask_sum_zero {n : ℕ} (p : Label n) :
    CommutesWithGlobals (pauli p) ↔ (∑ t : Fin n, labelMask p t) = 0 := by
  unfold CommutesWithGlobals
  rw [commute_globalPauli_iff_phase,commute_globalPauli_iff_phase]
  simp only [factorConjugationSign_globalX,factorConjugationSign_globalZ,binaryMaskSign_sum,
    binaryMaskSign_eq_one]
  have h₁ : (∑ t : Fin n, labelMask p t).1 = ∑ t : Fin n, (pauliMaskByte (p t)).1 :=
    map_sum (AddMonoidHom.fst (ZMod 2) (ZMod 2)) (labelMask p) Finset.univ
  have h₂ : (∑ t : Fin n, labelMask p t).2 = ∑ t : Fin n, (pauliMaskByte (p t)).2 :=
    map_sum (AddMonoidHom.snd (ZMod 2) (ZMod 2)) (labelMask p) Finset.univ
  rw [Prod.ext_iff,h₁,h₂]
  exact and_comm

theorem pauliMask_add_self (c : PauliMask) : c+c = 0 := by
  have h : ∀ z : ZMod 2, z+z=0 := by decide
  exact Prod.ext (h c.1) (h c.2)

def anchoredPairMask {n : ℕ} (r j : Fin n) (x : PauliMask) : Fin n → PauliMask :=
  labelMask (pairLabel (pauliMaskByte.symm x) r j)

theorem anchoredPairMask_apply {n : ℕ} (r j : Fin n) (x : PauliMask) (t : Fin n) :
    anchoredPairMask r j x t = if t = r ∨ t = j then x else 0 := by
  by_cases ht : t = r ∨ t = j <;> simp [anchoredPairMask,labelMask,pairLabel,ht]

theorem anchoredPairMask_sum_zero {n : ℕ} {r j : Fin n} (hrj : r ≠ j) (x : PauliMask) :
    (∑ t : Fin n, anchoredPairMask r j x t) = 0 := by
  have h := (commutesWithGlobals_iff_mask_sum_zero (pairLabel (pauliMaskByte.symm x) r j)).mp
    (pairLabel_commutesWithGlobals hrj (pauliMaskByte.symm x))
  exact h

/-- Every zero-sum physical mask is a sum of same-axis pair masks
against one fixed anchor wire. -/
theorem mask_eq_sum_anchoredPairs {n : ℕ} (r : Fin n) (v : Fin n → PauliMask)
    (hzero : (∑ t : Fin n, v t) = 0) :
    (∑ j ∈ (Finset.univ : Finset (Fin n)).erase r, anchoredPairMask r j (v j)) = v := by
  funext t
  simp only [Finset.sum_apply,anchoredPairMask_apply]
  by_cases ht : t = r
  · subst t
    simp only [true_or,ite_true]
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) v (Finset.mem_univ r)
    rw [hzero] at h
    exact add_right_cancel (h.trans (pauliMask_add_self (v r)).symm)
  · have hm : t ∈ (Finset.univ : Finset (Fin n)).erase r := by simp [ht]
    simp [ht,hm]

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
