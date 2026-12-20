import AdditiveDichotomyRebuild.HomogeneousPowerActivationQubits

/-! Actual ordered placements of the homogeneous controls in pair removal. -/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics OneSitePauliAlgebra TensorMonomialReflection TensorFrameReflection
open scoped BigOperators Matrix Kronecker
noncomputable section

/-- false selects j,u,R; true selects j,v,R, in that order. -/
def removalControlPlacement (a r : ℕ) (second : Bool) :
    Placement (2 + r) (3 + (a + r)) where
  toFun i := ⟨if i.val = 0 then 0 else if i.val = 1 then
    (if second then 2 else 1) else 3 + a + (i.val - 2), by
      have hi := i.isLt
      split_ifs <;> omega⟩
  inj' i j h := by
    apply Fin.ext
    have h := congrArg Fin.val h
    dsimp at h
    split_ifs at h <;> omega

theorem removalControl_range (a r : ℕ) (second : Bool) (w : Fin (3 + (a + r))) :
    w ∈ Set.range (removalControlPlacement a r second) ↔
      w.val = 0 ∨ w.val = (if second then 2 else 1) ∨ 3 + a ≤ w.val := by
  constructor
  · rintro ⟨i, rfl⟩
    change (if i.val = 0 then 0 else if i.val = 1 then
      (if second then 2 else 1) else 3 + a + (i.val - 2)) = 0 ∨
      (if i.val = 0 then 0 else if i.val = 1 then
      (if second then 2 else 1) else 3 + a + (i.val - 2)) = (if second then 2 else 1) ∨
      3+a ≤ (if i.val = 0 then 0 else if i.val = 1 then
      (if second then 2 else 1) else 3 + a + (i.val - 2))
    split_ifs <;> omega
  · intro h
    rcases h with h | h | h
    · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [removalControlPlacement, h])⟩
    · exact ⟨⟨1, by omega⟩, Fin.ext (by simp [removalControlPlacement, h])⟩
    · refine ⟨⟨w.val - (3 + a) + 2, by have := w.isLt; omega⟩, ?_⟩
      apply Fin.ext
      change (if w.val - (3+a) + 2 = 0 then 0 else
        if w.val - (3+a) + 2 = 1 then (if second then 2 else 1)
        else 3+a+((w.val-(3+a)+2)-2)) = w.val
      have hs : 3+a+(w.val-(3+a)) = w.val := Nat.add_sub_of_le h
      simp only [show w.val-(3+a)+2 ≠ 0 by omega, ite_false,
        show w.val-(3+a)+2 ≠ 1 by omega, Nat.add_sub_cancel_right]
      exact hs

theorem removalControl_agreeOff (a r : ℕ) (second : Bool)
    (y x : Bits (3 + (a + r))) :
    AgreeOff (removalControlPlacement a r second) y x ↔
      y ⟨if second then 1 else 2, by split_ifs <;> omega⟩ =
        x ⟨if second then 1 else 2, by split_ifs <;> omega⟩ ∧
      (fun i : Fin a => y ⟨3 + i.val, by have := i.isLt; omega⟩) =
        (fun i : Fin a => x ⟨3 + i.val, by have := i.isLt; omega⟩) := by
  constructor
  · intro h
    constructor
    · apply h
      rw [removalControl_range]
      cases second <;> simp <;> omega
    · funext i
      apply h
      rw [removalControl_range]
      have := i.isLt
      cases second <;> simp <;> omega
  · rintro ⟨hhead, htail⟩ w hw
    rw [removalControl_range] at hw
    have hwlt := w.isLt
    have hh : w.val = (if second then 1 else 2) ∨ 3 ≤ w.val ∧ w.val < 3 + a := by
      have h0 : w.val ≠ 0 := fun he => hw (Or.inl he)
      have h1 : w.val ≠ (if second then 2 else 1) := fun he => hw (Or.inr (Or.inl he))
      have ht : w.val < 3+a := Nat.lt_of_not_ge (fun he => hw (Or.inr (Or.inr he)))
      cases second <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;> omega
    rcases hh with hh | ⟨hlo, hhi⟩
    · have he : w = ⟨if second then 1 else 2, by split_ifs <;> omega⟩ := Fin.ext hh
      simpa only [he] using hhead
    · have ht := congrFun htail ⟨w.val - 3, by omega⟩
      have he : (⟨3 + (w.val - 3), by omega⟩ : Fin (3 + (a + r))) = w := by
        apply Fin.ext
        change 3+(w.val-3)=w.val
        omega
      change y (⟨3 + (w.val - 3), by omega⟩ : Fin (3 + (a + r))) =
        x (⟨3 + (w.val - 3), by omega⟩ : Fin (3 + (a + r))) at ht
      simpa only [he] using ht

theorem removalControl_xPower (a r : ℕ) (second : Bool)
    (y x : Bits (3 + (a + r))) :
    xPower (2 + r) (restrict (removalControlPlacement a r second) y)
      (restrict (removalControlPlacement a r second) x) =
      pauliX (y 0) (x 0) *
      pauliX (y ⟨if second then 2 else 1, by split_ifs <;> omega⟩)
        (x ⟨if second then 2 else 1, by split_ifs <;> omega⟩) *
      xPower r (fun i => y ⟨3 + a + i.val, by have := i.isLt; omega⟩)
        (fun i => x ⟨3 + a + i.val, by have := i.isLt; omega⟩) := by
  unfold xPower PauliSamplingCoordinates.tensor
  rw [Fin.prod_univ_add]
  rw [Fin.prod_univ_two]
  simp [restrict, removalControlPlacement, Fin.castLE, Fin.castAdd, Fin.natAdd,
    show ∀ i : Fin r, 2 + i.val ≠ 1 by intro i; omega]

theorem removalFirst_matrix_place (a r : ℕ) :
    reindex (pairRemovalCoordinates a r) (pairRemovalCoordinates a r)
      (removePairFirst (α := Bits a) (xPower r)) =
      place (removalControlPlacement a r false) (xPower (2 + r)) := by
  ext y x
  by_cases h : AgreeOff (removalControlPlacement a r false) y x
  · have hh := (removalControl_agreeOff a r false y x).mp h
    simp only [Bool.false_eq_true, ite_false] at hh
    simp [place, h, removalControl_xPower, reindex, removePairFirst,
      pairRemovalCoordinates, bitsBlockEquiv, splitBits, headThreeEquiv,
      leftIndex, rightIndex, hh.1, hh.2, Nat.add_assoc]
  · have hh := (removalControl_agreeOff a r false y x).not.mp h
    simp only [Bool.false_eq_true, ite_false] at hh
    rcases not_and_or.mp hh with hh | hh
    · simp [place, h, reindex, removePairFirst, pairRemovalCoordinates,
        bitsBlockEquiv, splitBits, headThreeEquiv, 
        Matrix.one_apply, leftIndex, rightIndex, hh]
    · simp [place, h, reindex, removePairFirst, pairRemovalCoordinates,
        bitsBlockEquiv, splitBits, headThreeEquiv, 
        Matrix.one_apply, leftIndex, rightIndex, hh]

theorem removalSecond_matrix_place (a r : ℕ) :
    reindex (pairRemovalCoordinates a r) (pairRemovalCoordinates a r)
      (removePairSecond (α := Bits a) (xPower r)) =
      place (removalControlPlacement a r true) (xPower (2 + r)) := by
  ext y x
  by_cases h : AgreeOff (removalControlPlacement a r true) y x
  · have hh := (removalControl_agreeOff a r true y x).mp h
    simp only [ite_true] at hh
    simp [place, h, removalControl_xPower, reindex, removePairSecond,
      pairRemovalCoordinates, bitsBlockEquiv, splitBits, headThreeEquiv,
      leftIndex, rightIndex, hh.1, hh.2, Nat.add_assoc]
  · have hh := (removalControl_agreeOff a r true y x).not.mp h
    simp only [ite_true] at hh
    rcases not_and_or.mp hh with hh | hh
    · simp [place, h, reindex, removePairSecond, pairRemovalCoordinates,
        bitsBlockEquiv, splitBits, headThreeEquiv, 
        Matrix.one_apply, leftIndex, rightIndex, hh]
    · simp [place, h, reindex, removePairSecond, pairRemovalCoordinates,
        bitsBlockEquiv, splitBits, headThreeEquiv, 
        Matrix.one_apply, leftIndex, rightIndex, hh]


theorem first_are_placements (a m : ℕ) (hm : 2 ≤ m) :
    ∃ p : Placement m (3 + (a + (m-2))),
      qubitRemovalFirst a m = place p (xPower m) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold qubitRemovalFirst
  generalize hq : 2+r-2 = q
  have hqr : q=r := by omega
  clear hq
  subst q
  exact ⟨removalControlPlacement a r false, removalFirst_matrix_place a r⟩

theorem second_are_placements (a m : ℕ) (hm : 2 ≤ m) :
    ∃ p : Placement m (3 + (a + (m-2))),
      qubitRemovalSecond a m = place p (xPower m) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold qubitRemovalSecond
  generalize hq : 2+r-2 = q
  have hqr : q=r := by omega
  clear hq
  subst q
  exact ⟨removalControlPlacement a r true, removalSecond_matrix_place a r⟩


/-- The source occupies j,u,v,A, with the fresh R wires untouched. -/
def removalSourcePlacement (a r : ℕ) :
    Placement (1 + (a + 2)) (3 + (a + r)) where
  toFun i := ⟨i.val, by have := i.isLt; omega⟩
  inj' i j h := by
    apply Fin.ext
    exact congrArg (fun k : Fin (3+(a+r)) => k.val) h

@[simp] theorem removalSourcePlacement_apply (a r : ℕ) (i : Fin (1+(a+2))) :
    removalSourcePlacement a r i = ⟨i.val, by have := i.isLt; omega⟩ := rfl

theorem removalSource_range (a r : ℕ) (w : Fin (3+(a+r))) :
    w ∈ Set.range (removalSourcePlacement a r) ↔ w.val < 3+a := by
  constructor
  · rintro ⟨i, rfl⟩
    change i.val < 3+a
    have := i.isLt
    omega
  · intro h
    exact ⟨⟨w.val, by omega⟩, rfl⟩

theorem removalSource_agreeOff (a r : ℕ) (y x : Bits (3+(a+r))) :
    AgreeOff (removalSourcePlacement a r) y x ↔
      (fun i : Fin r => y ⟨3+a+i.val, by have := i.isLt; omega⟩) =
        (fun i : Fin r => x ⟨3+a+i.val, by have := i.isLt; omega⟩) := by
  constructor
  · intro h
    funext i
    apply h
    rw [removalSource_range]
    have := i.isLt
    simp
  · intro h w hw
    rw [removalSource_range] at hw
    have hwlo : 3+a ≤ w.val := Nat.le_of_not_gt hw
    have ht := congrFun h ⟨w.val-(3+a), by have := w.isLt; omega⟩
    have he : (⟨3+a+(w.val-(3+a)), by omega⟩ : Fin (3+(a+r))) = w := by
      apply Fin.ext
      change 3+a+(w.val-(3+a))=w.val
      omega
    change y (⟨3+a+(w.val-(3+a)), by omega⟩ : Fin (3+(a+r))) =
      x (⟨3+a+(w.val-(3+a)), by omega⟩ : Fin (3+(a+r))) at ht
    simpa only [he] using ht

theorem removalSource_axisPower (a r : ℕ) (V : GateSemantics.UnaryMatrix)
    (y x : Bits (3+(a+r))) :
    axisPower (a+2) V (restrict (removalSourcePlacement a r) y)
      (restrict (removalSourcePlacement a r) x) =
      ((V (y 0) (x 0) * pauliX (y ⟨1, by omega⟩) (x ⟨1, by omega⟩)) *
        pauliX (y ⟨2, by omega⟩) (x ⟨2, by omega⟩)) *
      xPower a (fun i => y ⟨3+i.val, by have := i.isLt; omega⟩)
        (fun i => x ⟨3+i.val, by have := i.isLt; omega⟩) := by
  simp [axisPower, axisPowerCoordinates, reindex, bitsBlockEquiv, splitBits,
    headOneEquiv, xPower, PauliSamplingCoordinates.tensor,
    Fin.prod_univ_succ, restrict, leftIndex, rightIndex,
    Fin.succ, mul_assoc, Nat.add_assoc, Nat.add_left_comm]
  left; left; left
  apply Finset.prod_congr rfl
  intro i hi
  have hi : (⟨i.val+3, by have := i.isLt; omega⟩ : Fin (3+(a+r))) =
      ⟨3+i.val, by have := i.isLt; omega⟩ := by
    apply Fin.ext
    change i.val+3=3+i.val
    omega
  simp only [hi]

theorem removalSource_matrix_place (a r : ℕ) (V : GateSemantics.UnaryMatrix) :
    reindex (pairRemovalCoordinates a r) (pairRemovalCoordinates a r)
      (removePairSource (β := Bits r) V (xPower a)) =
      place (removalSourcePlacement a r) (axisPower (a+2) V) := by
  ext y x
  by_cases h : AgreeOff (removalSourcePlacement a r) y x
  · have hh := (removalSource_agreeOff a r y x).mp h
    have hy : (fun i : Fin r => y ⟨3+(a+i.val), by have := i.isLt; omega⟩) =
        (fun i : Fin r => y ⟨3+a+i.val, by have := i.isLt; omega⟩) := by
      funext i
      congr 1
      apply Fin.ext
      change 3+(a+i.val)=3+a+i.val
      omega
    have hx : (fun i : Fin r => x ⟨3+(a+i.val), by have := i.isLt; omega⟩) =
        (fun i : Fin r => x ⟨3+a+i.val, by have := i.isLt; omega⟩) := by
      funext i
      congr 1
      apply Fin.ext
      change 3+(a+i.val)=3+a+i.val
      omega
    simp [place, h, removalSource_axisPower, reindex, removePairSource,
      pairRemovalCoordinates, bitsBlockEquiv, splitBits, headThreeEquiv,
      Matrix.one_apply, leftIndex, rightIndex,
      hy, hx, Nat.add_assoc]
    intro hn
    exact (hn hh).elim
  · have hh := (removalSource_agreeOff a r y x).not.mp h
    have hy : (fun i : Fin r => y ⟨3+(a+i.val), by have := i.isLt; omega⟩) =
        (fun i : Fin r => y ⟨3+a+i.val, by have := i.isLt; omega⟩) := by
      funext i
      congr 1
      apply Fin.ext
      change 3+(a+i.val)=3+a+i.val
      omega
    have hx : (fun i : Fin r => x ⟨3+(a+i.val), by have := i.isLt; omega⟩) =
        (fun i : Fin r => x ⟨3+a+i.val, by have := i.isLt; omega⟩) := by
      funext i
      congr 1
      apply Fin.ext
      change 3+(a+i.val)=3+a+i.val
      omega
    simp [place, h, reindex, removePairSource, pairRemovalCoordinates,
      bitsBlockEquiv, splitBits, headThreeEquiv, 
      leftIndex, rightIndex, hh, hy, hx, Nat.add_assoc]

theorem source_are_placement (a m : ℕ) (V : GateSemantics.UnaryMatrix) :
    ∃ p : Placement (1+(a+2)) (3+(a+(m-2))),
      qubitRemovalSource a m V = place p (axisPower (a+2) V) :=
  ⟨removalSourcePlacement a (m-2), removalSource_matrix_place a (m-2) V⟩

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
