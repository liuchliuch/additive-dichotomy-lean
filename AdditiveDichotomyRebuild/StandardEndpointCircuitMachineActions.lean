import AdditiveDichotomyRebuild.StandardEndpointCircuitMachineSource
import AdditiveDichotomyRebuild.MonomialCircuitEstimator

/-! Exact reversible actions of the positive X, Toffoli and CNOT
words used by the endpoint comparator. -/
namespace AdditiveDichotomyRebuild.StandardEndpointCircuitMachine
open GateSemantics StandardQuantumGateLibrary StandardQuantumToffoli
open NativeFreshAncillaComposition (evaluate_transportCircuit)
open MonomialCircuitEstimator (placedPerm eq_placedPerm_iff)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def flipPerm {N : ℕ} (i : Fin N) : Equiv.Perm (Bits N) where
  toFun := flipWire i
  invFun := flipWire i
  left_inv := flipWire_flipWire i
  right_inv := flipWire_flipWire i

@[simp] theorem flipPerm_apply {N : ℕ} (i : Fin N) (x : Bits N) :
    flipPerm i x = flipWire i x := rfl

theorem flipWire_at {N : ℕ} (i : Fin N) (x : Bits N) :
    flipWire i x i = flipBit (x i) := by simp [flipWire]

theorem flipWire_off {N : ℕ} (x : Bits N) {i j : Fin N} (h : j ≠ i) :
    flipWire i x j = x j := by simp [flipWire,h]

theorem placed_basisMap {k N : ℕ} (p : Placement k N) (e : Equiv.Perm (Bits k)) :
    place p (basisMap e (fun _ => 1)) = basisMap (placedPerm p e) (fun _ => 1) := by
  ext y x
  by_cases hoff : AgreeOff p y x
  · by_cases hloc : restrict p y = e (restrict p x)
    · have he := (eq_placedPerm_iff p e y x).mpr ⟨hoff,hloc⟩
      simp only [place,basisMap,ite_eq_left hoff,ite_eq_left hloc,ite_eq_left he]
    · have he : y ≠ placedPerm p e x := fun h => hloc ((eq_placedPerm_iff p e y x).mp h).2
      simp only [place,basisMap,ite_eq_left hoff,ite_eq_right hloc,ite_eq_right he]
  · have he : y ≠ placedPerm p e x := fun h => hoff ((eq_placedPerm_iff p e y x).mp h).1
    simp only [place,basisMap,ite_eq_right hoff,ite_eq_right he]

theorem evaluate_placedX {N : ℕ} (i : Fin N) :
    evaluate (placedX i) = basisMap (flipPerm i) (fun _ => 1) := by
  rw [placedX,evaluate_transportCircuit,evaluate_xWord]
  change place (wirePlacement i) (basisMap (flipPerm 0) (fun _ => 1)) = _
  rw [placed_basisMap]
  have hperm : placedPerm (wirePlacement i) (flipPerm 0) = flipPerm i := by
    apply Equiv.ext
    intro x
    apply ((eq_placedPerm_iff (wirePlacement i) (flipPerm 0) (flipPerm i x) x).2 ⟨?_,?_⟩).symm
    · intro j hj
      exact flipWire_off x (fun h => hj ⟨0,h.symm⟩)
    · funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp only [restrict,wirePlacement_apply,flipPerm_apply,flipWire_at]
  rw [hperm]

private theorem toffoliAction_involutive : Function.Involutive toffoliAction := by
  intro x
  unfold toffoliAction
  by_cases h : x 0 = 1 ∧ x 1 = 1
  · simp only [ite_eq_left h]
    rw [flipWire_off x (by decide : (0 : Fin 3) ≠ 2),
      flipWire_off x (by decide : (1 : Fin 3) ≠ 2),ite_eq_left h,flipWire_flipWire]
  · simp only [ite_eq_right h]

def toffoliPerm : Equiv.Perm (Bits 3) where
  toFun := toffoliAction
  invFun := toffoliAction
  left_inv := toffoliAction_involutive
  right_inv := toffoliAction_involutive

@[simp] theorem toffoliPerm_apply (x : Bits 3) : toffoliPerm x = toffoliAction x := rfl

def prefixPerm (n : ℕ) (i : Fin n) : Equiv.Perm (Bits (width n)) :=
  placedPerm (prefixPlacement n i) toffoliPerm

theorem evaluate_prefixTerm (n : ℕ) (i : Fin n) :
    evaluate (prefixTerm n i) = basisMap (prefixPerm n i) (fun _ => 1) := by
  rw [prefixTerm,evaluate_transportCircuit,evaluate_toffoliWord]
  exact placed_basisMap _ toffoliPerm

theorem prefixPerm_action (n : ℕ) (i : Fin n) (x : Bits (width n)) :
    prefixPerm n i x =
      if x (prefixWire n i.castSucc) = 1 ∧ x (dataWire n i) = 1 then
        flipWire (prefixWire n i.succ) x else x := by
  let p := prefixPlacement n i
  let y := if x (prefixWire n i.castSucc) = 1 ∧ x (dataWire n i) = 1 then
    flipWire (prefixWire n i.succ) x else x
  change placedPerm p toffoliPerm x = y
  symm
  apply (eq_placedPerm_iff p toffoliPerm y x).2
  constructor
  · intro j hj
    have ht : j ≠ prefixWire n i.succ := fun h => hj ⟨2, by simpa [p] using h.symm⟩
    dsimp only [y]
    split_ifs
    · exact flipWire_off x ht
    · rfl
  · have hrestrict : restrict p (flipWire (prefixWire n i.succ) x) =
        flipWire 2 (restrict p x) := by
      funext j
      by_cases hj : j = 2
      · subst j
        simp only [restrict,flipWire_at,p,prefixPlacement_two]
      · have hne : p j ≠ prefixWire n i.succ := fun h => hj (p.injective (by simpa [p] using h))
        change flipWire (prefixWire n i.succ) x (p j) = _
        rw [flipWire_off _ hne,flipWire_off _ hj]
        rfl
    dsimp only [y]
    have hp0 : restrict p x 0 = x (prefixWire n i.castSucc) := rfl
    have hp1 : restrict p x 1 = x (dataWire n i) := rfl
    simp only [toffoliPerm_apply,toffoliAction,hp0,hp1]
    split_ifs
    · exact hrestrict
    · rfl

def flagPerm (n : ℕ) : Equiv.Perm (Bits (width n)) :=
  placedPerm (pairPlacement (prefixWire n (Fin.last n)) (flagWire n) (prefix_ne_flag _ _))
    (cnotPerm 0 1 (by decide))

theorem evaluate_flagWord (n : ℕ) :
    evaluate (flagWord n) = basisMap (flagPerm n) (fun _ => 1) := by
  rw [flagWord,evaluate_transportCircuit,localCnot,evaluate_singleton,cnotApplication_matrix]
  exact placed_basisMap _ _

theorem flagPerm_flag (n : ℕ) (x : Bits (width n)) :
    flagPerm n x (flagWire n) = xorBit (x (prefixWire n (Fin.last n))) (x (flagWire n)) := by
  let p := pairPlacement (prefixWire n (Fin.last n)) (flagWire n) (prefix_ne_flag _ _)
  have h := congrFun (restrict_fillPlacement p x (cnotPerm 0 1 (by decide) (restrict p x))) 1
  change flagPerm n x (p 1) = cnotAction 0 1 (restrict p x) 1 at h
  rw [cnotAction_target] at h
  exact h

theorem basisMap_compose {α : Type} [Fintype α] [DecidableEq α] (e f : Equiv.Perm α) :
    basisMap f (fun _ => 1) * basisMap e (fun _ => 1) =
      basisMap (e.trans f) (fun _ => 1) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (e x)]
  · simp [basisMap]
  · intro z _ hz
    simp [basisMap,hz]
  · simp

def wordPerm {α : Type*} {β : Type*} (e : α → Equiv.Perm β) :
    List α → Equiv.Perm β
  | [] => Equiv.refl β
  | a::as => (e a).trans (wordPerm e as)

theorem wordPerm_apply {α β : Type*} (e : α → Equiv.Perm β) (l : List α) (x : β) :
    wordPerm e l x = l.foldl (fun y a => e a y) x := by
  induction l generalizing x with
  | nil => rfl
  | cons a as ih => exact ih (e a x)

theorem evaluate_flatMap_perm {α : Type*} {N : ℕ}
    (c : α → Circuit standardLibrary N) (e : α → Equiv.Perm (Bits N))
    (he : ∀ a, evaluate (c a) = basisMap (e a) (fun _ => 1)) (l : List α) :
    evaluate (l.flatMap c) = basisMap (wordPerm e l) (fun _ => 1) := by
  induction l with
  | nil => ext y x; simp [basisMap,wordPerm,Matrix.one_apply]
  | cons a as ih =>
    rw [List.flatMap_cons,evaluate_append,he,ih,basisMap_compose]
    rfl

def maskTermPerm {n : ℕ} (selected : Fin n → Bool) (i : Fin n) : Equiv.Perm (Bits (width n)) :=
  if selected i then flipPerm (dataWire n i) else Equiv.refl _

def maskPerm {n : ℕ} (selected : Fin n → Bool) : Equiv.Perm (Bits (width n)) :=
  wordPerm (maskTermPerm selected) (List.finRange n)

theorem evaluate_maskWord {n : ℕ} (selected : Fin n → Bool) :
    evaluate (maskWord selected) = basisMap (maskPerm selected) (fun _ => 1) := by
  apply evaluate_flatMap_perm
  intro i
  cases h : selected i
  · ext y x; simp [maskTermPerm,h,basisMap,Matrix.one_apply]
  · simp [maskTermPerm,h,evaluate_placedX]

theorem evaluate_prefixWord (n : ℕ) :
    evaluate (prefixWord n) =
      basisMap (wordPerm (prefixPerm n) (List.finRange n)) (fun _ => 1) :=
  evaluate_flatMap_perm _ _ (evaluate_prefixTerm n) _

def comparePerm {n : ℕ} (y : Bits n) : Equiv.Perm (Bits (width n)) :=
  (((maskPerm (fun i => decide (y i = 0))).trans (flipPerm (prefixWire n 0))).trans
    (wordPerm (prefixPerm n) (List.finRange n))).trans (flagPerm n)

theorem evaluate_compareWord {n : ℕ} (y : Bits n) :
    evaluate (compareWord y) = basisMap (comparePerm y) (fun _ => 1) := by
  rw [compareWord,evaluate_append,evaluate_append,evaluate_append,
    evaluate_maskWord,markerWord,evaluate_placedX,evaluate_prefixWord,evaluate_flagWord]
  simp only [basisMap_compose,comparePerm]

end
end AdditiveDichotomyRebuild.StandardEndpointCircuitMachine
