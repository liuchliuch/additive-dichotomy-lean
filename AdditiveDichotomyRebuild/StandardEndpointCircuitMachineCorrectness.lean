import AdditiveDichotomyRebuild.StandardEndpointCircuitMachineActions
import Mathlib.Data.List.TakeDrop

/-! The actual comparator is a permutation on the full register. The
Born sum over its accepting outcomes therefore extracts just one
complete source endpoint, even while the scratch bits stay computed. -/
namespace AdditiveDichotomyRebuild.StandardEndpointCircuitMachine
open GateSemantics ComputationalBitModel MainDichotomySpecification
open StandardQuantumGateLibrary StandardQuantumToffoli
open NativeFreshAncillaComposition (evaluate_transportCircuit)
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem maskList_off {n : ℕ} (sel : Fin n → Bool) (l : List (Fin n))
    (x : Bits (width n)) (w : Fin (width n)) (hw : ∀ i ∈ l, w ≠ dataWire n i) :
    wordPerm (maskTermPerm sel) l x w = x w := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change wordPerm (maskTermPerm sel) l (maskTermPerm sel i x) w = x w
    rw [ih _ (fun j hj => hw j (List.mem_cons_of_mem i hj))]
    cases h : sel i
    · simp [maskTermPerm,h]
    · simp only [maskTermPerm,h,ite_true,flipPerm_apply]
      exact flipWire_off x (hw i (by simp))

private theorem maskList_data {n : ℕ} (sel : Fin n → Bool) (l : List (Fin n))
    (hl : l.Nodup) (x : Bits (width n)) (i : Fin n) :
    wordPerm (maskTermPerm sel) l x (dataWire n i) =
      if i ∈ l ∧ sel i then flipBit (x (dataWire n i)) else x (dataWire n i) := by
  induction l generalizing x with
  | nil => simp [wordPerm]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    change wordPerm (maskTermPerm sel) l (maskTermPerm sel j x) (dataWire n i) = _
    rw [ih hl]
    by_cases hij : i = j
    · subst j
      cases h : sel i <;>
        simp [maskTermPerm,h,hj,flipWire_at]
    · have ht : maskTermPerm sel j x (dataWire n i) = x (dataWire n i) := by
        have hne := fun h => hij (dataWire_injective n h)
        cases h : sel j <;> simp [maskTermPerm,h,flipWire_off x hne]
      simp only [ht,List.mem_cons,hij,false_or]

def dataState {n : ℕ} (x : Bits n) : Bits (width n) :=
  fillPlacement (dataPlacement n) (fun _ => 0) x

@[simp] theorem restrict_dataState {n : ℕ} (x : Bits n) :
    restrict (dataPlacement n) (dataState x) = x := restrict_fillPlacement _ _ _

@[simp] theorem dataState_data {n : ℕ} (x : Bits n) (i : Fin n) :
    dataState x (dataWire n i) = x i :=
  congrFun (restrict_dataState x) i

private theorem dataState_off {n : ℕ} (x : Bits n) {w : Fin (width n)}
    (hw : ∀ i, w ≠ dataWire n i) : dataState x w = 0 :=
  fillPlacement_agreeOff _ _ _ w (by rintro ⟨i, hi⟩; exact hw i hi.symm)

theorem prepareState {n : ℕ} (x : Bits n) :
    maskPerm (fun i => decide (x i = 1)) (fun _ => 0) = dataState x := by
  apply eq_of_restrict_eq_of_agreeOff (p := dataPlacement n)
  · rw [restrict_dataState]
    funext i
    change maskPerm _ _ (dataWire n i) = x i
    rw [maskPerm,maskList_data _ _ (List.nodup_finRange _) _ _]
    have hbit : x i = 0 ∨ x i = 1 := by
      have h : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
      exact h (x i)
    rcases hbit with h | h <;> simp [h,flipBit]
  · intro j hj
    have hn (i : Fin n) : j ≠ dataWire n i := fun h => hj ⟨i,h.symm⟩
    rw [dataState_off x hn,maskPerm,maskList_off _ _ _ _ (fun i _ => hn i)]

def comparisonStart {n : ℕ} (x y : Bits n) : Bits (width n) :=
  flipWire (prefixWire n 0) (maskPerm (fun i => decide (y i = 0)) (dataState x))

theorem comparisonStart_data {n : ℕ} (x y : Bits n) (i : Fin n) :
    comparisonStart x y (dataWire n i) = 1 ↔ x i = y i := by
  rw [comparisonStart,flipWire_off _ (data_ne_prefix _ _ _),maskPerm,
    maskList_data _ _ (List.nodup_finRange _) _ _,dataState_data]
  have h : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  rcases h (x i) with hx | hx <;> rcases h (y i) with hy | hy <;> simp [hx,hy,flipBit]

theorem comparisonStart_marker {n : ℕ} (x y : Bits n) :
    comparisonStart x y (prefixWire n 0) = 1 := by
  have hn (i : Fin n) : prefixWire n 0 ≠ dataWire n i := (data_ne_prefix n i 0).symm
  rw [comparisonStart,flipWire_at,maskPerm,maskList_off _ _ _ _ (fun i _ => hn i),
    dataState_off _ hn]
  decide

theorem comparisonStart_scratch {n : ℕ} (x y : Bits n) (j : Fin (n+1)) (hj : j ≠ 0) :
    comparisonStart x y (prefixWire n j) = 0 := by
  have hn (i : Fin n) : prefixWire n j ≠ dataWire n i := (data_ne_prefix n i j).symm
  rw [comparisonStart,flipWire_off _ (fun h => hj (prefixWire_injective n h)),maskPerm,
    maskList_off _ _ _ _ (fun i _ => hn i),dataState_off _ hn]

theorem comparisonStart_flag {n : ℕ} (x y : Bits n) :
    comparisonStart x y (flagWire n) = 0 := by
  have hn (i : Fin n) : flagWire n ≠ dataWire n i := (data_ne_flag n i).symm
  rw [comparisonStart,flipWire_off _ (prefix_ne_flag n 0).symm,maskPerm,
    maskList_off _ _ _ _ (fun i _ => hn i),dataState_off _ hn]

def prefixRun (n k : ℕ) (start : Bits (width n)) : Bits (width n) :=
  wordPerm (prefixPerm n) ((List.finRange n).take k) start

private theorem prefixRun_step {n j : ℕ} (hj : j < n) (start : Bits (width n)) :
    prefixRun n (j+1) start = prefixPerm n ⟨j,hj⟩ (prefixRun n j start) := by
  have hlen : j < (List.finRange n).length := by simpa only [List.length_finRange] using hj
  rw [prefixRun, ← List.take_concat_get' _ _ hlen, prefixRun, wordPerm_apply, wordPerm_apply, List.foldl_append]
  simp only [List.foldl_cons,List.foldl_nil,List.getElem_finRange,Fin.cast_mk]

/-- The next prefix scratch wire is always initialized, and no step
changes a data wire or the final acceptance flag. -/
theorem prefixRun_invariant (n k : ℕ) (hk : k ≤ n) (start : Bits (width n))
    (hmarker : start (prefixWire n 0) = 1)
    (hzero : ∀ j : Fin (n+1), j ≠ 0 → start (prefixWire n j) = 0) :
    let current := prefixRun n k start
    (current (prefixWire n ⟨k, by omega⟩) = 1 ↔
      ∀ i : Fin n, i.val < k → start (dataWire n i) = 1) ∧
    (∀ j : Fin (n+1), k < j.val → current (prefixWire n j) = 0) ∧
    (∀ i, current (dataWire n i) = start (dataWire n i)) ∧
    current (flagWire n) = start (flagWire n) := by
  induction k with
  | zero =>
    change (start (prefixWire n 0) = 1 ↔ ∀ i : Fin n, i.val < 0 → _) ∧ _ ∧ _ ∧ _
    refine ⟨⟨fun _ i hi => (Nat.not_lt_zero _ hi).elim, fun _ => hmarker⟩,
      fun j hj => hzero j (fun h => by subst j; simp at hj), fun _ => rfl,rfl⟩
  | succ k ih =>
    have hi : k < n := by omega
    let i : Fin n := ⟨k,hi⟩
    let prev := prefixRun n k start
    obtain ⟨hprev,hscratch,hdata,hflag⟩ := ih (by omega)
    have hs : prev (prefixWire n i.succ) = 0 := hscratch i.succ (by simp [i])
    have hsame : prefixRun n (k+1) start =
        if prev (prefixWire n i.castSucc) = 1 ∧ prev (dataWire n i) = 1 then
          flipWire (prefixWire n i.succ) prev else prev := by
      rw [prefixRun_step hi,prefixPerm_action]
    have hparam : (prev (prefixWire n i.castSucc) = 1 ∧ prev (dataWire n i) = 1) ↔
        ∀ j : Fin n, j.val < k+1 → start (dataWire n j) = 1 := by
      constructor
      · rintro ⟨hp,hd⟩ j hj
        by_cases hjk : j.val = k
        · have hji : j = i := Fin.ext hjk
          subst j
          exact (hdata i).symm.trans hd
        · exact hprev.mp hp j (by omega)
      · intro h
        exact ⟨hprev.mpr (fun j hj => h j (by omega)),(hdata i).trans (h i (by simp [i]))⟩
    have ht : prefixRun n (k+1) start (prefixWire n i.succ) = 1 ↔
        prev (prefixWire n i.castSucc) = 1 ∧ prev (dataWire n i) = 1 := by
      rw [hsame]
      split_ifs with hh <;> simp [hh,hs,flipWire_at,flipBit]
    have hkeep (j : Fin (width n)) (hj : j ≠ prefixWire n i.succ) :
        prefixRun n (k+1) start j = prev j := by
      rw [hsame]
      split_ifs
      · exact flipWire_off prev hj
      · rfl
    refine ⟨ht.trans hparam,?_,?_,?_⟩
    · intro j hj
      have hj' : prefixWire n j ≠ prefixWire n i.succ := by
        intro h
        have hv := congrArg Fin.val (prefixWire_injective n h)
        simp [i] at hv
        omega
      exact (hkeep _ hj').trans (hscratch j (by omega))
    · intro j
      exact (hkeep _ (data_ne_prefix n j i.succ)).trans (hdata j)
    · exact (hkeep _ (prefix_ne_flag n i.succ).symm).trans hflag

theorem comparePerm_flag {n : ℕ} (x y : Bits n) :
    comparePerm y (dataState x) (flagWire n) = 1 ↔ x = y := by
  let start := comparisonStart x y
  have htake : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (by simp)
  obtain ⟨hprefix,_,_,hflag⟩ := prefixRun_invariant n n le_rfl start
    (comparisonStart_marker x y) (comparisonStart_scratch x y)
  have hh : prefixRun n n start (flagWire n) = 0 := hflag.trans (comparisonStart_flag x y)
  have hcomp : comparePerm y (dataState x) = flagPerm n (prefixRun n n start) := by
    simp only [comparePerm,prefixRun,htake,Equiv.trans_apply]
    rfl
  rw [hcomp,flagPerm_flag,hh]
  have hxor : ∀ b : Bit, xorBit b 0 = b := by decide
  rw [hxor]
  constructor
  · intro h
    funext i
    exact (comparisonStart_data x y i).mp (hprefix.mp h i i.isLt)
  · intro h
    apply hprefix.mpr
    intro i _
    exact (comparisonStart_data x y i).mpr (congrFun h i)

private theorem basisMap_mul_at {α : Type} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) (A : Matrix α α ℂ) (z x : α) :
    (basisMap e (fun _ => 1)*A) (e z) x = A z x := by
  rw [Matrix.mul_apply,Finset.sum_eq_single z]
  · simp [basisMap]
  · intro w _ hw
    have he : e z ≠ e w := fun h => hw (e.injective h).symm
    simp [basisMap,he]
  · simp

private theorem mul_basisMap_apply {α : Type} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) (A : Matrix α α ℂ) (z x : α) :
    (A*basisMap e (fun _ => 1)) z x = A z (e x) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (e x)]
  · simp [basisMap]
  · intro w _ hw
    simp [basisMap,hw]
  · simp

open Classical in
theorem endpointWord_column {n : ℕ} (x y : Bits n) (c : Circuit standardLibrary n)
    (z : Bits (width n)) :
    evaluate (endpointWord x y c) (comparePerm y z) (fun _ => 0) =
      if AgreeOff (dataPlacement n) z (fun _ => 0) then
        evaluate c (restrict (dataPlacement n) z) x else 0 := by
  rw [endpointWord,evaluate_append,evaluate_compareWord,basisMap_mul_at,evaluate_append,
    evaluate_maskWord,mul_basisMap_apply,prepareState,evaluate_transportCircuit]
  have hd (w : Fin (width n)) (hw : w ∉ Set.range (dataPlacement n)) :
      dataState x w = 0 := dataState_off _ (fun i h => hw ⟨i,h.symm⟩)
  have hag : AgreeOff (dataPlacement n) z (dataState x) ↔
      AgreeOff (dataPlacement n) z (fun _ => 0) := by
    constructor
    · intro h w hw
      exact (h w hw).trans (hd w hw)
    · intro h w hw
      exact (h w hw).trans (hd w hw).symm
  simp only [place,hag,restrict_dataState]

theorem acceptance_of_endpointWord {n : ℕ} (x y : Bits n) (c : Circuit standardLibrary n) :
    acceptance (ofCircuit (endpointWord x y c) (width_pos n)) = ‖evaluate c y x‖^2 := by
  classical
  rw [acceptance_ofCircuit]
  let f (z : Bits (width n)) : ℝ :=
    if z (flagWire n) = 1 then ‖evaluate (endpointWord x y c) z (fun _ => 0)‖^2 else 0
  change (∑ z, f z) = _
  rw [← Equiv.sum_comp (comparePerm y) f]
  calc
    (∑ z, f (comparePerm y z)) =
        ∑ z : Bits (width n), if AgreeOff (dataPlacement n) z (fun _ => 0) then
          if restrict (dataPlacement n) z = y then ‖evaluate c (restrict (dataPlacement n) z) x‖^2 else 0
        else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : AgreeOff (dataPlacement n) z (fun _ => 0)
      · let u := restrict (dataPlacement n) z
        have hz : dataState u = z := fillPlacement_restrict _ _ _ h
        have hflag : comparePerm y z (flagWire n) = 1 ↔ u = y := by
          rw [← hz]
          exact comparePerm_flag u y
        simp only [f,endpointWord_column,h,ite_true,hflag,u]
      · simp [f,endpointWord_column,h]
    _ = ∑ u : Bits n, if u = y then ‖evaluate c u x‖^2 else 0 :=
      sum_agreeOff (dataPlacement n) (fun _ => 0)
        (fun u => if u = y then ‖evaluate c u x‖^2 else 0)
    _ = ‖evaluate c y x‖^2 := by simp

theorem acceptance_endpointQuantumInstance (i : Instance (nativeSignature standardLibrary)) :
    acceptance (endpointQuantumInstance i) = i.probability := by
  rw [endpointQuantumInstance,acceptance_of_endpointWord,Instance.probability_eq_modulus_sq,
    Instance.modulus,Instance.amplitude_eq_native]
  rfl

end
end AdditiveDichotomyRebuild.StandardEndpointCircuitMachine
