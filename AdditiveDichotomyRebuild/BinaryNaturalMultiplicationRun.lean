import AdditiveDichotomyRebuild.BinaryNaturalMultiplicationMachine

/-! Exact traces and a cubic worst-case bound for the actual shift-add machine. -/
namespace AdditiveDichotomyRebuild.BinaryNaturalMultiplication

open ComputationalBitModel BinaryAdditionMachine Turing TM2
open BinaryPairPreparation (pairSteps pairSteps_le)

theorem demux_pass (xs as bs : Binary) :
    tick^[addSteps xs] (some (cfg (some .demux) false xs [] [] as [] bs)) =
      some (cfg (some .startA) false [] [] []
        ((lanes xs).1.reverse ++ as) [] ((lanes xs).2.reverse ++ bs)) := by
  induction xs using List.twoStepInduction generalizing as bs with
  | nil => simp [addSteps, lanes]
  | singleton x =>
      rw [addSteps, show 2 = 1 + 1 by rfl, Function.iterate_succ_apply, tick_demux_singleton]
      simp [lanes]
  | cons_cons x y xs ih _ =>
      rw [addSteps, Function.iterate_succ_apply, tick_demux_pair, ih]
      simp [lanes, List.append_assoc]

theorem startA_pass (xs out bs : Binary) :
    tick^[xs.length + 1] (some (cfg (some .startA) false [] out [] xs [] bs)) =
      some (cfg (some .startB) false [] (xs.reverse ++ out) [] [] [] bs) := by
  induction xs generalizing out with
  | nil => simp
  | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_startA_cons, ih]
      simp

theorem startB_pass (xs as out : Binary) :
    tick^[xs.length + 1] (some (cfg (some .startB) false [] as out [] [] xs)) =
      some (cfg (some .main) false [] as (xs.reverse ++ out) [] [] []) := by
  induction xs generalizing out with
  | nil => simp
  | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_startB_cons, ih]
      simp

def inputSteps (xs : Binary) : ℕ :=
  ((lanes xs).2.length + 1) + (((lanes xs).1.length + 1) + addSteps xs)

theorem input_pass (xs : Binary) :
    tick^[inputSteps xs] (some (cfg (some .demux) false xs [] [] [] [] [])) =
      some (cfg (some .main) false [] (lanes xs).1 (lanes xs).2 [] [] []) := by
  rw [inputSteps, Function.iterate_add_apply,
    Function.iterate_add_apply tick ((lanes xs).1.length + 1), demux_pass]
  simp only [List.append_nil]
  have ha := startA_pass (lanes xs).1.reverse [] (lanes xs).2.reverse
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at ha
  rw [ha]
  simpa using startB_pass (lanes xs).2.reverse (lanes xs).1 []

theorem inputSteps_le (xs : Binary) : inputSteps xs ≤ 3 * xs.length + 3 := by
  have h := lanes_length xs
  have ht := addSteps_le xs
  dsimp [inputSteps]
  omega

theorem add_pass (b acc a out copy : Binary) (carry : Bool) :
    tick^[pairSteps b acc] (some (cfg (some .add) carry [] a b acc out copy)) =
      some (cfg (some .copyBack) false [] a [] []
        ((addCarry carry b acc).reverse ++ out) (b.reverse ++ copy)) := by
  induction b, acc using interleave.induct generalizing carry out copy with
  | case1 => cases carry <;> simp [pairSteps, addCarry, interleave, addRaw]
  | case2 x bs ih =>
      rw [pairSteps, Function.iterate_succ_apply, tick_add_left, ih]
      simp [addCarry, interleave, addRaw, List.append_assoc]
  | case3 y cs ih =>
      rw [pairSteps, Function.iterate_succ_apply, tick_add_right, ih]
      simp [addCarry, interleave, addRaw, List.append_assoc]
  | case4 x bs y cs ih =>
      rw [pairSteps, Function.iterate_succ_apply, tick_add_pair, ih]
      simp [addCarry, interleave, addRaw, List.append_assoc]

theorem copyBack_pass (xs a b out : Binary) :
    tick^[xs.length + 1] (some (cfg (some .copyBack) false [] a b [] out xs)) =
      some (cfg (some .sumBack) false [] a (xs.reverse ++ b) [] out []) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_copyBack_cons, ih]
      simp

theorem sumBack_pass (xs a b acc : Binary) :
    tick^[xs.length + 1] (some (cfg (some .sumBack) false [] a b acc xs [])) =
      some (cfg (some .main) false [] a (false :: b) (xs.reverse ++ acc) [] []) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_sumBack_cons, ih]
      simp

def addTime (b acc : Binary) : ℕ :=
  ((addBits b acc).length + 1) + ((b.length + 1) + pairSteps b acc)

theorem add_run (a b acc : Binary) :
    tick^[addTime b acc] (some (cfg (some .add) false [] a b acc [] [])) =
      some (cfg (some .main) false [] a (false :: b) (addBits b acc) [] []) := by
  rw [addTime, Function.iterate_add_apply,
    Function.iterate_add_apply tick (b.length + 1), add_pass]
  simp only [List.append_nil]
  change tick^[(addBits b acc).length + 1]
    (tick^[b.length + 1] (some (cfg (some .copyBack) false [] a [] []
      (addBits b acc).reverse b.reverse))) = _
  have hb := copyBack_pass b.reverse a [] (addBits b acc).reverse
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hb
  rw [hb]
  simpa using sumBack_pass (addBits b acc).reverse a b []

theorem addTime_le (b acc : Binary) : addTime b acc + 1 ≤ 5 * (b.length + acc.length + 1) := by
  have h := addBits_length_le b acc
  have hp := pairSteps_le b acc
  dsimp [addTime]
  omega

theorem clearB_pass (xs acc : Binary) :
    tick^[xs.length + 1] (some (cfg (some .clearB) false [] [] xs acc [] [])) =
      some (cfg (some .reverseAcc) false [] [] [] acc [] []) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_clearB_cons, ih]

theorem reverseAcc_pass (xs out : Binary) :
    tick^[xs.length + 1] (some (cfg (some .reverseAcc) false out [] [] xs [] [])) =
      some (cfg (some .trim) false (xs.reverse ++ out) [] [] [] [] []) := by
  induction xs generalizing out with
  | nil => simp
  | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_reverseAcc_cons, ih]
      simp

theorem trim_pass (xs : Binary) :
    tick^[trimSteps xs] (some (cfg (some .trim) false xs [] [] [] [] [])) =
      some (cfg (some .emit) false (trimHigh xs) [] [] [] [] []) := by
  induction xs with
  | nil => simp [trimSteps, trimHigh]
  | cons x xs ih =>
      cases x
      · rw [trimSteps, Function.iterate_succ_apply, tick_trim_false, ih]
        rfl
      · simp [trimSteps, trimHigh]

theorem emit_pass (xs out : Binary) :
    tick^[xs.length + 1] (some (cfg (some .emit) false xs [] [] [] out [])) =
      some (cfg none false [] [] [] [] (xs.reverse ++ out) []) := by
  induction xs generalizing out with
  | nil => simp
  | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_emit_cons, ih]
      simp

def finishTime (b acc : Binary) : ℕ :=
  ((trimHigh acc.reverse).length + 1) +
    (trimSteps acc.reverse + ((acc.length + 1) + ((b.length + 1) + 1)))

theorem finish_run (b acc : Binary) :
    tick^[finishTime b acc] (some (cfg (some .main) false [] [] b acc [] [])) =
      some (cfg none false [] [] [] [] (canonicalize acc) []) := by
  rw [finishTime, Function.iterate_add_apply,
    Function.iterate_add_apply tick (trimSteps acc.reverse),
    Function.iterate_add_apply tick (acc.length + 1),
    Function.iterate_add_apply tick (b.length + 1)]
  simp only [Function.iterate_one, tick_main_nil]
  rw [clearB_pass, reverseAcc_pass]
  simp only [List.append_nil]
  rw [trim_pass, emit_pass]
  simp [canonicalize]

theorem finishTime_le (b acc : Binary) : finishTime b acc ≤ 5 * (b.length + acc.length + 1) := by
  have hh := trimHigh_length acc.reverse
  have ht := trimSteps_le acc.reverse
  simp only [List.length_reverse] at hh ht
  dsimp [finishTime]
  omega

def mainTime : Binary → Binary → Binary → ℕ
  | [], b, acc => finishTime b acc
  | false :: as, b, acc => mainTime as (false :: b) acc + 1
  | true :: as, b, acc => mainTime as (false :: b) (addBits b acc) + (addTime b acc + 1)

theorem main_run (as b acc : Binary) :
    tick^[mainTime as b acc] (some (cfg (some .main) false [] as b acc [] [])) =
      some (cfg none false [] [] [] [] (canonicalize (multiplyAcc as b acc)) []) := by
  induction as generalizing b acc with
  | nil => exact finish_run b acc
  | cons x xs ih =>
      cases x
      · rw [mainTime, Function.iterate_succ_apply, tick_main_false, ih]
        rfl
      · rw [mainTime, Function.iterate_add_apply, Function.iterate_succ_apply,
          tick_main_true, add_run, ih]
        rfl

theorem mainTime_le (as b acc : Binary) :
    mainTime as b acc ≤ 10 * (as.length + 1) *
      (potential as.length b.length acc.length + 1) := by
  induction as generalizing b acc with
  | nil =>
      have h := finishTime_le b acc
      simp only [mainTime, List.length_nil, potential]
      omega
  | cons x xs ih =>
      cases x
      · have ht := ih (false :: b) acc
        have hp := potential_false xs.length b.length acc.length
        have hm := Nat.mul_le_mul_left (10 * (xs.length + 1))
          (Nat.add_le_add_right hp 1)
        simp only [List.length_cons] at ht ⊢
        simp only [mainTime]
        nlinarith
      · have ht := ih (false :: b) (addBits b acc)
        have hp := potential_true xs.length b.length acc.length (addBits b acc).length
          (addBits_length_le b acc)
        have hm := Nat.mul_le_mul_left (10 * (xs.length + 1))
          (Nat.add_le_add_right hp 1)
        have hr := addTime_le b acc
        have hl := lengths_le_potential (xs.length + 1) b.length acc.length
        simp only [List.length_cons] at ht ⊢
        simp only [mainTime]
        nlinarith

def runtime (xs : Binary) : ℕ :=
  mainTime (lanes xs).1 (lanes xs).2 [] + inputSteps xs

theorem runtime_le (xs : Binary) :
    runtime xs ≤ 20 * (xs.length + 1) ^ 3 + 3 * xs.length + 3 := by
  obtain ⟨ha, hb⟩ := lanes_length xs
  have ht := mainTime_le (lanes xs).1 (lanes xs).2 []
  have hi := inputSteps_le xs
  have hprod : (lanes xs).1.length * ((lanes xs).2.length + (lanes xs).1.length + 1) ≤
      xs.length * (xs.length + xs.length + 1) :=
    Nat.mul_le_mul ha (by omega)
  have hp : potential (lanes xs).1.length (lanes xs).2.length 0 + 1 ≤
      2 * (xs.length + 1)^2 := by
    dsimp [potential]
    nlinarith
  have hm := Nat.mul_le_mul_left 10
    (Nat.mul_le_mul (Nat.add_le_add_right ha 1) hp)
  simp only [List.length_nil] at ht
  dsimp [runtime]
  nlinarith

@[simp] theorem init_eq (xs : Binary) :
    initList tm xs = cfg (some .demux) false xs [] [] [] [] [] := by
  unfold initList cfg
  congr 1
  funext p
  cases p <;> rfl

@[simp] theorem halt_eq (xs : Binary) :
    haltList tm xs = cfg none false [] [] [] [] xs [] := by
  unfold haltList cfg
  congr 1
  funext p
  cases p <;> rfl

theorem multiply_exact_steps (xs : Binary) :
    tick^[runtime xs] (some (initList tm xs)) = some (haltList tm (rawMultiply xs)) := by
  rw [runtime, Function.iterate_add_apply, init_eq, input_pass, main_run, halt_eq]
  rfl

def outputsWithin (xs : Binary) :
    machine.OutputsWithin xs (rawMultiply xs) (20 * (xs.length + 1)^3 + 3 * xs.length + 3) where
  steps := runtime xs
  evals_in_steps := by
    change tick^[runtime xs] (some (initList tm (xs.map id))) =
      some (haltList tm ((rawMultiply xs).map id))
    simp only [List.map_id_fun]
    dsimp only [id]
    exact multiply_exact_steps xs
  steps_le_m := runtime_le xs

theorem bitPolyTime_rawMultiply : BitPolyTime rawMultiply := by
  refine ⟨machine, 20 * (Polynomial.X + 1)^3 + 3 * Polynomial.X + 3, ?_⟩
  intro xs
  simpa using (show Nonempty (machine.OutputsWithin xs (rawMultiply xs)
    (20 * (xs.length + 1)^3 + 3 * xs.length + 3)) from ⟨outputsWithin xs⟩)

end AdditiveDichotomyRebuild.BinaryNaturalMultiplication
