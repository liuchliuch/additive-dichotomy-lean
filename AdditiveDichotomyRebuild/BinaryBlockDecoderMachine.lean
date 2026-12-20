import AdditiveDichotomyRebuild.BinaryCodecMachine

/-!
# A finite linear-time block-payload decoder

This total two-stack machine returns the payload of the first escaped block,
discarding its suffix, and returns the empty word on malformed input. The
operational proof covers every input, including unterminated escape sequences.
All working alphabets and registers are finite; no parser is an atomic machine
instruction. This is a primitive for bit algorithms, not a complete circuit
parser or a proof of the paper's estimator complexity.
-/
namespace AdditiveDichotomyRebuild.BinaryBlockDecoderMachine

open ComputationalBitModel
open Turing TM2 TM2.Stmt
open BinaryCodecMachine (tape)

inductive Label where
  | decode | clear | restore | reject
  deriving DecidableEq

instance : Fintype Label where
  elems := {.decode, .clear, .restore, .reject}
  complete l := by cases l <;> simp

abbrev Statement := TM2.Stmt (fun _ : Bool => Bool) Label (Option Bool)

def program : Label → Statement
  | .decode =>
      pop false (fun _ b => b)
        (branch Option.isSome
          (branch (fun b => b.getD false)
            (load (fun _ => none) (goto (fun _ => .clear)))
            (pop false (fun _ b => b)
              (branch Option.isSome
                (push true (fun b => b.getD false)
                  (load (fun _ => none) (goto (fun _ => .decode))))
                (goto (fun _ => .reject)))))
          (goto (fun _ => .reject)))
  | .clear =>
      pop false (fun _ b => b)
        (branch Option.isSome
          (load (fun _ => none) (goto (fun _ => .clear)))
          (goto (fun _ => .restore)))
  | .restore =>
      pop true (fun _ b => b)
        (branch Option.isSome
          (push false (fun b => b.getD false)
            (load (fun _ => none) (goto (fun _ => .restore))))
          halt)
  | .reject =>
      pop true (fun _ b => b)
        (branch Option.isSome
          (load (fun _ => none) (goto (fun _ => .reject)))
          halt)

def tm : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := Label
  main := .decode
  σ := Option Bool
  initialState := none
  m := program

def machine : BitMachine where
  machine :=
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

def cfg (label : Option Label) (out scratch : Binary) : tm.Cfg :=
  ⟨label, none, tape out scratch⟩

def tick (c : Option tm.Cfg) : Option tm.Cfg := c.bind tm.step

@[simp] theorem tick_decode_pair (b : Bool) (xs acc : Binary) :
    tick (some (cfg (some .decode) (false :: b :: xs) acc)) =
      some (cfg (some .decode) xs (b :: acc)) := by
  change some (TM2.stepAux (program .decode) none (tape (false :: b :: xs) acc)) = _
  simp [program, TM2.stepAux, cfg, tm]
  rfl

@[simp] theorem tick_decode_end (xs acc : Binary) :
    tick (some (cfg (some .decode) (true :: xs) acc)) =
      some (cfg (some .clear) xs acc) := by
  change some (TM2.stepAux (program .decode) none (tape (true :: xs) acc)) = _
  simp [program, TM2.stepAux, cfg, tm]
  rfl

@[simp] theorem tick_decode_nil (acc : Binary) :
    tick (some (cfg (some .decode) [] acc)) = some (cfg (some .reject) [] acc) := by
  change some (TM2.stepAux (program .decode) none (tape [] acc)) = _
  simp [program, TM2.stepAux, cfg, tm]
  rfl

@[simp] theorem tick_decode_dangling (acc : Binary) :
    tick (some (cfg (some .decode) [false] acc)) =
      some (cfg (some .reject) [] acc) := by
  change some (TM2.stepAux (program .decode) none (tape [false] acc)) = _
  simp [program, TM2.stepAux, cfg, tm]
  rfl

@[simp] theorem tick_clear_cons (b : Bool) (xs acc : Binary) :
    tick (some (cfg (some .clear) (b :: xs) acc)) =
      some (cfg (some .clear) xs acc) := by
  change some (TM2.stepAux (program .clear) none (tape (b :: xs) acc)) = _
  simp [program, TM2.stepAux, cfg, tm]
  rfl

@[simp] theorem tick_clear_nil (acc : Binary) :
    tick (some (cfg (some .clear) [] acc)) = some (cfg (some .restore) [] acc) := by
  change some (TM2.stepAux (program .clear) none (tape [] acc)) = _
  simp [program, TM2.stepAux, cfg, tm]
  rfl

@[simp] theorem tick_restore_cons (b : Bool) (out xs : Binary) :
    tick (some (cfg (some .restore) out (b :: xs))) =
      some (cfg (some .restore) (b :: out) xs) := by
  change some (TM2.stepAux (program .restore) none (tape out (b :: xs))) = _
  simp [program, TM2.stepAux, cfg, tm]
  rfl

@[simp] theorem tick_restore_nil (out : Binary) :
    tick (some (cfg (some .restore) out [])) = some (cfg none out []) := by
  change some (TM2.stepAux (program .restore) none (tape out [])) = _
  simp [program, TM2.stepAux, cfg, tm]
  rfl

@[simp] theorem tick_reject_cons (b : Bool) (xs : Binary) :
    tick (some (cfg (some .reject) [] (b :: xs))) =
      some (cfg (some .reject) [] xs) := by
  change some (TM2.stepAux (program .reject) none (tape [] (b :: xs))) = _
  simp [program, TM2.stepAux, cfg, tm]
  rfl

@[simp] theorem tick_reject_nil :
    tick (some (cfg (some .reject) [] [])) = some (cfg none [] []) := by
  change some (TM2.stepAux (program .reject) none (tape [] [])) = _
  simp [program, TM2.stepAux, cfg, tm]
  rfl

theorem clear_pass (xs acc : Binary) :
    tick^[xs.length + 1] (some (cfg (some .clear) xs acc)) =
      some (cfg (some .restore) [] acc) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_clear_cons, ih]

theorem restore_pass (xs out : Binary) :
    tick^[xs.length + 1] (some (cfg (some .restore) out xs)) =
      some (cfg none (xs.reverse ++ out) []) := by
  induction xs generalizing out with
  | nil => simp
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_restore_cons, ih]
      simp

theorem reject_pass (xs : Binary) :
    tick^[xs.length + 1] (some (cfg (some .reject) [] xs)) =
      some (cfg none [] []) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply,
        tick_reject_cons, ih]

def decoded (acc bits : Binary) : Binary :=
  match readBlock bits with
  | none => []
  | some (payload, _) => acc.reverse ++ payload

theorem decoded_pair (b : Bool) (xs acc : Binary) :
    decoded acc (false :: b :: xs) = decoded (b :: acc) xs := by
  unfold decoded
  cases hr : readBlock xs with
  | none => simp [readBlock, hr]
  | some p => simp [readBlock, hr, List.append_assoc]

theorem finish_success (xs acc : Binary) :
    tick^[xs.length + acc.length + 3] (some (cfg (some .decode) (true :: xs) acc)) =
      some (cfg none acc.reverse []) := by
  have ht : xs.length + acc.length + 3 = (acc.length + 1 + (xs.length + 1)) + 1 := by omega
  rw [ht, Function.iterate_succ_apply, tick_decode_end,
    Function.iterate_add_apply, clear_pass, restore_pass]
  simp

theorem run_total (bits acc : Binary) :
    ∃ steps ≤ bits.length + acc.length + 2,
      tick^[steps] (some (cfg (some .decode) bits acc)) =
        some (cfg none (decoded acc bits) []) := by
  induction bits using List.twoStepInduction generalizing acc with
  | nil =>
      refine ⟨acc.length + 2, by simp, ?_⟩
      rw [show acc.length + 2 = (acc.length + 1) + 1 by omega,
        Function.iterate_succ_apply, tick_decode_nil, reject_pass]
      rfl
  | singleton b =>
      cases b
      · refine ⟨acc.length + 2, by simp, ?_⟩
        rw [show acc.length + 2 = (acc.length + 1) + 1 by omega,
          Function.iterate_succ_apply, tick_decode_dangling, reject_pass]
        rfl
      · refine ⟨acc.length + 3, by simp, ?_⟩
        simpa [decoded, readBlock] using finish_success [] acc
  | cons_cons b c xs ih _ =>
      cases b
      · rcases ih (c :: acc) with ⟨steps, hbound, hrun⟩
        refine ⟨steps + 1, by simp only [List.length_cons] at *; omega, ?_⟩
        rw [Function.iterate_succ_apply, tick_decode_pair, hrun, decoded_pair]
      · refine ⟨(c :: xs).length + acc.length + 3, by simp, ?_⟩
        simpa [decoded, readBlock] using finish_success (c :: xs) acc

def firstPayload (bits : Binary) : Binary := ((readBlock bits).map Prod.fst).getD []

theorem decoded_nil (bits : Binary) : decoded [] bits = firstPayload bits := by
  unfold decoded firstPayload
  cases readBlock bits <;> simp

@[simp] theorem firstPayload_block_append (payload tail : Binary) :
    firstPayload (block payload ++ tail) = payload := by
  simp [firstPayload]

@[simp] theorem init_eq (xs : Binary) : initList tm xs = cfg (some .decode) xs [] := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

@[simp] theorem halt_eq (xs : Binary) : haltList tm xs = cfg none xs [] := by
  unfold haltList cfg
  congr 1
  funext k
  cases k <;> rfl

theorem outputsWithin (xs : Binary) :
    Nonempty (machine.OutputsWithin xs (firstPayload xs) (xs.length + 2)) := by
  rcases run_total xs [] with ⟨steps, hbound, hrun⟩
  refine ⟨{ steps := steps, evals_in_steps := ?_, steps_le_m := by simpa using hbound }⟩
  change tick^[steps] (some (initList tm (xs.map id))) =
    some (haltList tm ((firstPayload xs).map id))
  simp only [List.map_id_fun]
  dsimp only [id]
  rw [init_eq, halt_eq]
  simpa only [decoded_nil] using hrun

/-- The literal first-block parser has a uniform linear bound on all bitstrings. -/
theorem bitPolyTime_firstPayload : BitPolyTime firstPayload := by
  refine ⟨machine, Polynomial.X + 2, ?_⟩
  intro xs
  simpa using outputsWithin xs

end AdditiveDichotomyRebuild.BinaryBlockDecoderMachine
