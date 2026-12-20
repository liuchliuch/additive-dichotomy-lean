import AdditiveDichotomyRebuild.BinaryBlockDecoderMachine
import AdditiveDichotomyRebuild.BitMachineComposition

/-!
# Actual total second-block decoding

A single-stack machine skips the first escaped block, retaining its suffix.
It returns the empty list on an invalid or unterminated first block. Composing
it with the actual total first-payload decoder gives the total second-payload
decoder, including all malformed inputs. No parser is a machine primitive.
-/
namespace AdditiveDichotomyRebuild.BinarySecondBlockDecoder

open ComputationalBitModel BinaryBlockDecoderMachine Turing TM2 TM2.Stmt
set_option backward.isDefEq.respectTransparency false

abbrev Statement := TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool)

def program (_ : Unit) : Statement :=
  pop () (fun _ b => b)
    (branch Option.isSome
      (branch (fun b => b.getD false)
        (load (fun _ => none) halt)
        (pop () (fun _ b => b)
          (branch Option.isSome
            (load (fun _ => none) (goto (fun _ => ())))
            (load (fun _ => none) halt))))
      (load (fun _ => none) halt))

def tm : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := program

def machine : BitMachine where
  machine :=
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

def cfg (label : Option Unit) (bits : Binary) : tm.Cfg :=
  ⟨label, none, fun _ => bits⟩

def tick (c : Option tm.Cfg) : Option tm.Cfg := c.bind tm.step

@[simp] theorem update_tape (xs ys : Binary) :
    Function.update (fun _ : Unit => xs) () ys = (fun _ => ys) := by
  funext k
  cases k
  simp

@[simp] theorem tick_nil : tick (some (cfg (some ()) [])) = some (cfg none []) := by
  simp [tick, cfg, tm, program, FinTM2.step, TM2.step, TM2.stepAux]

@[simp] theorem tick_end (xs : Binary) :
    tick (some (cfg (some ()) (true :: xs))) = some (cfg none xs) := by
  simp [tick, cfg, tm, program, FinTM2.step, TM2.step, TM2.stepAux]

@[simp] theorem tick_dangling :
    tick (some (cfg (some ()) [false])) = some (cfg none []) := by
  simp [tick, cfg, tm, program, FinTM2.step, TM2.step, TM2.stepAux]

@[simp] theorem tick_pair (b : Bool) (xs : Binary) :
    tick (some (cfg (some ()) (false :: b :: xs))) = some (cfg (some ()) xs) := by
  simp [tick, cfg, tm, program, FinTM2.step, TM2.step, TM2.stepAux]

def afterFirstBlock (bits : Binary) : Binary := ((readBlock bits).map Prod.snd).getD []

@[simp] theorem afterFirstBlock_nil : afterFirstBlock [] = [] := rfl

@[simp] theorem afterFirstBlock_end (xs : Binary) : afterFirstBlock (true :: xs) = xs := rfl

@[simp] theorem afterFirstBlock_dangling : afterFirstBlock [false] = [] := rfl

@[simp] theorem afterFirstBlock_pair (b : Bool) (xs : Binary) :
    afterFirstBlock (false :: b :: xs) = afterFirstBlock xs := by
  unfold afterFirstBlock
  cases hr : readBlock xs <;> simp [readBlock, hr]

@[simp] theorem afterFirstBlock_block_append (payload suffix : Binary) :
    afterFirstBlock (block payload ++ suffix) = suffix := by
  simp [afterFirstBlock]

def steps : Binary → ℕ
  | [] => 1
  | true :: _ => 1
  | false :: [] => 1
  | false :: _ :: rest => steps rest + 1

theorem steps_le (bits : Binary) : steps bits ≤ bits.length + 1 := by
  induction bits using List.twoStepInduction with
  | nil => simp [steps]
  | singleton b => cases b <;> simp [steps]
  | cons_cons b c xs ih _ => cases b <;> simp [steps]; omega

theorem run_total (bits : Binary) :
    tick^[steps bits] (some (cfg (some ()) bits)) =
      some (cfg none (afterFirstBlock bits)) := by
  induction bits using List.twoStepInduction with
  | nil => simp [steps]
  | singleton b => cases b <;> simp [steps]
  | cons_cons b c xs ih _ =>
      cases b
      · rw [steps, Function.iterate_succ_apply, tick_pair, ih, afterFirstBlock_pair]
      · simp [steps]

@[simp] theorem init_eq (bits : Binary) : initList tm bits = cfg (some ()) bits := by
  unfold initList cfg
  congr 1

@[simp] theorem halt_eq (bits : Binary) : haltList tm bits = cfg none bits := by
  unfold haltList cfg
  congr 1

def outputsWithin (bits : Binary) :
    machine.OutputsWithin bits (afterFirstBlock bits) (bits.length + 1) where
  steps := steps bits
  evals_in_steps := by
    change tick^[steps bits] (some (initList tm (bits.map id))) =
      some (haltList tm ((afterFirstBlock bits).map id))
    simpa only [List.map_id_fun, id_eq, init_eq, halt_eq] using run_total bits
  steps_le_m := steps_le bits

theorem bitPolyTime_afterFirstBlock : BitPolyTime afterFirstBlock := by
  refine ⟨machine, Polynomial.X + 1, ?_⟩
  intro bits
  simpa using (show Nonempty (machine.OutputsWithin bits (afterFirstBlock bits)
    (bits.length + 1)) from ⟨outputsWithin bits⟩)

/-- Decode the second block, returning `[]` if either block is malformed.
Any suffix after the second block is ignored, as in firstPayload. -/
def secondPayload (bits : Binary) : Binary := firstPayload (afterFirstBlock bits)

theorem secondPayload_spec (bits : Binary) :
    secondPayload bits = ((do
      let (_, tail) ← readBlock bits
      let (payload, _) ← readBlock tail
      pure payload) : Option Binary).getD [] := by
  unfold secondPayload afterFirstBlock firstPayload
  cases hr : readBlock bits with
  | none => simp [readBlock]
  | some p => rcases p with ⟨payload, tail⟩; cases ht : readBlock tail <;> simp [ht]

@[simp] theorem secondPayload_blocks (a b tail : Binary) :
    secondPayload (block a ++ block b ++ tail) = b := by
  simp [secondPayload, List.append_assoc]

/-- The total decoder is computed by the concrete composite finite machine. -/
theorem bitPolyTime_secondPayload : BitPolyTime secondPayload :=
  bitPolyTime_firstPayload.comp bitPolyTime_afterFirstBlock

end AdditiveDichotomyRebuild.BinarySecondBlockDecoder
