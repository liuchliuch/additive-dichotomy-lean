import AdditiveDichotomyRebuild.BinaryNaturalAddition
import AdditiveDichotomyRebuild.BitMachineFanout

/-! Actual finite concatenation of two framed words. The four-label,
two-stack machine decodes two escaped payloads into a reversed work stack,
clears the trailing input, and restores the concatenation. The resulting
`BitPolyTime.append` closure includes all copying and framing costs. -/
namespace AdditiveDichotomyRebuild.BinaryPairFlatten

open ComputationalBitModel Turing TM2 TM2.Stmt
open BinaryCodecMachine (tape)
set_option backward.isDefEq.respectTransparency false

inductive Label where
  | first | second | clear | restore
  deriving DecidableEq

instance : Fintype Label where
  elems := {.first, .second, .clear, .restore}
  complete l := by cases l <;> simp

def scanLabel (first : Bool) : Label := if first then .first else .second
abbrev Statement := TM2.Stmt (fun _ : Bool => Bool) Label (Option Bool)

def finish (next : Option Label) : Statement :=
  load (fun _ => none) (match next with | none => halt | some l => goto (fun _ => l))

def scanProgram (first : Bool) : Statement :=
  pop false (fun _ b => b)
    (branch Option.isSome
      (branch (fun b => b.getD false)
        (finish (some (if first then .second else .clear)))
        (pop false (fun _ b => b)
          (branch Option.isSome
            (push true (fun b => b.getD false) (finish (some (scanLabel first))))
            (finish (some .clear)))))
      (finish (some .clear)))

def program : Label → Statement
  | .first => scanProgram true
  | .second => scanProgram false
  | .clear => pop false (fun _ b => b)
      (branch Option.isSome (finish (some .clear)) (finish (some .restore)))
  | .restore => pop true (fun _ b => b)
      (branch Option.isSome
        (push false (fun b => b.getD false) (finish (some .restore))) (finish none))

def tm : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := Label
  main := .first
  σ := Option Bool
  initialState := none
  m := program

def machine : BitMachine where
  machine := { tm := tm, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

def cfg (label : Option Label) (io work : Binary) : tm.Cfg := ⟨label, none, tape io work⟩
def tick (c : Option tm.Cfg) : Option tm.Cfg := c.bind tm.step

macro "flatten_step" : tactic => `(tactic|
  simp [tick, cfg, tm, program, scanProgram, scanLabel, finish, FinTM2.step, TM2.step, TM2.stepAux])

@[simp] theorem tick_scan_nil (first : Bool) (acc : Binary) :
    tick (some (cfg (some (scanLabel first)) [] acc)) = some (cfg (some .clear) [] acc) := by
  cases first <;> flatten_step

@[simp] theorem tick_scan_dangling (first : Bool) (acc : Binary) :
    tick (some (cfg (some (scanLabel first)) [false] acc)) = some (cfg (some .clear) [] acc) := by
  cases first <;> flatten_step

@[simp] theorem tick_scan_end (first : Bool) (bits acc : Binary) :
    tick (some (cfg (some (scanLabel first)) (true :: bits) acc)) =
      some (cfg (some (if first then .second else .clear)) bits acc) := by
  cases first <;> flatten_step

@[simp] theorem tick_scan_pair (first b : Bool) (bits acc : Binary) :
    tick (some (cfg (some (scanLabel first)) (false :: b :: bits) acc)) =
      some (cfg (some (scanLabel first)) bits (b :: acc)) := by
  cases first <;> flatten_step

@[simp] theorem tick_clear_nil (acc : Binary) :
    tick (some (cfg (some .clear) [] acc)) = some (cfg (some .restore) [] acc) := by flatten_step

@[simp] theorem tick_clear_cons (b : Bool) (bits acc : Binary) :
    tick (some (cfg (some .clear) (b :: bits) acc)) = some (cfg (some .clear) bits acc) := by flatten_step

@[simp] theorem tick_restore_nil (bits : Binary) :
    tick (some (cfg (some .restore) bits [])) = some (cfg none bits []) := by flatten_step

@[simp] theorem tick_restore_cons (b : Bool) (bits acc : Binary) :
    tick (some (cfg (some .restore) bits (b :: acc))) =
      some (cfg (some .restore) (b :: bits) acc) := by flatten_step

def scanPayload (first : Bool) : Binary → Binary × Binary
  | [] => ([], [])
  | [false] => ([], [])
  | true :: bits => if first then scanPayload false bits else ([], bits)
  | false :: b :: bits =>
      let r := scanPayload first bits
      (b :: r.1, r.2)

def scanSteps (first : Bool) : Binary → ℕ
  | [] => 1
  | [false] => 1
  | true :: bits => if first then scanSteps false bits + 1 else 1
  | false :: _ :: bits => scanSteps first bits + 1

theorem scan_bounds (bits : Binary) (first : Bool) :
    (scanPayload first bits).1.length + (scanPayload first bits).2.length ≤ bits.length ∧
      scanSteps first bits ≤ bits.length + 1 := by
  induction bits using List.twoStepInduction generalizing first with
  | nil => simp [scanPayload, scanSteps]
  | singleton b => cases b <;> cases first <;> simp [scanPayload, scanSteps]
  | cons_cons a b bits ih ih' =>
      cases a
      · simp only [scanPayload, scanSteps, List.length_cons]
        have h := ih first
        omega
      · cases first
        · simp [scanPayload, scanSteps]
        · have h := ih' b false
          simp only [scanPayload, scanSteps, ite_true, List.length_cons] at h ⊢
          omega

theorem scan_run (bits acc : Binary) (first : Bool) :
    tick^[scanSteps first bits] (some (cfg (some (scanLabel first)) bits acc)) =
      some (cfg (some .clear) (scanPayload first bits).2
        ((scanPayload first bits).1.reverse ++ acc)) := by
  induction bits using List.twoStepInduction generalizing first acc with
  | nil => simp [scanSteps, scanPayload]
  | singleton b =>
      cases b <;> cases first <;>
        simp [scanSteps, scanPayload, tick, cfg, tm, program, scanProgram, finish,
          scanLabel, FinTM2.step, TM2.step, TM2.stepAux]
  | cons_cons a b bits ih ih' =>
      cases a
      · rw [scanSteps, Function.iterate_succ_apply, tick_scan_pair, ih]
        simp [scanPayload]
      · cases first
        · simp [scanSteps, scanPayload]
        · rw [scanSteps, ite_eq_left rfl, Function.iterate_succ_apply, tick_scan_end]
          simpa [scanPayload, scanLabel] using ih' b acc false

theorem clear_pass (bits acc : Binary) :
    tick^[bits.length + 1] (some (cfg (some .clear) bits acc)) =
      some (cfg (some .restore) [] acc) := by
  induction bits with
  | nil => simp
  | cons b bits ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_clear_cons, ih]

theorem restore_pass (acc bits : Binary) :
    tick^[acc.length + 1] (some (cfg (some .restore) bits acc)) =
      some (cfg none (acc.reverse ++ bits) []) := by
  induction acc generalizing bits with
  | nil => simp
  | cons b acc ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, tick_restore_cons, ih]
      simp

def rawFlatten (bits : Binary) : Binary := (scanPayload true bits).1
def runtime (bits : Binary) : ℕ :=
  ((scanPayload true bits).1.length + 1) + ((scanPayload true bits).2.length + 1 + scanSteps true bits)

theorem run_total (bits : Binary) :
    tick^[runtime bits] (some (cfg (some .first) bits [])) = some (cfg none (rawFlatten bits) []) := by
  have hs := scan_run bits [] true
  simp only [scanLabel, ite_true, List.append_nil] at hs
  rw [runtime, Function.iterate_add_apply,
    Function.iterate_add_apply tick ((scanPayload true bits).2.length + 1), hs, clear_pass]
  have hr := restore_pass (scanPayload true bits).1.reverse []
  simpa [rawFlatten] using hr

theorem runtime_le (bits : Binary) : runtime bits ≤ 2 * bits.length + 3 := by
  have h := scan_bounds bits true
  unfold runtime
  omega

@[simp] theorem init_eq (bits : Binary) : initList tm bits = cfg (some .first) bits [] := by
  unfold initList cfg
  congr 1
  funext b
  cases b <;> rfl

@[simp] theorem halt_eq (bits : Binary) : haltList tm bits = cfg none bits [] := by
  unfold haltList cfg
  congr 1
  funext b
  cases b <;> rfl

theorem bitPolyTime_rawFlatten : BitPolyTime rawFlatten := by
  refine ⟨machine, 2 * Polynomial.X + 3, ?_⟩
  intro bits
  refine ⟨{ steps := runtime bits, evals_in_steps := ?_, steps_le_m := ?_ }⟩
  · change tick^[runtime bits] (some (initList tm (bits.map id))) =
      some (haltList tm ((rawFlatten bits).map id))
    simpa using run_total bits
  · simpa using runtime_le bits

theorem scanPayload_block (first : Bool) (payload tail : Binary) :
    scanPayload first (block payload ++ tail) =
      if first then ((payload ++ (scanPayload false tail).1), (scanPayload false tail).2)
      else (payload, tail) := by
  induction payload with
  | nil => cases first <;> simp [block, scanPayload]
  | cons b payload ih =>
      cases first <;> simp [block, scanPayload, ih]

theorem rawFlatten_pack (a b : Binary) : rawFlatten (block a ++ block b) = a ++ b := by
  unfold rawFlatten
  rw [scanPayload_block]
  have hb := scanPayload_block false b []
  simp only [List.append_nil, Bool.false_eq_true, ite_false] at hb
  simp only [ite_true, hb]

end AdditiveDichotomyRebuild.BinaryPairFlatten

namespace AdditiveDichotomyRebuild.ComputationalBitModel

/-- Actual finite-machine concatenation, obtained by framing both computed
outputs and running the explicitly bounded finite flattening machine. -/
theorem BitPolyTime.append {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun bits => f bits ++ g bits) := by
  have h := BinaryPairFlatten.bitPolyTime_rawFlatten.comp (hf.pair hg)
  simpa only [Function.comp_def, binaryCodec, BinaryPairFlatten.rawFlatten_pack] using h

end AdditiveDichotomyRebuild.ComputationalBitModel
