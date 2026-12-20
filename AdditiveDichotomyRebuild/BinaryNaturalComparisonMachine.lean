import AdditiveDichotomyRebuild.BinaryNaturalAddition

/-!
# A finite linear-time binary comparator

The stream alternates little-endian bits of two operands. Equal bits retain
the comparison of lower positions; unequal bits replace it because the new
position is more significant. Zero padding therefore implements the usual
length/high-bit lexicographic comparison without a second scan.

The single-stack TM2 has one control label, Boolean stack alphabet, and only a
Boolean comparison flag and two optional Boolean registers. It returns exactly
one Boolean bit and restores its finite registers. Every input, including an
odd final bit, has an exact operational trace and a linear step bound.
-/
namespace AdditiveDichotomyRebuild.BinaryNaturalComparison

open ComputationalBitModel BinaryAdditionMachine Turing TM2 TM2.Stmt
set_option backward.isDefEq.respectTransparency false

def updateComparison (previous a b : Bool) : Bool := if a = b then previous else b

@[simp] theorem update_equal (previous a : Bool) : updateComparison previous a a = previous := by
  simp [updateComparison]

@[simp] theorem update_less (previous : Bool) : updateComparison previous false true = true := rfl
@[simp] theorem update_greater (previous : Bool) : updateComparison previous true false = false := rfl

def scan (previous : Bool) : Binary → Bool
  | [] => previous
  | [a] => updateComparison previous a false
  | a :: b :: rest => scan (updateComparison previous a b) rest

/-- The incoming flag resolves exactly the equality case of the higher
positions; strict inequality there overrides every lower-position flag. -/
theorem scan_spec (bits : Binary) (previous : Bool) :
    scan previous bits = true ↔
      leftValue bits < rightValue bits ∨
        (leftValue bits = rightValue bits ∧ previous = true) := by
  induction bits using List.twoStepInduction generalizing previous with
  | nil => simp [scan, leftValue, rightValue]
  | singleton a => cases a <;> cases previous <;> decide
  | cons_cons a b rest ih _ =>
      rw [scan, ih]
      cases a <;> cases b <;> cases previous <;>
        simp [updateComparison, leftValue, rightValue, bitValue] <;> omega

theorem scan_le (bits : Binary) :
    scan true bits = true ↔ leftValue bits ≤ rightValue bits := by
  rw [scan_spec]
  simp only [and_true]
  omega

def rawOutput (bits : Binary) : Binary := [scan true bits]

abbrev Register := Bool × Option Bool × Option Bool
def reg (previous : Bool) : Register := (previous, none, none)
abbrev Statement := TM2.Stmt (fun _ : Unit => Bool) Unit Register

def program (_ : Unit) : Statement :=
  pop () (fun s a => (s.1, a, none))
    (branch (fun s => s.2.1.isSome)
      (pop () (fun s b => (s.1, s.2.1, b))
        (load (fun s => reg (updateComparison s.1 (s.2.1.getD false) (s.2.2.getD false)))
          (goto (fun _ => ()))))
      (push () Prod.fst (load (fun _ => reg true) halt)))

def tm : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Register
  initialState := reg true
  m := program

def machine : BitMachine where
  machine := { tm := tm, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool }
  finiteAlphabet _ := inferInstanceAs (Finite Bool)

def cfg (label : Option Unit) (previous : Bool) (bits : Binary) : tm.Cfg :=
  ⟨label, reg previous, fun _ => bits⟩

def tick (c : Option tm.Cfg) : Option tm.Cfg := c.bind tm.step

@[simp] theorem update_tape (xs ys : Binary) :
    Function.update (fun _ : Unit => xs) () ys = fun _ => ys := by
  funext u
  cases u
  rfl

@[simp] theorem tick_pair (previous a b : Bool) (bits : Binary) :
    tick (some (cfg (some ()) previous (a :: b :: bits))) =
      some (cfg (some ()) (updateComparison previous a b) bits) := by
  change some (TM2.stepAux (program ()) (reg previous) (fun _ => a :: b :: bits)) = _
  simp [program, reg, TM2.stepAux, cfg]
  rfl

@[simp] theorem tick_singleton (previous a : Bool) :
    tick (some (cfg (some ()) previous [a])) =
      some (cfg (some ()) (updateComparison previous a false) []) := by
  change some (TM2.stepAux (program ()) (reg previous) (fun _ => [a])) = _
  simp [program, reg, TM2.stepAux, cfg]
  rfl

@[simp] theorem tick_nil (previous : Bool) :
    tick (some (cfg (some ()) previous [])) = some (cfg none true [previous]) := by
  change some (TM2.stepAux (program ()) (reg previous) (fun _ => [])) = _
  simp [program, reg, TM2.stepAux, cfg]
  rfl

theorem scan_run (bits : Binary) (previous : Bool) :
    tick^[addSteps bits] (some (cfg (some ()) previous bits)) =
      some (cfg none true [scan previous bits]) := by
  induction bits using List.twoStepInduction generalizing previous with
  | nil => simp [addSteps, scan]
  | singleton a =>
      rw [addSteps, show 2 = 1 + 1 by rfl, Function.iterate_succ_apply, tick_singleton]
      simp [scan]
  | cons_cons a b rest ih _ =>
      rw [addSteps, Function.iterate_succ_apply, tick_pair, ih]
      rfl

@[simp] theorem init_eq (bits : Binary) : initList tm bits = cfg (some ()) true bits := by
  unfold initList cfg
  congr 1

@[simp] theorem halt_eq (bits : Binary) : haltList tm bits = cfg none true bits := by
  unfold haltList cfg
  congr 1

def outputsWithin (bits : Binary) : machine.OutputsWithin bits (rawOutput bits) (bits.length + 1) where
  steps := addSteps bits
  evals_in_steps := by
    change tick^[addSteps bits] (some (initList tm (bits.map id))) =
      some (haltList tm ((rawOutput bits).map id))
    simp only [List.map_id_fun]
    dsimp only [id]
    rw [init_eq, halt_eq]
    exact scan_run bits true
  steps_le_m := addSteps_le bits

theorem bitPolyTime_rawOutput : BitPolyTime rawOutput := by
  refine ⟨machine, Polynomial.X + 1, ?_⟩
  intro bits
  simpa using (show Nonempty (machine.OutputsWithin bits (rawOutput bits)
    (bits.length + 1)) from ⟨outputsWithin bits⟩)

end AdditiveDichotomyRebuild.BinaryNaturalComparison
