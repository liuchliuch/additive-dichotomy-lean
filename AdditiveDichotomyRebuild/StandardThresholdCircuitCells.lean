import AdditiveDichotomyRebuild.StandardThresholdCircuitGates

/-! Each reversible cell computes a selected bit into a fresh target by
XOR. The cell applies literal positive standard gates. This enables a
threshold table without a reversible arithmetic library. -/
namespace AdditiveDichotomyRebuild.StandardThresholdCircuit
open GateSemantics StandardQuantumGateLibrary StandardQuantumToffoli
open StandardThresholdCircuitGates
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

structure Operation (n : ℕ) where
  circuit : Circuit standardLibrary n
  action : Bits n → Bits n
  evaluate_eq : evaluate circuit = basisMap action (fun _ => 1)

namespace Operation
def empty (n : ℕ) : Operation n :=
  ⟨[], id, by simp only [evaluate_nil, basisMap_one_id]⟩

def seq {n : ℕ} (a b : Operation n) : Operation n :=
  ⟨a.circuit ++ b.circuit, b.action ∘ a.action, by
    rw [evaluate_append, a.evaluate_eq, b.evaluate_eq, basisMap_one_mul]⟩

def sequence {n : ℕ} : List (Operation n) → Operation n
  | [] => empty n
  | a :: as => seq a (sequence as)

def x {n : ℕ} (i : Fin n) : Operation n :=
  ⟨xWord i, flipWire i, evaluate_xWord i⟩

def cnot {n : ℕ} (i j : Fin n) (h : i ≠ j) : Operation n :=
  ⟨[cnotApplication i j h], cnotAction i j, by
    rw [evaluate_singleton, cnotApplication_matrix]
    rfl⟩

def toffoli {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Operation n :=
  ⟨toffoliAt i j k hij hik hjk, toffoliAtAction i j k, evaluate_toffoliAt i j k hij hik hjk⟩

@[simp] theorem seq_action {n : ℕ} (a b : Operation n) (s : Bits n) :
    (seq a b).action s = b.action (a.action s) := rfl
@[simp] theorem seq_circuit {n : ℕ} (a b : Operation n) :
    (seq a b).circuit = a.circuit ++ b.circuit := rfl
@[simp] theorem empty_action {n : ℕ} (s : Bits n) : (empty n).action s = s := rfl
@[simp] theorem sequence_nil_circuit (n : ℕ) :
    (sequence ([] : List (Operation n))).circuit = [] := rfl
@[simp] theorem sequence_cons_circuit {n : ℕ} (a : Operation n) (as : List (Operation n)) :
    (sequence (a::as)).circuit = a.circuit ++ (sequence as).circuit := rfl
@[simp] theorem sequence_cons_action {n : ℕ} (a : Operation n) (as : List (Operation n)) (s : Bits n) :
    (sequence (a::as)).action s = (sequence as).action (a.action s) := rfl

theorem sequence_circuit_eq_flatMap {n : ℕ} (as : List (Operation n)) :
    (sequence as).circuit = as.flatMap (fun a => a.circuit) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [sequence_cons_circuit, List.flatMap_cons, ih]
end Operation

def mux {n : ℕ} (control ifOne ifZero target : Fin n)
    (hco : control ≠ ifOne) (hcz : control ≠ ifZero) (hct : control ≠ target)
    (hot : ifOne ≠ target) (hzt : ifZero ≠ target) : Operation n :=
  Operation.seq (Operation.toffoli control ifOne target hco hct hot)
    (Operation.seq (Operation.x control)
      (Operation.seq (Operation.toffoli control ifZero target hcz hct hzt) (Operation.x control)))

theorem mux_action {n : ℕ} (control ifOne ifZero target : Fin n)
    (hco : control ≠ ifOne) (hcz : control ≠ ifZero) (hct : control ≠ target)
    (hot : ifOne ≠ target) (hzt : ifZero ≠ target) (x : Bits n) :
    (mux control ifOne ifZero target hco hcz hct hot hzt).action x =
      Function.update x target (xorBit (if x control = 1 then x ifOne else x ifZero) (x target)) := by
  change flipWire control (toffoliAtAction control ifZero target
    (flipWire control (toffoliAtAction control ifOne target x))) = _
  funext w
  by_cases hwt : w = target
  · subst w
    simp only [flipWire, toffoliAtAction, Function.update_self,
      Function.update_of_ne hct, Function.update_of_ne hct.symm,
      Function.update_of_ne hzt, Function.update_of_ne hcz.symm]
    generalize x control = a, x ifOne = b, x ifZero = c, x target = d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl
  · by_cases hwc : w = control
    · subst w
      simp only [flipWire, toffoliAtAction, Function.update_self, Function.update_of_ne hct,
        flipBit_flipBit]
    · simp only [flipWire, toffoliAtAction, Function.update_of_ne hwc, Function.update_of_ne hwt]

def bitOf (p : Prop) [Decidable p] : Bit := if p then 1 else 0

theorem bitOf_zero (b : Bit) : b = bitOf (b = 1) := by fin_cases b <;> rfl
@[simp] theorem bitOf_eq_one (p : Prop) [Decidable p] : bitOf p = 1 ↔ p := by
  by_cases h : p <;> simp [bitOf, h]

theorem xorBit_zero (b : Bit) : xorBit b 0 = b := by fin_cases b <;> rfl
theorem bit_ne_one_eq_zero {b : Bit} (h : b ≠ 1) : b = 0 := by
  fin_cases b <;> simp_all

end
end AdditiveDichotomyRebuild.StandardThresholdCircuit
