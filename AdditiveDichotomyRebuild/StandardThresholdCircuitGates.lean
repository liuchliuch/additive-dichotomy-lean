import AdditiveDichotomyRebuild.StandardQuantumToffoli
import AdditiveDichotomyRebuild.NativeFreshAncillaComposition

/-! Exact basis actions for the reversible threshold circuit. -/
namespace AdditiveDichotomyRebuild.StandardThresholdCircuitGates

open GateSemantics StandardQuantumGateLibrary StandardQuantumToffoli
open NativeFreshAncillaComposition

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem basisMap_one_apply {α : Type} [DecidableEq α] (f : α → α) (y x : α) :
    basisMap f (fun _ => 1) y x = if y = f x then 1 else 0 := rfl

theorem basisMap_one_id {α : Type} [DecidableEq α] :
    basisMap (id : α → α) (fun _ => 1) = 1 := by
  ext y x
  simp [basisMap, Matrix.one_apply]

theorem basisMap_one_mul {α : Type} [Fintype α] [DecidableEq α] (f g : α → α) :
    basisMap g (fun _ => 1) * basisMap f (fun _ => 1) =
      basisMap (g ∘ f) (fun _ => 1) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · simp [basisMap]
  · intro z _ hz
    simp [basisMap, hz]
  · simp

def triplePlacement {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Placement 3 n where
  toFun := ![i, j, k]
  inj' := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all

@[simp] theorem triplePlacement_zero {n : ℕ} (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    triplePlacement i j k hij hik hjk 0 = i := rfl

@[simp] theorem triplePlacement_one {n : ℕ} (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    triplePlacement i j k hij hik hjk 1 = j := rfl

@[simp] theorem triplePlacement_two {n : ℕ} (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    triplePlacement i j k hij hik hjk 2 = k := rfl

def toffoliAtAction {n : ℕ} (i j k : Fin n) (x : Bits n) : Bits n :=
  Function.update x k (if x i = 1 ∧ x j = 1 then flipBit (x k) else x k)

@[simp] theorem toffoliAtAction_target {n : ℕ} (i j k : Fin n) (x : Bits n) :
    toffoliAtAction i j k x k = (if x i = 1 ∧ x j = 1 then flipBit (x k) else x k) := by
  simp [toffoliAtAction]

theorem toffoliAtAction_other {n : ℕ} (i j k a : Fin n) (ha : a ≠ k) (x : Bits n) :
    toffoliAtAction i j k x a = x a := by simp [toffoliAtAction, ha]

def toffoliAt {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Circuit standardLibrary n :=
  transportCircuit (triplePlacement i j k hij hik hjk) toffoliWord

theorem evaluate_toffoliAt {n : ℕ} (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    evaluate (toffoliAt i j k hij hik hjk) = basisMap (toffoliAtAction i j k) (fun _ => 1) := by
  classical
  let e := triplePlacement i j k hij hik hjk
  change evaluate (transportCircuit e toffoliWord) = _
  rw [evaluate_transportCircuit]
  ext y x
  have hkeep : AgreeOff e (toffoliAtAction i j k x) x := by
    intro a ha
    exact toffoliAtAction_other i j k a (fun h => ha ⟨2, by simpa [e] using h.symm⟩) x
  have hlocal : restrict e (toffoliAtAction i j k x) = toffoliAction (restrict e x) := by
    funext a
    by_cases hc : x i = 1 ∧ x j = 1
    · fin_cases a <;> simp [e, restrict, toffoliAction, toffoliAtAction, flipWire, hc, hik, hjk]
    · fin_cases a <;> simp [e, restrict, toffoliAction, toffoliAtAction, hc, hik, hjk]
  have h := eq_iff_restrict_eq_and_agreeOff e y (toffoliAtAction i j k x)
  rw [hlocal] at h
  have he : y = toffoliAtAction i j k x ↔
      restrict e y = toffoliAction (restrict e x) ∧ AgreeOff e y x := by
    refine h.trans (and_congr_right fun _ => ⟨fun h' => h'.trans hkeep, fun h' => h'.trans hkeep.symm⟩)
  simp only [place, evaluate_toffoliWord_apply, basisMap_one_apply, he, ite_and]
  by_cases h₁ : AgreeOff e y x <;>
    by_cases h₂ : restrict e y = toffoliAction (restrict e x) <;> simp [h₁, h₂]

end
end AdditiveDichotomyRebuild.StandardThresholdCircuitGates
