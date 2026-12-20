import AdditiveDichotomyRebuild.ProductSimulationError
import AdditiveDichotomyRebuild.BinaryProductGateUpdateNumerators

/-! Error bounds for the literal native-gate numerator update and its
chronological fold. Every occupied output uses the old input at the inverse
native permutation; every unoccupied wire is retained exactly. -/
namespace AdditiveDichotomyRebuild.ProductSimulationError

open GateSemantics BinaryUnaryFixedPrecisionUpdate BinaryAlgebraicUnaryUpdate
open ProductStateCircuitPropagation BinaryProductGateUpdate
noncomputable section
set_option maxHeartbeats 1000000

def StateError {n : ℕ} (s : TrackedState n) (v : Fin n → VectorData) (m : ℕ) (E : ℝ) : Prop :=
  ∀ j, ‖vectorValue (v j) (m+2) - unaryHilbert (s.unary j)‖ ≤ E

theorem step_state_error (G : GateLibrary) (hG : SatisfiesProductCondition G) {n : ℕ}
    (s : TrackedState n) (v : Fin n → VectorData) (a : GateApplication G n) (m : ℕ) (E : ℝ)
    (hs : s.Normalized) (hsmall : E ≤ 1) (he : StateError s v m E) :
    StateError (step G hG s a) (numeratorStep G hG a m v) m (E + 12 * delta m) := by
  intro j
  by_cases hj : j ∈ Set.range a.placement
  · obtain ⟨i, rfl⟩ := hj
    rw [numeratorStep_port, step_unary_port]
    let input := a.placement ((gateData G hG a.gate).permutation.symm i)
    have hi := he input
    have hu : ‖unaryHilbert (s.unary input)‖ ≤ 1 := (unaryHilbert_norm _ (hs.2 input)).le
    have hn : ‖vectorValue (v input) (m+2)‖ ≤ 2 := by
      have h := norm_le_one_add_error _ _ hu hi
      linarith
    have h := updatedNumerators_comparison ((gateData G hG a.gate).frames i)
      ((gateData G hG a.gate).frames_algebraic i) m (v input) (unaryHilbert (s.unary input))
    change ‖vectorValue (updatedNumerators ((gateData G hG a.gate).frames i)
      ((gateData G hG a.gate).frames_algebraic i) m (v input)) (m+2) -
      Matrix.toEuclideanLin ((gateData G hG a.gate).frames i).matrix (unaryHilbert (s.unary input))‖ ≤ _
    have hm := mul_le_mul_of_nonneg_left (show ‖vectorValue (v input) (m+2)‖ + 1 ≤ 3 by linarith)
      (show 0 ≤ 4 * delta m by have := delta_pos m; positivity)
    linarith
  · rw [numeratorStep_off G hG a m v j hj, step_unary_off G hG s a j hj]
    have hd := delta_pos m
    linarith [he j]

def propagateNumerators (G : GateLibrary) (hG : SatisfiesProductCondition G) {n : ℕ}
    (m : ℕ) (c : Circuit G n) (v : Fin n → VectorData) : Fin n → VectorData :=
  c.foldl (fun v a => numeratorStep G hG a m v) v

theorem propagate_error_from (G : GateLibrary) (hG : SatisfiesProductCondition G) {n : ℕ}
    (m : ℕ) (c : Circuit G n) (s : TrackedState n) (v : Fin n → VectorData) (t : ℕ)
    (hs : s.Normalized) (hbudget : 12 * ((t + c.length : ℕ) : ℝ) * delta m ≤ 1)
    (he : StateError s v m (12 * (t : ℝ) * delta m)) :
    StateError (propagate G hG c s) (propagateNumerators G hG m c v) m
      (12 * ((t + c.length : ℕ) : ℝ) * delta m) := by
  induction c generalizing s v t with
  | nil => simpa only [propagate_nil, propagateNumerators, List.foldl_nil, List.length_nil, Nat.add_zero] using he
  | cons a c ih =>
      have hsmall : 12 * (t : ℝ) * delta m ≤ 1 := by
        have ht : (t : ℝ) ≤ ((t + (a :: c).length : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right t (a :: c).length
        nlinarith [delta_pos m]
      have hstep := step_state_error G hG s v a m _ hs hsmall he
      have hnext : 12 * (t : ℝ) * delta m + 12 * delta m =
          12 * ((t+1 : ℕ) : ℝ) * delta m := by push_cast; ring
      rw [hnext] at hstep
      have hlength : t + 1 + c.length = t + (a :: c).length := by simp; omega
      have hb : 12 * ((t + 1 + c.length : ℕ) : ℝ) * delta m ≤ 1 := by
        rw [hlength]
        exact hbudget
      have hout := ih (step G hG s a) (numeratorStep G hG a m v) (t+1)
        (step_normalized G hG s a hs) hb hstep
      simpa only [propagate_cons, propagateNumerators, List.foldl_cons, hlength] using hout

theorem propagate_error (G : GateLibrary) (hG : SatisfiesProductCondition G) {n : ℕ}
    (m : ℕ) (c : Circuit G n) (s : TrackedState n) (v : Fin n → VectorData)
    (hs : s.Normalized) (hbudget : 12 * (c.length : ℝ) * delta m ≤ 1)
    (he : ∀ j, vectorValue (v j) (m+2) = unaryHilbert (s.unary j)) :
    StateError (propagate G hG c s) (propagateNumerators G hG m c v) m
      (12 * (c.length : ℝ) * delta m) := by
  have hstart : StateError s v m (12 * (0 : ℝ) * delta m) := by
    intro j
    simp only [he j, sub_self, norm_zero, mul_zero, zero_mul, le_refl]
  simpa only [Nat.zero_add, Nat.cast_zero] using
    propagate_error_from G hG m c s v 0 hs (by simpa using hbudget)
      (by simpa only [Nat.cast_zero] using hstart)

/-- Physical input length may replace the actual gate count in every bound. -/
theorem simulate_error_budget (G : GateLibrary) (hG : SatisfiesProductCondition G) {n : ℕ}
    (m K : ℕ) (c : Circuit G n) (x : Bits n) (v : Fin n → VectorData)
    (hcount : c.length ≤ K) (hbudget : 12 * (K : ℝ) * delta m ≤ 1)
    (he : ∀ j, vectorValue (v j) (m+2) = unaryHilbert ((basisInput x).unary j)) :
    ∀ j, ‖vectorValue (propagateNumerators G hG m c v j) (m+2) -
      unaryHilbert ((simulate G hG c x).unary j)‖ ≤ 12 * (K : ℝ) * delta m ∧
      ‖vectorValue (propagateNumerators G hG m c v j) (m+2)‖ ≤ 1 + 12 * (K : ℝ) * delta m ∧
      ‖vectorValue (propagateNumerators G hG m c v j) (m+2)‖ ≤ 2 := by
  have hcount' : (c.length : ℝ) ≤ K := by exact_mod_cast hcount
  have hle : 12 * (c.length : ℝ) * delta m ≤ 12 * (K : ℝ) * delta m := by
    nlinarith [delta_pos m]
  have h := propagate_error G hG m c (basisInput x) v (basisInput_normalized x)
    (hle.trans hbudget) he
  intro j
  have hj := (h j).trans hle
  have hu := (unaryHilbert_norm ((simulate G hG c x).unary j) ((simulate_normalized G hG c x).2 j)).le
  have hn := norm_le_one_add_error _ _ hu hj
  exact ⟨hj, hn, by linarith⟩

theorem simulate_selected_coordinate_error (G : GateLibrary) (hG : SatisfiesProductCondition G) {n : ℕ}
    (m K : ℕ) (c : Circuit G n) (x y : Bits n) (v : Fin n → VectorData)
    (hcount : c.length ≤ K) (hbudget : 12 * (K : ℝ) * delta m ≤ 1)
    (he : ∀ j, vectorValue (v j) (m+2) = unaryHilbert ((basisInput x).unary j)) :
    ∀ j, ‖vectorValue (propagateNumerators G hG m c v j) (m+2) (y j) -
      (simulate G hG c x).unary j (y j)‖ ≤ 12 * (K : ℝ) * delta m ∧
      ‖(simulate G hG c x).unary j (y j)‖ ≤ 1 := by
  intro j
  have h := simulate_error_budget G hG m K c x v hcount hbudget he j
  exact ⟨selected_coordinate_error _ _ (y j) h.1,
    selected_coordinate_norm _ (y j)
      (unaryHilbert_norm _ ((simulate_normalized G hG c x).2 j)).le⟩

end
end AdditiveDichotomyRebuild.ProductSimulationError
