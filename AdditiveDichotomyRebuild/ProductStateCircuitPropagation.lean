import AdditiveDichotomyRebuild.ProductStateCircuitPropagationCoordinates

/-! Exact local simulation of product-preserving native circuits.
The fixed algebraic unary factors are selected internally from the original
semantic library condition. A chronological fold updates only unary states
and a global phase; its vector equals the literal circuit matrix action. -/
namespace AdditiveDichotomyRebuild.ProductStateCircuitPropagation

open GateSemantics PortTensorFactorization ProjectiveTower
open LocalAdjointProductRigidity ProductPreserverAlgebraicFactors
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Fixed per-native-gate data, with its decomposition proved from the source predicate. -/
structure GateData (G : GateLibrary) (g : Fin G.size) where
  permutation : Equiv.Perm (Fin (G.arity g))
  frames : Fin (G.arity g) → UnaryFrame
  phase : ℂ
  phase_norm : ‖phase‖ = 1
  phase_algebraic : IsAlgebraic ℚ phase
  frames_algebraic : ∀ i b e, IsAlgebraic ℚ ((frames i).matrix b e)
  decomposition : G.matrix g = phase •
    (tensorFactors (fun i => (frames i).matrix) * physicalPermutation permutation)

/-- The fixed library supplies this data internally; circuit inputs supply no factors. -/
def gateData (G : GateLibrary) (hG : SatisfiesProductCondition G)
    (g : Fin G.size) : GateData G g := Classical.choice (by
  obtain ⟨σ,V,c,hc,hca,hVa,he⟩ := native_algebraic_product_decomposition G hG g
  exact ⟨⟨σ,V,c,hc,hca,hVa,he⟩⟩)

/-- The tracked representation contains exactly n unary states and one global phase. -/
structure TrackedState (n : ℕ) where
  phase : ℂ
  unary : Fin n → UnaryState

/-- Literal complete-register vector represented by the tracked data. -/
def TrackedState.vector {n : ℕ} (s : TrackedState n) : State n :=
  s.phase • tensorState s.unary

def TrackedState.Normalized {n : ℕ} (s : TrackedState n) : Prop :=
  ‖s.phase‖ = 1 ∧ ∀ i, UnaryNormalized (s.unary i)

def TrackedState.Algebraic {n : ℕ} (s : TrackedState n) : Prop :=
  IsAlgebraic ℚ s.phase ∧ ∀ i b, IsAlgebraic ℚ (s.unary i b)

/-- At output port i, apply Vᵢ to the old unary state at input port σ⁻¹(i).
Off-wires are left exactly unchanged, regardless of the placement order. -/
def step (G : GateLibrary) (hG : SatisfiesProductCondition G) {n : ℕ}
    (s : TrackedState n) (a : GateApplication G n) : TrackedState n :=
  let d := gateData G hG a.gate
  ⟨s.phase * d.phase,
    replaceUnary a.placement s.unary
      (fun i => (d.frames i).matrix.mulVec (s.unary (a.placement (d.permutation.symm i))))⟩

@[simp] theorem step_unary_port (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (s : TrackedState n) (a : GateApplication G n) (i : Fin (G.arity a.gate)) :
    (step G hG s a).unary (a.placement i) =
      ((gateData G hG a.gate).frames i).matrix.mulVec
        (s.unary (a.placement ((gateData G hG a.gate).permutation.symm i))) :=
  replaceUnary_port _ _ _ i

@[simp] theorem step_unary_off (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (s : TrackedState n) (a : GateApplication G n) (j : Fin n)
    (hj : j ∉ Set.range a.placement) : (step G hG s a).unary j = s.unary j :=
  replaceUnary_off _ _ _ j hj

/-- A single actual native application has precisely the tracked-state semantics. -/
theorem step_vector (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (s : TrackedState n) (a : GateApplication G n) :
    applyMatrix a.matrix s.vector = (step G hG s a).vector := by
  let d := gateData G hG a.gate
  change applyMatrix (place a.placement (G.matrix a.gate))
    (fun x => s.phase * tensorState s.unary x) = _
  rw [applyMatrix_phase,d.decomposition,applyMatrix_place_decomposition]
  funext y
  simp only [TrackedState.vector,step,Pi.smul_apply,smul_eq_mul,mul_assoc,d]

/-- Normalization is derived from the actual unary unitaries. -/
theorem step_normalized (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (s : TrackedState n) (a : GateApplication G n)
    (hs : s.Normalized) : (step G hG s a).Normalized := by
  classical
  constructor
  · exact (norm_mul _ _).trans (by rw [hs.1,(gateData G hG a.gate).phase_norm,mul_one])
  · intro j
    by_cases hj : j ∈ Set.range a.placement
    · obtain ⟨i,rfl⟩ := hj
      rw [step_unary_port]
      exact (unitary_mulVec_norm_sq ((gateData G hG a.gate).frames i).unitary _).trans
        (hs.2 _)
    · rw [step_unary_off G hG s a j hj]
      exact hs.2 j

/-- The chosen fixed algebraic gate data keeps every tracked coordinate algebraic. -/
theorem step_algebraic (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (s : TrackedState n) (a : GateApplication G n)
    (hs : s.Algebraic) : (step G hG s a).Algebraic := by
  classical
  constructor
  · exact hs.1.mul (gateData G hG a.gate).phase_algebraic
  · intro j b
    by_cases hj : j ∈ Set.range a.placement
    · obtain ⟨i,rfl⟩ := hj
      rw [step_unary_port]
      change IsAlgebraic ℚ (∑ e : Bit,
        ((gateData G hG a.gate).frames i).matrix b e *
          s.unary (a.placement ((gateData G hG a.gate).permutation.symm i)) e)
      exact CollectiveConservation.algebraic_finset_sum Finset.univ _
        (fun e _ => ((gateData G hG a.gate).frames_algebraic i b e).mul (hs.2 _ _))
    · rw [step_unary_off G hG s a j hj]
      exact hs.2 j b

/-- The circuit list is chronological, so this is the actual left fold of local updates. -/
def propagate (G : GateLibrary) (hG : SatisfiesProductCondition G) {n : ℕ}
    (c : Circuit G n) (s : TrackedState n) : TrackedState n :=
  c.foldl (step G hG) s

@[simp] theorem propagate_nil (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (s : TrackedState n) : propagate G hG [] s = s := rfl

@[simp] theorem propagate_cons (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (a : GateApplication G n) (c : Circuit G n) (s : TrackedState n) :
    propagate G hG (a :: c) s = propagate G hG c (step G hG s a) := rfl

/-- Exact agreement between the whole fold and the actual circuit matrix. -/
theorem propagate_vector (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (c : Circuit G n) (s : TrackedState n) :
    applyMatrix (evaluate c) s.vector = (propagate G hG c s).vector := by
  induction c generalizing s with
  | nil => simp
  | cons a c ih =>
    rw [evaluate_cons,applyMatrix_mul,step_vector,propagate_cons,ih]

theorem propagate_normalized (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (c : Circuit G n) (s : TrackedState n) (hs : s.Normalized) :
    (propagate G hG c s).Normalized := by
  induction c generalizing s with
  | nil => exact hs
  | cons a c ih => exact ih _ (step_normalized G hG s a hs)

theorem propagate_algebraic (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (c : Circuit G n) (s : TrackedState n) (hs : s.Algebraic) :
    (propagate G hG c s).Algebraic := by
  induction c generalizing s with
  | nil => exact hs
  | cons a c ih => exact ih _ (step_algebraic G hG s a hs)

/-- Complete computational input, with no omitted or postselected endpoints. -/
def basisInput {n : ℕ} (x : Bits n) : TrackedState n :=
  ⟨1,fun i b => if b = x i then 1 else 0⟩

@[simp] theorem basisInput_vector {n : ℕ} (x : Bits n) :
    (basisInput x).vector = ProductPreserverDecomposition.basisState x := by
  rw [ProductPreserverDecomposition.basisState_tensor]
  exact one_smul ℂ _

theorem basisInput_normalized {n : ℕ} (x : Bits n) : (basisInput x).Normalized := by
  classical
  constructor
  · exact norm_one
  · intro i
    change (∑ b : Bit, ‖if b = x i then (1:ℂ) else 0‖ ^ 2) = 1
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (x i) with hx | hx <;> simp [hx]

theorem basisInput_algebraic {n : ℕ} (x : Bits n) : (basisInput x).Algebraic := by
  classical
  constructor
  · exact isAlgebraic_one
  · intro i b
    change IsAlgebraic ℚ (if b = x i then (1:ℂ) else 0)
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

/-- Final tracked data for the given complete input string. -/
def simulate (G : GateLibrary) (hG : SatisfiesProductCondition G) {n : ℕ}
    (c : Circuit G n) (x : Bits n) : TrackedState n :=
  propagate G hG c (basisInput x)

/-- Exact full-vector simulation from a computational basis ket. -/
theorem simulate_vector (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (c : Circuit G n) (x : Bits n) :
    applyMatrix (evaluate c) (ProductPreserverDecomposition.basisState x) =
      (simulate G hG c x).phase • tensorState (simulate G hG c x).unary := by
  have h := propagate_vector G hG c (basisInput x)
  rw [basisInput_vector] at h
  exact h

/-- The selected complete-endpoint amplitude is a phase times n unary overlaps. -/
theorem amplitude_product (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (c : Circuit G n) (x y : Bits n) :
    amplitude c x y = (simulate G hG c x).phase *
      ∏ i : Fin n, (simulate G hG c x).unary i (y i) := by
  have h := congrFun (simulate_vector G hG c x) y
  simpa only [ProductPreserverDecomposition.applyMatrix_basisState,
    Pi.smul_apply,smul_eq_mul,tensorState,amplitude] using h

theorem simulate_normalized (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (c : Circuit G n) (x : Bits n) : (simulate G hG c x).Normalized :=
  propagate_normalized G hG c _ (basisInput_normalized x)

theorem simulate_algebraic (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (c : Circuit G n) (x : Bits n) : (simulate G hG c x).Algebraic :=
  propagate_algebraic G hG c _ (basisInput_algebraic x)

/-- Unit global phase cancels exactly from the endpoint modulus. -/
theorem modulus_product (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (c : Circuit G n) (x y : Bits n) :
    modulus c x y = ∏ i : Fin n, ‖(simulate G hG c x).unary i (y i)‖ := by
  rw [modulus,amplitude_product,norm_mul,(simulate_normalized G hG c x).1,one_mul]
  exact norm_prod _ _

/-- Complete-endpoint probability is the product of the unary probabilities. -/
theorem probability_product (G : GateLibrary) (hG : SatisfiesProductCondition G)
    {n : ℕ} (c : Circuit G n) (x y : Bits n) :
    probability c x y = ∏ i : Fin n, ‖(simulate G hG c x).unary i (y i)‖ ^ 2 := by
  rw [probability,modulus_product,Finset.prod_pow]

end
end AdditiveDichotomyRebuild.ProductStateCircuitPropagation
