import AdditiveDichotomyRebuild.CliffordCircuitEstimator

/-! Exact local signed Pauli actions on the original ordered placements.
The finite tables are obtained from the native Clifford predicate. The
spectator Pauli factors are preserved literally, including at arity zero. -/
namespace AdditiveDichotomyRebuild.FiniteLocalPauliCircuitSemantics

open GateSemantics PauliNormalForm PauliSamplingCoordinates
open MonomialCircuitEstimator TensorMonomialReflection TensorFrameReflection
open CliffordCircuitEstimator
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def restrictLabel {k n : ℕ} (p : Placement k n) (v : Label n) : Label k := v ∘ p

def labelPlacementEquiv {k n : ℕ} (p : Placement k n) :
    Label n ≃ (Label k × (OffWire p → Fin 4)) where
  toFun v := (restrictLabel p v, fun w => v w.1)
  invFun uv w := Sum.elim uv.1 uv.2 ((placementWireEquiv p).symm w)
  left_inv := by
    intro v
    funext w
    have h := (placementWireEquiv p).apply_symm_apply w
    cases hs : (placementWireEquiv p).symm w with
    | inl i =>
        change Sum.elim (restrictLabel p v) (fun w : OffWire p => v w.1)
          ((placementWireEquiv p).symm w) = v w
        rw [hs]
        exact congrArg v ((congrArg (placementWireEquiv p) hs).symm.trans h)
    | inr j =>
        change Sum.elim (restrictLabel p v) (fun w : OffWire p => v w.1)
          ((placementWireEquiv p).symm w) = v w
        rw [hs]
        exact congrArg v ((congrArg (placementWireEquiv p) hs).symm.trans h)
  right_inv := by
    intro uv
    apply Prod.ext
    · funext i
      change Sum.elim uv.1 uv.2
        ((placementWireEquiv p).symm ((placementWireEquiv p) (Sum.inl i))) = uv.1 i
      rw [Equiv.symm_apply_apply]
      rfl
    · funext w
      change Sum.elim uv.1 uv.2
        ((placementWireEquiv p).symm ((placementWireEquiv p) (Sum.inr w))) = uv.2 w
      rw [Equiv.symm_apply_apply]
      rfl

def placedLabelPerm {k n : ℕ} (p : Placement k n) (π : Equiv.Perm (Label k)) :
    Equiv.Perm (Label n) :=
  (labelPlacementEquiv p).trans
    ((Equiv.prodCongr π (Equiv.refl _)).trans (labelPlacementEquiv p).symm)

@[simp] theorem restrict_placedLabelPerm {k n : ℕ} (p : Placement k n)
    (π : Equiv.Perm (Label k)) (v : Label n) :
    restrictLabel p (placedLabelPerm p π v) = π (restrictLabel p v) := by
  have h := congrArg Prod.fst ((labelPlacementEquiv p).apply_symm_apply
    (π (restrictLabel p v), fun w : OffWire p => v w.1))
  exact h

@[simp] theorem placedLabelPerm_on {k n : ℕ} (p : Placement k n)
    (π : Equiv.Perm (Label k)) (v : Label n) (i : Fin k) :
    placedLabelPerm p π v (p i) = π (restrictLabel p v) i :=
  congrFun (restrict_placedLabelPerm p π v) i

theorem placedLabelPerm_off {k n : ℕ} (p : Placement k n)
    (π : Equiv.Perm (Label k)) (v : Label n) (i : Fin n) (hi : i ∉ Set.range p) :
    placedLabelPerm p π v i = v i := by
  have h := congrArg Prod.snd ((labelPlacementEquiv p).apply_symm_apply
    (π (restrictLabel p v), fun w : OffWire p => v w.1))
  exact congrFun h ⟨i, hi⟩

def offPauli {k n : ℕ} (p : Placement k n) (v : Label n) :
    Matrix (OffWire p → Bit) (OffWire p → Bit) ℂ :=
  fun y x => ∏ w, unaryPauli (v w.1) (y w) (x w)

theorem pauli_placement_blocks {k n : ℕ} (p : Placement k n) (v : Label n) :
    pauli v = reindex (placementBitsEquiv p) (placementBitsEquiv p)
      (blockMatrix (pauli (restrictLabel p v)) (offPauli p v)) := by
  classical
  ext y x
  calc
    pauli v y x = ∏ s : Fin k ⊕ OffWire p,
        unaryPauli (v (placementWireEquiv p s))
          (y (placementWireEquiv p s)) (x (placementWireEquiv p s)) :=
      (prod_equiv (placementWireEquiv p)
        (fun w => unaryPauli (v w) (y w) (x w))).symm
    _ = _ := by rw [Fintype.prod_sum_type]; rfl

theorem offPauli_placedLabelPerm {k n : ℕ} (p : Placement k n)
    (π : Equiv.Perm (Label k)) (v : Label n) :
    offPauli p (placedLabelPerm p π v) = offPauli p v := by
  ext y x
  apply Finset.prod_congr rfl
  intro w _
  rw [placedLabelPerm_off p π v w.1 w.2]

theorem place_conjugate_pauli {k n : ℕ} (p : Placement k n)
    (U : QubitMatrix k) (v : Label n) :
    conjugate (place p U) (pauli v) =
      reindex (placementBitsEquiv p) (placementBitsEquiv p)
        (blockMatrix (conjugate U (pauli (restrictLabel p v))) (offPauli p v)) := by
  classical
  unfold conjugate
  rw [place_placement_blocks p U, pauli_placement_blocks p v,
    ← reindex_conjTranspose, blockMatrix_conjTranspose,
    ← reindex_mul, ← reindex_mul, ← blockMatrix_mul, ← blockMatrix_mul]
  simp only [one_mul, Matrix.conjTranspose_one, mul_one]

theorem place_signed_pauli_action {k n : ℕ} (p : Placement k n)
    (U : QubitMatrix k) (hU : IsCliffordUnitary U) (v : Label n) :
    conjugate (place p U) (pauli v) =
      signedPhase U hU (restrictLabel p v) •
        pauli (placedLabelPerm p (signedPermutation U hU) v) := by
  rw [place_conjugate_pauli, clifford_signed_pauli_action U hU (restrictLabel p v),
    pauli_placement_blocks p (placedLabelPerm p (signedPermutation U hU) v),
    restrict_placedLabelPerm, offPauli_placedLabelPerm]
  ext y x
  simp only [reindex, blockMatrix, Matrix.smul_apply, smul_eq_mul]
  ring

theorem signed_pauli_unique {n : ℕ} {p q : Label n} {c d : ℂ}
    (hc : c ≠ 0) (h : c • pauli p = d • pauli q) : p = q ∧ c = d := by
  have hn : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht := congrArg (fun A : QubitMatrix n => Matrix.trace (A * pauli p)) h
  simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
    pauli_trace_orthogonal, ite_true] at ht
  have hpq : p = q := by
    by_contra he
    rw [if_neg (Ne.symm he), mul_zero] at ht
    exact (mul_ne_zero hc hn) ht
  refine ⟨hpq, ?_⟩
  subst q
  simp only [ite_true] at ht
  exact mul_right_cancel₀ hn ht

def applicationPermutation {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (a : GateApplication G n) :
    Equiv.Perm (Label n) :=
  placedLabelPerm a.placement (signedPermutation (inFrame V (G.matrix a.gate)) (hG a.gate))

def applicationPhase {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (a : GateApplication G n) (v : Label n) : ℂ :=
  signedPhase (inFrame V (G.matrix a.gate)) (hG a.gate) (restrictLabel a.placement v)

theorem application_signed_pauli_action {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (a : GateApplication G n) (v : Label n) :
    conjugate (inFrame V a.matrix) (pauli v) =
      applicationPhase V hG a v • pauli (applicationPermutation V hG a v) := by
  change conjugate (inFrame V (place a.placement (G.matrix a.gate))) (pauli v) = _
  rw [inFrame_place]
  exact place_signed_pauli_action _ _ (hG a.gate) v

theorem applicationPhase_cases {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (a : GateApplication G n) (v : Label n) :
    applicationPhase V hG a v = 1 ∨ applicationPhase V hG a v = -1 := by
  rcases imageSign_cases (inFrame V (G.matrix a.gate)) (hG a.gate)
    (restrictLabel a.placement v) with h | h
  · left; simp [applicationPhase, signedPhase, h]
  · right; simp [applicationPhase, signedPhase, h]

def localCircuitPermutation {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} : Circuit G n → Equiv.Perm (Label n)
  | [] => Equiv.refl _
  | a :: c => (applicationPermutation V hG a).trans (localCircuitPermutation V hG c)

def localCircuitPhase {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} : Circuit G n → Label n → ℂ
  | [], _ => 1
  | a :: c, v => localCircuitPhase V hG c (applicationPermutation V hG a v) *
      applicationPhase V hG a v

theorem conjugate_product {n : ℕ} (U W A : QubitMatrix n) :
    conjugate (U * W) A = conjugate U (conjugate W A) := by
  simp only [conjugate, Matrix.conjTranspose_mul, mul_assoc]

theorem localCircuit_signed_pauli_action {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (v : Label n) :
    conjugate (inFrame V (evaluate c)) (pauli v) =
      localCircuitPhase V hG c v • pauli (localCircuitPermutation V hG c v) := by
  induction c generalizing v with
  | nil => simp [evaluate_nil, inFrame_one, conjugate,
      localCircuitPhase, localCircuitPermutation]
  | cons a c ih =>
      rw [evaluate_cons, inFrame_mul, conjugate_product,
        application_signed_pauli_action V hG a v, conjugate_smul, ih]
      simp only [smul_smul, localCircuitPhase, localCircuitPermutation,
        Equiv.trans_apply, mul_comm]

theorem localCircuitPermutation_eq {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) :
    localCircuitPermutation V hG c = circuitPermutation V hG c := by
  apply Equiv.ext
  intro v
  have hc : circuitPhase V hG c v ≠ 0 := by
    intro he
    have hn := circuitPhase_norm V hG c v
    simp [he] at hn
  exact (signed_pauli_unique hc
    ((circuit_signed_pauli_action V hG c v).symm.trans
      (localCircuit_signed_pauli_action V hG c v))).1.symm

theorem localCircuitPhase_eq {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) :
    localCircuitPhase V hG c = circuitPhase V hG c := by
  funext v
  have hc : circuitPhase V hG c v ≠ 0 := by
    intro he
    have hn := circuitPhase_norm V hG c v
    simp [he] at hn
  exact (signed_pauli_unique hc
    ((circuit_signed_pauli_action V hG c v).symm.trans
      (localCircuit_signed_pauli_action V hG c v))).2.symm

theorem localCircuitPhase_cases {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (v : Label n) :
    localCircuitPhase V hG c v = 1 ∨ localCircuitPhase V hG c v = -1 := by
  induction c generalizing v with
  | nil => left; rfl
  | cons a c ih =>
      rcases ih (applicationPermutation V hG a v) with h | h <;>
        rcases applicationPhase_cases V hG a v with ha | ha <;>
        simp [localCircuitPhase, h, ha]

def forwardTraversal {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} : Circuit G n → Label n → Label n × ℂ
  | [], v => (v, 1)
  | a :: c, v =>
      let r := forwardTraversal V hG c (applicationPermutation V hG a v)
      (r.1, r.2 * applicationPhase V hG a v)

def reverseTraversal {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} : Circuit G n → Label n → Label n × ℂ
  | [], v => (v, 1)
  | a :: c, v =>
      let r := reverseTraversal V hG c v
      let u := (applicationPermutation V hG a).symm r.1
      (u, r.2 * applicationPhase V hG a u)

theorem forwardTraversal_eq {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (v : Label n) :
    forwardTraversal V hG c v =
      (localCircuitPermutation V hG c v, localCircuitPhase V hG c v) := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih => simp only [forwardTraversal, ih, localCircuitPermutation,
      localCircuitPhase, Equiv.trans_apply]

theorem reverseTraversal_eq {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (v : Label n) :
    reverseTraversal V hG c v = ((localCircuitPermutation V hG c).symm v,
      localCircuitPhase V hG c ((localCircuitPermutation V hG c).symm v)) := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih =>
      simp only [reverseTraversal, ih, localCircuitPermutation, localCircuitPhase,
        Equiv.symm_trans_apply, Equiv.apply_symm_apply]

end
end AdditiveDichotomyRebuild.FiniteLocalPauliCircuitSemantics
