import AdditiveDichotomyRebuild.PlacementUnitary
import AdditiveDichotomyRebuild.TensorFrameReflection
import AdditiveDichotomyRebuild.GenericPlacementFrame
import AdditiveDichotomyRebuild.MixtureConcentration

/-!
# A bounded amplitude estimator for monomial circuits

Given a common unary frame in which the native gates are monomial,
their supports determine finite permutation tables and unitarity gives
the phases. Ordered placements and chronological composition produce
the table of the circuit. Forward and reverse traversal use only these
tables.

Changing both complete endpoints to the common frame expresses the
amplitude as an overlap of product states with a phased permutation.
The bounded mixture estimator and its concentration bounds apply to
this exact representation. The sample bounds exclude the costs of
constructing the frame and performing finite-precision arithmetic.
-/

namespace AdditiveDichotomyRebuild.MonomialCircuitEstimator

open GateSemantics TensorFrameReflection
open TensorMonomialReflection (reindex)
open MixtureEstimator MixtureConcentration
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Native finite tables derived from exact monomial support -/

/-- This is data, not an alternative monomiality hypothesis. The constructor
`tableOfMonomial` below derives it from the native matrix predicate. -/
structure MonomialTable (n : ℕ) where
  perm : Equiv.Perm (Bits n)
  phase : Bits n → ℂ
  phase_norm : ∀ x, ‖phase x‖ = 1

def MonomialTable.matrix {n : ℕ} (T : MonomialTable n) : QubitMatrix n := by
  classical
  exact fun y x => if y = T.perm x then T.phase x else 0

def supportForward {n : ℕ} (U : QubitMatrix n) (h : HasMonomialSupport U)
    (x : Bits n) : Bits n := Classical.choose (h.2 x)

def supportBackward {n : ℕ} (U : QubitMatrix n) (h : HasMonomialSupport U)
    (y : Bits n) : Bits n := Classical.choose (h.1 y)

theorem supportForward_nonzero {n : ℕ} (U : QubitMatrix n)
    (h : HasMonomialSupport U) (x : Bits n) : U (supportForward U h x) x ≠ 0 :=
  (Classical.choose_spec (h.2 x)).1

theorem supportBackward_nonzero {n : ℕ} (U : QubitMatrix n)
    (h : HasMonomialSupport U) (y : Bits n) : U y (supportBackward U h y) ≠ 0 :=
  (Classical.choose_spec (h.1 y)).1

theorem supportForward_unique {n : ℕ} (U : QubitMatrix n)
    (h : HasMonomialSupport U) (x y : Bits n) (hy : U y x ≠ 0) :
    y = supportForward U h x := (Classical.choose_spec (h.2 x)).2 y hy

theorem supportBackward_unique {n : ℕ} (U : QubitMatrix n)
    (h : HasMonomialSupport U) (y x : Bits n) (hx : U y x ≠ 0) :
    x = supportBackward U h y := (Classical.choose_spec (h.1 y)).2 x hx

/-- Both inverse laws come from the two actual unique-support conditions. -/
def supportPerm {n : ℕ} (U : QubitMatrix n) (h : HasMonomialSupport U) :
    Equiv.Perm (Bits n) where
  toFun := supportForward U h
  invFun := supportBackward U h
  left_inv x := (supportBackward_unique U h _ x (supportForward_nonzero U h x)).symm
  right_inv y := (supportForward_unique U h _ y (supportBackward_nonzero U h y)).symm

theorem monomial_entry {n : ℕ} (U : QubitMatrix n) (h : HasMonomialSupport U)
    (y x : Bits n) :
    U y x = if y = supportPerm U h x then U (supportPerm U h x) x else 0 := by
  classical
  by_cases hy : y = supportPerm U h x
  · simp [hy]
  · have hz : U y x = 0 := by
      by_contra hne
      exact hy (supportForward_unique U h x y hne)
    simp [hy, hz]

theorem monomial_phase_norm {n : ℕ} (U : QubitMatrix n)
    (h : IsMonomialUnitary U) (x : Bits n) : ‖U (supportPerm U h.2 x) x‖ = 1 := by
  classical
  have hsum := h.1.sum_norm_sq x
  have hs : (∑ y : Bits n, ‖U y x‖ ^ 2) = ‖U (supportPerm U h.2 x) x‖ ^ 2 := by
    apply Finset.sum_eq_single (supportPerm U h.2 x)
    · intro y hy hne
      rw [monomial_entry U h.2 y x, if_neg hne]
      simp
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  rw [hs] at hsum
  have hn := norm_nonneg (U (supportPerm U h.2 x) x)
  nlinarith

def tableOfMonomial {n : ℕ} (U : QubitMatrix n) (h : IsMonomialUnitary U) :
    MonomialTable n where
  perm := supportPerm U h.2
  phase x := U (supportPerm U h.2 x) x
  phase_norm := monomial_phase_norm U h

@[simp] theorem tableOfMonomial_matrix {n : ℕ} (U : QubitMatrix n)
    (h : IsMonomialUnitary U) : (tableOfMonomial U h).matrix = U := by
  ext y x
  exact (monomial_entry U h.2 y x).symm

/-! ## Placement and chronological table composition -/

def placedPerm {k n : ℕ} (p : Placement k n) (π : Equiv.Perm (Bits k)) :
    Equiv.Perm (Bits n) where
  toFun x := fillPlacement p x (π (restrict p x))
  invFun y := fillPlacement p y (π.symm (restrict p y))
  left_inv x := by
    apply eq_of_restrict_eq_of_agreeOff (p := p)
    · simp only [restrict_fillPlacement, Equiv.symm_apply_apply]
    · exact (fillPlacement_agreeOff p _ _).trans (fillPlacement_agreeOff p _ _)
  right_inv y := by
    apply eq_of_restrict_eq_of_agreeOff (p := p)
    · simp only [restrict_fillPlacement, Equiv.apply_symm_apply]
    · exact (fillPlacement_agreeOff p _ _).trans (fillPlacement_agreeOff p _ _)

@[simp] theorem placedPerm_apply {k n : ℕ} (p : Placement k n)
    (π : Equiv.Perm (Bits k)) (x : Bits n) :
    placedPerm p π x = fillPlacement p x (π (restrict p x)) := rfl

@[simp] theorem placedPerm_symm_apply {k n : ℕ} (p : Placement k n)
    (π : Equiv.Perm (Bits k)) (y : Bits n) :
    (placedPerm p π).symm y = fillPlacement p y (π.symm (restrict p y)) := rfl

theorem eq_placedPerm_iff {k n : ℕ} (p : Placement k n)
    (π : Equiv.Perm (Bits k)) (y x : Bits n) :
    y = placedPerm p π x ↔ AgreeOff p y x ∧ restrict p y = π (restrict p x) := by
  constructor
  · intro h
    subst y
    exact ⟨fillPlacement_agreeOff p x _, restrict_fillPlacement p x _⟩
  · rintro ⟨hoff, hlocal⟩
    apply eq_of_restrict_eq_of_agreeOff (p := p)
    · exact hlocal.trans (restrict_fillPlacement p x _).symm
    · exact hoff.trans (fillPlacement_agreeOff p x _).symm

def MonomialTable.placed {k n : ℕ} (T : MonomialTable k) (p : Placement k n) :
    MonomialTable n where
  perm := placedPerm p T.perm
  phase x := T.phase (restrict p x)
  phase_norm x := T.phase_norm (restrict p x)

@[simp] theorem MonomialTable.placed_matrix {k n : ℕ} (T : MonomialTable k)
    (p : Placement k n) : (T.placed p).matrix = place p T.matrix := by
  classical
  ext y x
  change (if y = placedPerm p T.perm x then T.phase (restrict p x) else 0) =
    if AgreeOff p y x then
      (if restrict p y = T.perm (restrict p x) then T.phase (restrict p x) else 0)
    else 0
  have he := eq_placedPerm_iff p T.perm y x
  by_cases ho : AgreeOff p y x
  · by_cases hl : restrict p y = T.perm (restrict p x)
    · have hy := he.mpr ⟨ho, hl⟩
      simp only [ite_eq_left ho, ite_eq_left hl, ite_eq_left hy]
    · have hy : y ≠ placedPerm p T.perm x := fun h => hl (he.mp h).2
      simp only [ite_eq_left ho, ite_eq_right hl, ite_eq_right hy]
  · have hy : y ≠ placedPerm p T.perm x := fun h => ho (he.mp h).1
    simp only [ite_eq_right ho, ite_eq_right hy]

def MonomialTable.identity (n : ℕ) : MonomialTable n where
  perm := Equiv.refl _
  phase _ := 1
  phase_norm _ := norm_one

@[simp] theorem MonomialTable.identity_matrix (n : ℕ) :
    (MonomialTable.identity n).matrix = 1 := by
  classical
  ext y x
  by_cases h : y = x <;>
    simp [MonomialTable.matrix, MonomialTable.identity, Matrix.one_apply, h]

/-- `first.followedBy second` means chronological traversal, hence second * first. -/
def MonomialTable.followedBy {n : ℕ} (first second : MonomialTable n) : MonomialTable n where
  perm := first.perm.trans second.perm
  phase x := second.phase (first.perm x) * first.phase x
  phase_norm x := by simp only [norm_mul, second.phase_norm, first.phase_norm, mul_one]

@[simp] theorem MonomialTable.followedBy_matrix {n : ℕ} (first second : MonomialTable n) :
    (first.followedBy second).matrix = second.matrix * first.matrix := by
  classical
  ext y x
  have hs : (second.matrix * first.matrix) y x =
      second.matrix y (first.perm x) * first.phase x := by
    simp [Matrix.mul_apply, MonomialTable.matrix, mul_ite]
  rw [hs]
  by_cases hy : y = second.perm (first.perm x)
  · simp [MonomialTable.matrix, MonomialTable.followedBy, hy]
  · simp [MonomialTable.matrix, MonomialTable.followedBy, hy]

/-! ## The table of the ACTUAL circuit, not an assumed global oracle -/

def nativeTable (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (g : Fin G.size) : MonomialTable (G.arity g) :=
  tableOfMonomial (inFrame V (G.matrix g)) (h g)

def applicationTable {G : GateLibrary} (V : UnaryFrame) (h : LibraryMonomialIn G V)
    {n : ℕ} (a : GateApplication G n) : MonomialTable n :=
  (nativeTable G V h a.gate).placed a.placement

@[simp] theorem applicationTable_matrix {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (a : GateApplication G n) :
    (applicationTable V h a).matrix = inFrame V a.matrix := by
  rw [applicationTable, MonomialTable.placed_matrix, nativeTable,
    tableOfMonomial_matrix]
  exact (inFrame_place V a.placement (G.matrix a.gate)).symm

def circuitTable {G : GateLibrary} (V : UnaryFrame) (h : LibraryMonomialIn G V)
    {n : ℕ} : Circuit G n → MonomialTable n
  | [] => MonomialTable.identity n
  | a :: c => (applicationTable V h a).followedBy (circuitTable V h c)

/-- Global monomial semantics is derived from the native predicate. -/
@[simp] theorem circuitTable_matrix {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) :
    (circuitTable V h c).matrix = inFrame V (evaluate c) := by
  induction c with
  | nil => simp [circuitTable, evaluate]
  | cons a c ih =>
      rw [circuitTable, MonomialTable.followedBy_matrix, ih, applicationTable_matrix,
        evaluate_cons, inFrame_mul]

/-- A literal classical traversal of the native tables: the first component
is the resulting complete string, and the second is its accumulated phase. -/
def forwardTraversal {G : GateLibrary} (V : UnaryFrame) (h : LibraryMonomialIn G V)
    {n : ℕ} : Circuit G n → Bits n → Bits n × ℂ
  | [], x => (x, 1)
  | a :: c, x =>
      let T := applicationTable V h a
      let r := forwardTraversal V h c (T.perm x)
      (r.1, r.2 * T.phase x)

/-- Traverse the permutation tables in reverse order to recover the input.
Accumulate the forward phase at that input without conjugating it.
The traversal requires no inverse gate labels. -/
def reverseTraversal {G : GateLibrary} (V : UnaryFrame) (h : LibraryMonomialIn G V)
    {n : ℕ} : Circuit G n → Bits n → Bits n × ℂ
  | [], y => (y, 1)
  | a :: c, y =>
      let T := applicationTable V h a
      let r := reverseTraversal V h c y
      let x := T.perm.symm r.1
      (x, r.2 * T.phase x)

@[simp] theorem forwardTraversal_eq {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (x : Bits n) :
    forwardTraversal V h c x = ((circuitTable V h c).perm x,
      (circuitTable V h c).phase x) := by
  induction c generalizing x with
  | nil => rfl
  | cons a c ih =>
      simp only [forwardTraversal, ih, circuitTable, MonomialTable.followedBy,
        Equiv.trans_apply]

@[simp] theorem reverseTraversal_eq {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (y : Bits n) :
    reverseTraversal V h c y = ((circuitTable V h c).perm.symm y,
      (circuitTable V h c).phase ((circuitTable V h c).perm.symm y)) := by
  induction c generalizing y with
  | nil => rfl
  | cons a c ih =>
      rw [reverseTraversal, ih]
      change
        ((applicationTable V h a).perm.symm ((circuitTable V h c).perm.symm y),
          (circuitTable V h c).phase ((circuitTable V h c).perm.symm y) *
            (applicationTable V h a).phase
              ((applicationTable V h a).perm.symm ((circuitTable V h c).perm.symm y))) =
        ((applicationTable V h a).perm.symm ((circuitTable V h c).perm.symm y),
          (circuitTable V h c).phase
              ((applicationTable V h a).perm
                ((applicationTable V h a).perm.symm ((circuitTable V h c).perm.symm y))) *
            (applicationTable V h a).phase
              ((applicationTable V h a).perm.symm ((circuitTable V h c).perm.symm y)))
      rw [Equiv.apply_symm_apply]

theorem reverse_forward_string {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (x : Bits n) :
    (reverseTraversal V h c (forwardTraversal V h c x).1).1 = x := by simp

theorem forward_reverse_string {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (y : Bits n) :
    (forwardTraversal V h c (reverseTraversal V h c y).1).1 = y := by simp

/-! ## The two actual framed endpoint vectors -/

/-- Exactly `(V†)^⊗n |x⟩`, not an arbitrary normalized-vector parameter. -/
def framedEndpoint (V : UnaryFrame) {n : ℕ} (x : Bits n) : State n :=
  fun z => (tensorPower V.matrix n).conjTranspose z x

def endpointFactor (V : UnaryFrame) {n : ℕ} (x : Bits n) (i : Fin n) : UnaryState :=
  fun b => V.matrix.conjTranspose b (x i)

theorem endpointFactor_normalized (V : UnaryFrame) {n : ℕ} (x : Bits n)
    (i : Fin n) : UnaryNormalized (endpointFactor V x i) :=
  (conjTranspose_isUnitary V.unitary).sum_norm_sq (x i)

/-- Coordinates factor over the original wire labels, even for width zero. -/
theorem framedEndpoint_eq_tensorState (V : UnaryFrame) {n : ℕ} (x : Bits n) :
    framedEndpoint V x = tensorState (endpointFactor V x) := by
  funext z
  change (tensorPower V.matrix n).conjTranspose z x = _
  rw [← tensorPower_conjTranspose]
  rfl

theorem framedEndpoint_eq_product (V : UnaryFrame) {n : ℕ} (x z : Bits n) :
    framedEndpoint V x z = ∏ i : Fin n, V.matrix.conjTranspose (z i) (x i) := by
  rw [framedEndpoint_eq_tensorState]
  rfl

theorem framedEndpoint_isPureProduct (V : UnaryFrame) {n : ℕ} (x : Bits n) :
    IsPureProductState (framedEndpoint V x) := by
  refine ⟨endpointFactor V x, 1, endpointFactor_normalized V x, norm_one, ?_⟩
  simpa only [one_mul] using framedEndpoint_eq_tensorState V x

/-- Normalization is DERIVED from the actual unary unitary, not an input. -/
theorem framedEndpoint_isUnitVector (V : UnaryFrame) {n : ℕ} (x : Bits n) :
    IsUnitVector (framedEndpoint V x) := by
  exact (conjTranspose_isUnitary (tensorPower_isUnitary V.unitary n)).sum_norm_sq x

/-- The exact mass factorization needed for qubit-by-qubit coordinate sampling.
An efficient finite-bit implementation is not asserted by this identity. -/
theorem framedEndpoint_mass_product (V : UnaryFrame) {n : ℕ} (x z : Bits n) :
    ‖framedEndpoint V x z‖ ^ 2 =
      ∏ i : Fin n, ‖V.matrix.conjTranspose (z i) (x i)‖ ^ 2 := by
  rw [framedEndpoint_eq_product, norm_prod]
  rw [Finset.prod_pow]

@[simp] theorem framedEndpoint_zero (V : UnaryFrame) (x z : Bits 0) :
    framedEndpoint V x z = 1 := by simp [framedEndpoint_eq_product]

/-- Exact undoing of the same global frame, with no global phase discarded. -/
theorem unframe_matrix (V : UnaryFrame) {n : ℕ} (U : QubitMatrix n) :
    tensorPower V.matrix n * inFrame V U * (tensorPower V.matrix n).conjTranspose =
      U := by
  have hF := (tensorPower_isUnitary V.unitary n).2
  calc
    tensorPower V.matrix n * inFrame V U * (tensorPower V.matrix n).conjTranspose =
        (tensorPower V.matrix n * (tensorPower V.matrix n).conjTranspose) * U *
          (tensorPower V.matrix n * (tensorPower V.matrix n).conjTranspose) := by
      simp only [inFrame, mul_assoc]
    _ = U := by simp only [hF, one_mul, mul_one]

theorem MonomialTable.mul_right_apply {n : ℕ} (T : MonomialTable n)
    (R : QubitMatrix n) (y x : Bits n) :
    (R * T.matrix) y x = R y (T.perm x) * T.phase x := by
  classical
  simp [Matrix.mul_apply, MonomialTable.matrix, mul_ite]

/-- The selected amplitude of the ORIGINAL native circuit is exactly the
mixture overlap of its ACTUAL framed endpoints and its DERIVED native table. -/
theorem amplitude_eq_overlap {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n) :
    amplitude c x y = overlap (framedEndpoint V x) (framedEndpoint V y)
      (circuitTable V h c).phase (circuitTable V h c).perm := by
  classical
  let F := tensorPower V.matrix n
  let T := circuitTable V h c
  calc
    amplitude c x y = (F * T.matrix * F.conjTranspose) y x := by
      dsimp [F, T]
      rw [circuitTable_matrix, unframe_matrix]
      rfl
    _ = ∑ z : Bits n, (F y (T.perm z) * T.phase z) * F.conjTranspose z x := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro z hz
      rw [MonomialTable.mul_right_apply]
    _ = overlap (framedEndpoint V x) (framedEndpoint V y) T.phase T.perm := by
      unfold overlap numerator
      apply Finset.sum_congr rfl
      intro z hz
      simp only [framedEndpoint, Matrix.conjTranspose_apply, star_star]
      rfl

/-! ## The concrete circuit estimator and its actual probability law -/

def circuitMass {G : GateLibrary} (V : UnaryFrame) (h : LibraryMonomialIn G V)
    {n : ℕ} (c : Circuit G n) (x y : Bits n) : Bits n → ℝ :=
  mixtureMass (framedEndpoint V x) (framedEndpoint V y) (circuitTable V h c).perm

def circuitEstimator {G : GateLibrary} (V : UnaryFrame) (h : LibraryMonomialIn G V)
    {n : ℕ} (c : Circuit G n) (x y : Bits n) : Bits n → ℂ :=
  estimator (framedEndpoint V x) (framedEndpoint V y)
    (circuitTable V h c).phase (circuitTable V h c).perm

def circuitPMF {G : GateLibrary} (V : UnaryFrame) (h : LibraryMonomialIn G V)
    {n : ℕ} (c : Circuit G n) (x y : Bits n) : PMF (Bits n) :=
  mixturePMF (framedEndpoint V x) (framedEndpoint V y) (circuitTable V h c).perm
    (framedEndpoint_isUnitVector V x) (framedEndpoint_isUnitVector V y)

@[simp] theorem circuitPMF_toReal {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (x y z : Bits n) :
    (circuitPMF V h c x y z).toReal = circuitMass V h c x y z := by
  exact mixturePMF_toReal _ _ _ _ _ _

theorem circuitMass_sum {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n) :
    (∑ z, circuitMass V h c x y z) = 1 :=
  mixtureMass_sum _ _ _ (framedEndpoint_isUnitVector V x) (framedEndpoint_isUnitVector V y)

theorem circuitEstimator_expectation {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n) :
    finiteExpectation (circuitMass V h c x y) (circuitEstimator V h c x y) =
      amplitude c x y := by
  unfold circuitMass circuitEstimator
  rw [estimator_expectation, ← amplitude_eq_overlap V h c x y]

theorem circuitEstimator_norm_le_one {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (x y z : Bits n) :
    ‖circuitEstimator V h c x y z‖ ≤ 1 :=
  norm_estimator_le_one _ _ _ _ z ((circuitTable V h c).phase_norm z)

/-- The algebraic mixture theorem instantiated with the actual circuit data. -/
theorem native_monomial_bounded_estimator {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n) :
    (∀ z, 0 ≤ circuitMass V h c x y z) ∧
      (∑ z, circuitMass V h c x y z) = 1 ∧
      finiteExpectation (circuitMass V h c x y) (circuitEstimator V h c x y) =
        amplitude c x y ∧
      (∀ z, ‖circuitEstimator V h c x y z‖ ≤ 1) :=
  ⟨mixtureMass_nonneg _ _ _, circuitMass_sum V h c x y,
    circuitEstimator_expectation V h c x y, circuitEstimator_norm_le_one V h c x y⟩

section Probability

open MeasureTheory ProbabilityTheory

/-- The finite computational basis carries its full discrete sigma algebra.
These are definitions of the law, not additional assumptions on circuits. -/
local instance bitsMeasurableSpace (n : ℕ) : MeasurableSpace (Bits n) := ⊤
local instance bitsMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (Bits n) := ⟨fun _ => trivial⟩

/-- The actual iid sample mean estimates the original complete endpoint. -/
theorem integral_circuit_empiricalMean {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n)
    (N : ℕ) (hN : 0 < N) :
    (∫ xs, empiricalMean (circuitEstimator V h c x y) N xs
      ∂iidLaw (circuitPMF V h c x y) N) = amplitude c x y := by
  unfold circuitPMF circuitEstimator
  rw [integral_empirical_estimator _ _ _ _ _ _ N hN,
    ← amplitude_eq_overlap V h c x y]

/-- Hoeffding concentration with no assumed global observable or independence. -/
theorem circuit_empiricalMean_tail {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n)
    (N : ℕ) (hN : 0 < N) (η : ℝ) (hη : 0 ≤ η) :
    (iidLaw (circuitPMF V h c x y) N).real
      {xs | η < ‖empiricalMean (circuitEstimator V h c x y) N xs - amplitude c x y‖}
      ≤ 4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) := by
  rw [amplitude_eq_overlap V h c x y]
  exact mixture_estimator_tail _ _ _ _
    (framedEndpoint_isUnitVector V x) (framedEndpoint_isUnitVector V y)
    (circuitTable V h c).phase_norm N hN η hη

/-- An explicit sample count for the exact probability law. This does not
claim polynomial bit complexity of generating samples or evaluating them. -/
theorem circuit_empiricalMean_sufficient_samples {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n)
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    (iidLaw (circuitPMF V h c x y) (sufficientSamples η δ)).real
      {xs | η < ‖empiricalMean (circuitEstimator V h c x y)
          (sufficientSamples η δ) xs - amplitude c x y‖} ≤ δ := by
  rw [amplitude_eq_overlap V h c x y]
  exact mixture_estimator_sufficient_samples _ _ _ _
    (framedEndpoint_isUnitVector V x) (framedEndpoint_isUnitVector V y)
    (circuitTable V h c).phase_norm η δ hη hδ

/-- Deterministic conversion applies to this very sample mean, on every
sample tuple satisfying the complex-error bound. -/
theorem circuit_empiricalMean_modulus_error {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n)
    (N : ℕ) (xs : Fin N → Bits n) (η : ℝ)
    (herr : ‖empiricalMean (circuitEstimator V h c x y) N xs - amplitude c x y‖ ≤ η) :
    |‖empiricalMean (circuitEstimator V h c x y) N xs‖ - modulus c x y| ≤ η :=
  (modulus_error_le _ _).trans herr

theorem circuit_empiricalMean_probability_error {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n)
    (N : ℕ) (xs : Fin N → Bits n) (η : ℝ)
    (herr : ‖empiricalMean (circuitEstimator V h c x y) N xs - amplitude c x y‖ ≤ η) :
    |‖empiricalMean (circuitEstimator V h c x y) N xs‖ ^ 2 - probability c x y|
      ≤ η * (2 + η) := by
  have heq := amplitude_eq_overlap V h c x y
  change |‖empiricalMean (circuitEstimator V h c x y) N xs‖ ^ 2 -
    ‖amplitude c x y‖ ^ 2| ≤ _
  rw [heq] at herr ⊢
  exact overlap_squared_modulus_error _ _ _ _
    (framedEndpoint_isUnitVector V x) (framedEndpoint_isUnitVector V y)
    (circuitTable V h c).phase_norm _ η herr

end Probability

/-! ## Boundary behavior -/

@[simp] theorem circuitTable_nil_perm {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (n : ℕ) :
    (circuitTable V h ([] : Circuit G n)).perm = Equiv.refl _ := rfl

@[simp] theorem circuitTable_nil_phase {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (n : ℕ) (x : Bits n) :
    (circuitTable V h ([] : Circuit G n)).phase x = 1 := rfl

/-- A zero-arity gate changes no bit but retains its possibly nontrivial phase. -/
theorem placedPerm_zero {n : ℕ} (p : Placement 0 n)
    (π : Equiv.Perm (Bits 0)) (x : Bits n) : placedPerm p π x = x := by
  apply eq_of_restrict_eq_of_agreeOff (p := p)
  · exact Subsingleton.elim _ _
  · exact fillPlacement_agreeOff p x (π (restrict p x))

/-- Empty circuits give the exact Kronecker delta in EVERY unary frame. -/
theorem empty_circuit_overlap {G : GateLibrary} (V : UnaryFrame)
    (h : LibraryMonomialIn G V) {n : ℕ} (x y : Bits n) :
    overlap (framedEndpoint V x) (framedEndpoint V y)
      (circuitTable V h ([] : Circuit G n)).phase
      (circuitTable V h ([] : Circuit G n)).perm = if y = x then 1 else 0 := by
  rw [← amplitude_eq_overlap V h]
  exact amplitude_nil G x y

end

end AdditiveDichotomyRebuild.MonomialCircuitEstimator
