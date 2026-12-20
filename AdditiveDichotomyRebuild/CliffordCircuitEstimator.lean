import AdditiveDichotomyRebuild.TensorCliffordReflection
import AdditiveDichotomyRebuild.PauliSamplingCoordinates

/-!
# Native Clifford circuits and endpoint estimators

Under `LibraryCliffordIn G V`, every native gate normalizes the Pauli
group in the common frame `V`. An ordered placement factors into
tensoring with an identity and reindexing the wires. Pauli normal
forms, including their scalar phases, show that reindexing preserves
the subgroup. Composition therefore gives the signed Pauli action
of the entire circuit in the same frame.

The Pauli overlap yields bounded estimators and sample bounds for
the endpoint probability and modulus, including zero arity, zero
width and empty circuits. The estimates concern exact finite
distributions. Frame selection and the bit cost of finite-precision
sampling are separate questions.
-/

namespace AdditiveDichotomyRebuild.CliffordCircuitEstimator

open GateSemantics TensorMonomialReflection TensorFrameReflection
open PauliNormalForm TensorCliffordReflection MonomialCircuitEstimator
open PauliSamplingCoordinates MixtureEstimator MixtureConcentration
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- ONE shared native frame, outside the gate and circuit quantifiers. -/
def LibraryCliffordIn (G : GateLibrary) (V : UnaryFrame) : Prop :=
  ∀ g, IsCliffordUnitary (inFrame V (G.matrix g))

@[simp] theorem satisfiesCliffordCondition_iff (G : GateLibrary) :
    SatisfiesCliffordCondition G ↔ ∃ V, LibraryCliffordIn G V := Iff.rfl

/-! ## Genuine wire relabeling, including Pauli masks and scalar phases -/

/-- Pull a complete string back along the given wire equivalence. This is a
wire permutation, not an arbitrary permutation of computational strings. -/
def wireBitsEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : Bits n ≃ Bits m where
  toFun x i := x (e i)
  invFun x i := x (e.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

@[simp] theorem wireBitsEquiv_symm {m n : ℕ} (e : Fin m ≃ Fin n) :
    wireBitsEquiv e.symm = (wireBitsEquiv e).symm := by
  apply Equiv.ext
  intro x
  rfl

@[simp] theorem wireBitsEquiv_xor {m n : ℕ} (e : Fin m ≃ Fin n)
    (a x : Bits n) :
    wireBitsEquiv e (xorBits a x) =
      xorBits (wireBitsEquiv e a) (wireBitsEquiv e x) := rfl

theorem character_wireBitsEquiv {m n : ℕ} (e : Fin m ≃ Fin n)
    (b x : Bits n) :
    character (wireBitsEquiv e b) (wireBitsEquiv e x) = character b x :=
  prod_equiv e (fun i => bitSign (b i) (x i))

/-- The fourth-root scalar is retained verbatim; both masks are relabeled. -/
theorem wire_reindex_normalMatrix {m n : ℕ} (e : Fin m ≃ Fin n)
    (c : ℂ) (a b : Bits m) :
    reindex (wireBitsEquiv e) (wireBitsEquiv e) (normalMatrix c a b) =
      normalMatrix c ((wireBitsEquiv e).symm a) ((wireBitsEquiv e).symm b) := by
  ext y x
  have hs : wireBitsEquiv e y = xorBits a (wireBitsEquiv e x) ↔
      y = xorBits ((wireBitsEquiv e).symm a) x := by
    constructor
    · intro h
      apply (wireBitsEquiv e).injective
      simpa only [wireBitsEquiv_xor, Equiv.apply_symm_apply] using h
    · intro h
      rw [h, wireBitsEquiv_xor, Equiv.apply_symm_apply]
  have hc : character b (wireBitsEquiv e x) =
      character ((wireBitsEquiv e).symm b) x := by
    simpa only [Equiv.apply_symm_apply] using
      character_wireBitsEquiv e ((wireBitsEquiv e).symm b) x
  simp only [reindex, normalMatrix, hs, hc]

/-- Reindex an actual matrix unit. Its inverse is reindexed as well. -/
def reindexUnit {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (e : α ≃ ι) (u : (Matrix ι ι ℂ)ˣ) :
    (Matrix α α ℂ)ˣ where
  val := reindex e e (u : Matrix ι ι ℂ)
  inv := reindex e e (↑(u⁻¹) : Matrix ι ι ℂ)
  val_inv := by
    rw [← reindex_mul]
    change reindex e e ((u : Matrix ι ι ℂ) * u.inv) = 1
    rw [u.val_inv, reindex_one]
  inv_val := by
    rw [← reindex_mul]
    change reindex e e (u.inv * (u : Matrix ι ι ℂ)) = 1
    rw [u.inv_val, reindex_one]

@[simp] theorem reindexUnit_val {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (e : α ≃ ι) (u : (Matrix ι ι ℂ)ˣ) :
    (reindexUnit e u : Matrix α α ℂ) = reindex e e (u : Matrix ι ι ℂ) := rfl

theorem reindexUnit_mul {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (e : α ≃ ι) (u v : (Matrix ι ι ℂ)ˣ) :
    reindexUnit e (u * v) = reindexUnit e u * reindexUnit e v := by
  apply Units.ext
  exact reindex_mul e e e (u : Matrix ι ι ℂ) (v : Matrix ι ι ℂ)

@[simp] theorem reindexUnit_inv {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (e : α ≃ ι) (u : (Matrix ι ι ℂ)ˣ) :
    reindexUnit e u⁻¹ = (reindexUnit e u)⁻¹ := by
  apply Units.ext
  rfl

@[simp] theorem reindexUnit_apply_symm {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (e : α ≃ ι) (u : (Matrix α α ℂ)ˣ) :
    reindexUnit e (reindexUnit e.symm u) = u := by
  apply Units.ext
  ext y x
  simp [reindex]

@[simp] theorem reindexUnit_symm_apply {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (e : α ≃ ι) (u : (Matrix ι ι ℂ)ˣ) :
    reindexUnit e.symm (reindexUnit e u) = u := by
  simpa only [Equiv.symm_symm] using reindexUnit_apply_symm e.symm u

/-- Preservation is proved using the actual generated group's proved normal
forms, not postulated for arbitrary matrix reindexings. -/
theorem wire_reindex_mem_pauliSubgroup {m n : ℕ} (e : Fin m ≃ Fin n)
    {u : (QubitMatrix m)ˣ} (hu : u ∈ pauliSubgroup m) :
    reindexUnit (wireBitsEquiv e) u ∈ pauliSubgroup n := by
  rcases (mem_pauliSubgroup_iff u).mp hu with ⟨c, a, b, hc, hval⟩
  apply (mem_pauliSubgroup_iff (reindexUnit (wireBitsEquiv e) u)).mpr
  refine ⟨c, (wireBitsEquiv e).symm a, (wireBitsEquiv e).symm b, hc, ?_⟩
  change reindex (wireBitsEquiv e) (wireBitsEquiv e) (u : QubitMatrix m) = _
  rw [hval, wire_reindex_normalMatrix]

theorem wire_reindex_mem_pauliSubgroup_iff {m n : ℕ} (e : Fin m ≃ Fin n)
    (u : (QubitMatrix m)ˣ) :
    reindexUnit (wireBitsEquiv e) u ∈ pauliSubgroup n ↔ u ∈ pauliSubgroup m := by
  constructor
  · intro h
    have hback := wire_reindex_mem_pauliSubgroup e.symm h
    simpa only [wireBitsEquiv_symm, reindexUnit_symm_apply] using hback
  · exact wire_reindex_mem_pauliSubgroup e

/-- Pull an arbitrary global Pauli back, conjugate in the original group,
then push forward. No assumption on an unknown global Pauli action is used. -/
theorem wire_reindex_conjugate_mem {m n : ℕ} (e : Fin m ≃ Fin n)
    {u : (QubitMatrix m)ˣ} (hu : u ∈ (Subgroup.normalizer (pauliSubgroup (m) : Set (QubitMatrix (m))ˣ)))
    {q : (QubitMatrix n)ˣ} (hq : q ∈ pauliSubgroup n) :
    reindexUnit (wireBitsEquiv e) u * q * (reindexUnit (wireBitsEquiv e) u)⁻¹ ∈
      pauliSubgroup n := by
  have hp : reindexUnit (wireBitsEquiv e).symm q ∈ pauliSubgroup m := by
    simpa only [wireBitsEquiv_symm] using wire_reindex_mem_pauliSubgroup e.symm hq
  have hconj := (Subgroup.mem_normalizer_iff.mp hu
    (reindexUnit (wireBitsEquiv e).symm q)).mp hp
  have hpush := wire_reindex_mem_pauliSubgroup e hconj
  simpa only [reindexUnit_mul, reindexUnit_inv, reindexUnit_apply_symm] using hpush

/-- Both conjugation directions are retained. The inverse here is a matrix
unit inverse, not a label assumed present in the native gate library. -/
theorem wire_reindex_mem_normalizer {m n : ℕ} (e : Fin m ≃ Fin n)
    {u : (QubitMatrix m)ˣ} (hu : u ∈ (Subgroup.normalizer (pauliSubgroup (m) : Set (QubitMatrix (m))ˣ))) :
    reindexUnit (wireBitsEquiv e) u ∈ (Subgroup.normalizer (pauliSubgroup (n) : Set (QubitMatrix (n))ˣ)) := by
  apply mem_normalizer_of_both_conjugations
  · intro q hq
    exact wire_reindex_conjugate_mem e hu hq
  · intro q hq
    have h := wire_reindex_conjugate_mem e ((Subgroup.normalizer (pauliSubgroup (m) : Set (QubitMatrix (m))ˣ)).inv_mem hu) hq
    simpa only [reindexUnit_inv] using h

/-! ## Ordered placement is a tensor block with explicitly enumerated off-wires -/

abbrev offCount {k n : ℕ} (p : Placement k n) := Fintype.card (OffWire p)

def offEnumeration {k n : ℕ} (p : Placement k n) : Fin (offCount p) ≃ OffWire p :=
  (Fintype.equivFin (OffWire p)).symm

/-- The local block keeps native port order. Only the off-wires use an
arbitrary finite enumeration, which cancels from the placement identity. -/
def placementBlockWires {k n : ℕ} (p : Placement k n) :
    Fin (k + offCount p) ≃ Fin n :=
  ((blockIndexEquiv k (offCount p)).symm.trans
    (Equiv.sumCongr (Equiv.refl (Fin k)) (offEnumeration p))).trans (placementWireEquiv p)

@[simp] theorem placementBlockWires_left {k n : ℕ} (p : Placement k n) (i : Fin k) :
    placementBlockWires p (leftIndex i) = p i := by
  simp [placementBlockWires, blockIndexEquiv, placementWireEquiv]

@[simp] theorem placementBlockWires_right {k n : ℕ} (p : Placement k n)
    (j : Fin (offCount p)) :
    placementBlockWires p (rightIndex j) = (offEnumeration p j).1 := by
  simp [placementBlockWires, blockIndexEquiv, placementWireEquiv]

@[simp] theorem placementBlockBits_left {k n : ℕ} (p : Placement k n) (x : Bits n) :
    leftBlock (wireBitsEquiv (placementBlockWires p) x) = restrict p x := by
  funext i
  change x (placementBlockWires p (leftIndex i)) = x (p i)
  rw [placementBlockWires_left]

@[simp] theorem placementBlockBits_right {k n : ℕ} (p : Placement k n) (x : Bits n)
    (j : Fin (offCount p)) :
    rightBlock (wireBitsEquiv (placementBlockWires p) x) j =
      x (offEnumeration p j).1 := by
  change x (placementBlockWires p (rightIndex j)) = _
  rw [placementBlockWires_right]

theorem placementBlockBits_right_eq_iff {k n : ℕ} (p : Placement k n)
    (y x : Bits n) :
    rightBlock (wireBitsEquiv (placementBlockWires p) y) =
      rightBlock (wireBitsEquiv (placementBlockWires p) x) ↔ AgreeOff p y x := by
  constructor
  · intro h w hw
    obtain ⟨j, hj⟩ := (offEnumeration p).surjective ⟨w, hw⟩
    have he := congrFun h j
    simpa only [placementBlockBits_right, hj] using he
  · intro h
    funext j
    simp only [placementBlockBits_right]
    exact h (offEnumeration p j).1 (offEnumeration p j).2

/-- The actual placement matrix, not just an equivalence up to phase. -/
theorem place_eq_wire_reindex_blockTensor {k n : ℕ} (p : Placement k n)
    (U : QubitMatrix k) :
    place p U =
      reindex (wireBitsEquiv (placementBlockWires p)) (wireBitsEquiv (placementBlockWires p))
        (blockTensor U (1 : QubitMatrix (offCount p))) := by
  ext y x
  simp only [reindex, blockTensor, placementBlockBits_left, Matrix.one_apply,
    placementBlockBits_right_eq_iff, place]
  split_ifs <;> simp

/-- Arbitrarily ordered local Clifford placement preserves the full generated
Pauli normalizer, including unused-wire Paulis and both directions. -/
theorem place_isCliffordUnitary {k n : ℕ} (p : Placement k n)
    {U : QubitMatrix k} (hU : IsCliffordUnitary U) : IsCliffordUnitary (place p U) := by
  rcases hU with ⟨hunitary, hnormal⟩
  refine ⟨place_isUnitary p hunitary, ?_⟩
  have hblock : blockTensorUnit (toMatrixUnit U hunitary)
      (1 : (QubitMatrix (offCount p))ˣ) ∈
      (Subgroup.normalizer (pauliSubgroup (k + offCount p) : Set (QubitMatrix (k + offCount p))ˣ)) :=
    blockTensorUnit_mem_normalizer hnormal (Subgroup.normalizer (pauliSubgroup (offCount p) : Set (QubitMatrix (offCount p))ˣ)).one_mem
  have hreindex := wire_reindex_mem_normalizer (placementBlockWires p) hblock
  have heq : toMatrixUnit (place p U) (place_isUnitary p hunitary) =
      reindexUnit (wireBitsEquiv (placementBlockWires p))
        (blockTensorUnit (toMatrixUnit U hunitary) (1 : (QubitMatrix (offCount p))ˣ)) := by
    apply Units.ext
    exact place_eq_wire_reindex_blockTensor p U
  rw [heq]
  exact hreindex

/-! ## Shared-frame native gates and chronological circuit composition -/

theorem clifford_mul {n : ℕ} {U W : QubitMatrix n}
    (hU : IsCliffordUnitary U) (hW : IsCliffordUnitary W) :
    IsCliffordUnitary (U * W) := by
  rcases hU with ⟨hu, hn⟩
  rcases hW with ⟨hw, hm⟩
  refine ⟨hu.mul hw, ?_⟩
  have heq : toMatrixUnit (U * W) (hu.mul hw) = toMatrixUnit U hu * toMatrixUnit W hw := by
    apply Units.ext
    rfl
  rw [heq]
  exact (Subgroup.normalizer (pauliSubgroup (n) : Set (QubitMatrix (n))ˣ)).mul_mem hn hm

theorem application_inFrame_isClifford {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (a : GateApplication G n) :
    IsCliffordUnitary (inFrame V a.matrix) := by
  change IsCliffordUnitary (inFrame V (place a.placement (G.matrix a.gate)))
  rw [inFrame_place]
  exact place_isCliffordUnitary a.placement (hG a.gate)

/-- The circuit is chronological, so the tail multiplies on the left.
The whole-circuit normalizer is a conclusion, not a caller-supplied premise. -/
theorem circuit_inFrame_isClifford {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) :
    IsCliffordUnitary (inFrame V (evaluate c)) := by
  induction c with
  | nil => simp only [evaluate_nil, inFrame_one]; exact isCliffordUnitary_one n
  | cons a c ih =>
      rw [evaluate_cons, inFrame_mul]
      exact clifford_mul ih (application_inFrame_isClifford V hG a)

/-- The single frame witnessing the library condition works at every width
and for every chronological native circuit and ordered placement. -/
theorem exists_common_circuit_clifford_frame (G : GateLibrary)
    (hG : SatisfiesCliffordCondition G) :
    ∃ V : UnaryFrame, ∀ (n : ℕ) (c : Circuit G n),
      IsCliffordUnitary (inFrame V (evaluate c)) := by
  rcases hG with ⟨V, hV⟩
  exact ⟨V, fun _ c => circuit_inFrame_isClifford V hV c⟩

/-! ## Original complete-endpoint probability, not a stabilizer restriction -/

def circuitPermutation {G : GateLibrary} (V : UnaryFrame) (hG : LibraryCliffordIn G V)
    {n : ℕ} (c : Circuit G n) : Equiv.Perm (Label n) :=
  signedPermutation (inFrame V (evaluate c)) (circuit_inFrame_isClifford V hG c)

def circuitPhase {G : GateLibrary} (V : UnaryFrame) (hG : LibraryCliffordIn G V)
    {n : ℕ} (c : Circuit G n) : Label n → ℂ :=
  signedPhase (inFrame V (evaluate c)) (circuit_inFrame_isClifford V hG c)

theorem circuit_signed_pauli_action {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (p : Label n) :
    conjugate (inFrame V (evaluate c)) (pauli p) =
      circuitPhase V hG c p • pauli (circuitPermutation V hG c p) :=
  clifford_signed_pauli_action _ (circuit_inFrame_isClifford V hG c) p

theorem circuitPhase_norm {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (p : Label n) :
    ‖circuitPhase V hG c p‖ = 1 :=
  signedPhase_norm _ (circuit_inFrame_isClifford V hG c) p

theorem conjugate_adjoint_cancel {n : ℕ} (U : QubitMatrix n) (hU : IsUnitary U)
    (A : QubitMatrix n) : conjugate U.conjTranspose (conjugate U A) = A := by
  simp only [conjugate, Matrix.conjTranspose_conjTranspose]
  calc
    U.conjTranspose * (U * A * U.conjTranspose) * U =
        (U.conjTranspose * U) * A * (U.conjTranspose * U) := by
      simp only [mul_assoc]
    _ = A := by rw [hU.1]; simp

/-- Reverse Pauli propagation uses the inverse finite permutation and matrix
adjoint. It does not require a native inverse label or an inverse circuit. -/
theorem circuit_reverse_pauli_action {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (q : Label n) :
    conjugate (inFrame V (evaluate c)).conjTranspose (pauli q) =
      (circuitPhase V hG c ((circuitPermutation V hG c).symm q))⁻¹ •
        pauli ((circuitPermutation V hG c).symm q) := by
  let p := (circuitPermutation V hG c).symm q
  have hphase : circuitPhase V hG c p ≠ 0 := by
    intro hzero
    have hnorm := circuitPhase_norm V hG c p
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have himage := circuit_signed_pauli_action V hG c p
  have hp : circuitPermutation V hG c p = q :=
    (circuitPermutation V hG c).apply_symm_apply q
  rw [hp] at himage
  have h := congrArg (fun A => (circuitPhase V hG c p)⁻¹ •
    conjugate (inFrame V (evaluate c)).conjTranspose A) himage
  rw [conjugate_adjoint_cancel _ (inFrame_isUnitary V (evaluate_isUnitary c)),
    conjugate_smul, smul_smul, inv_mul_cancel₀ hphase, one_smul] at h
  exact h.symm

theorem native_probability_eq_pauli_overlap {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n) :
    (probability c x y : ℂ) = overlap (endpointCoordinates V x) (endpointCoordinates V y)
      (circuitPhase V hG c) (circuitPermutation V hG c) :=
  probability_eq_pauli_overlap V c (circuit_inFrame_isClifford V hG c) x y

/-- The PMF is the existing fair-coin mixture of actual squared Pauli
coordinates. The only Clifford input is on the native fixed library. -/
def circuitSamplerPMF {G : GateLibrary} (V : UnaryFrame) (hG : LibraryCliffordIn G V)
    {n : ℕ} (c : Circuit G n) (x y : Bits n) : PMF (Label n) :=
  pauliSamplerPMF V c (circuit_inFrame_isClifford V hG c) x y

def circuitEstimator {G : GateLibrary} (V : UnaryFrame) (hG : LibraryCliffordIn G V)
    {n : ℕ} (c : Circuit G n) (x y : Bits n) : Label n → ℂ :=
  pauliEstimator V c (circuit_inFrame_isClifford V hG c) x y

theorem circuit_bounded_probability_estimator {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n) :
    let a := endpointCoordinates V x
    let b := endpointCoordinates V y
    let π := circuitPermutation V hG c
    (∀ p, 0 ≤ mixtureMass a b π p) ∧
      (∑ p, mixtureMass a b π p) = 1 ∧
      finiteExpectation (mixtureMass a b π) (circuitEstimator V hG c x y) =
        (probability c x y : ℂ) ∧
      (∀ p, ‖circuitEstimator V hG c x y p‖ ≤ 1) :=
  native_clifford_bounded_estimator V c (circuit_inFrame_isClifford V hG c) x y

/-! ## Clipped real probability and square-root modulus estimates -/

/-- An output in [0,1], even if a finite sample mean is negative or complex. -/
def probabilityEstimate (z : ℂ) : ℝ := min 1 (max 0 z.re)

def modulusEstimate (z : ℂ) : ℝ := Real.sqrt (probabilityEstimate z)

theorem probabilityEstimate_nonneg (z : ℂ) : 0 ≤ probabilityEstimate z := by
  exact le_min (by norm_num) (le_max_left _ _)

theorem probabilityEstimate_le_one (z : ℂ) : probabilityEstimate z ≤ 1 := min_le_left _ _

theorem probabilityEstimate_error {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (z : ℂ) :
    |probabilityEstimate z - p| ≤ ‖z - (p : ℂ)‖ := by
  have hre : |z.re - p| ≤ ‖z - (p : ℂ)‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (p : ℂ))
  apply le_trans _ hre
  by_cases hlow : z.re < 0
  · rw [probabilityEstimate, max_eq_left hlow.le, min_eq_right (by norm_num)]
    rw [zero_sub, abs_neg, abs_of_nonneg hp, abs_of_nonpos (by linarith : z.re - p ≤ 0)]
    linarith
  · have hz : 0 ≤ z.re := le_of_not_gt hlow
    by_cases hhigh : 1 < z.re
    · rw [probabilityEstimate, max_eq_right hz, min_eq_left hhigh.le]
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - p),
        abs_of_nonneg (by linarith : 0 ≤ z.re - p)]
      linarith
    · rw [probabilityEstimate, max_eq_right hz, min_eq_right (le_of_not_gt hhigh)]

theorem nonneg_sq_distance_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ^ 2 ≤ |a ^ 2 - b ^ 2| := by
  rw [sq_abs]
  by_cases hab : a ≤ b
  · rw [abs_of_nonpos (by nlinarith : a ^ 2 - b ^ 2 ≤ 0)]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hab)]
  · have hba : b ≤ a := (lt_of_not_ge hab).le
    rw [abs_of_nonneg (by nlinarith : 0 ≤ a ^ 2 - b ^ 2)]
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hba)]

/-- Probability accuracy epsilon squared gives modulus accuracy epsilon.
The square root is applied to the probability estimate, never to an assumed
amplitude estimate or to an unclipped negative number. -/
theorem modulusEstimate_error {G : GateLibrary} {n : ℕ} (c : Circuit G n)
    (x y : Bits n) (z : ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ‖z - (probability c x y : ℂ)‖ ≤ ε ^ 2) :
    |modulusEstimate z - modulus c x y| ≤ ε := by
  have hprob := (probabilityEstimate_error (probability_nonneg c x y)
    (probability_le_one c x y) z).trans herr
  have hsq := nonneg_sq_distance_le (Real.sqrt_nonneg (probabilityEstimate z))
    (modulus_nonneg c x y)
  rw [Real.sq_sqrt (probabilityEstimate_nonneg z)] at hsq
  change |probabilityEstimate z - (modulus c x y) ^ 2| ≤ ε ^ 2 at hprob
  change |modulusEstimate z - modulus c x y| ^ 2 ≤
    |probabilityEstimate z - (modulus c x y) ^ 2| at hsq
  have ha := abs_nonneg (modulusEstimate z - modulus c x y)
  nlinarith

section Probability

open MeasureTheory ProbabilityTheory MixtureSamplerBridge

local instance labelMeasurableSpace (n : ℕ) : MeasurableSpace (Label n) := ⊤
local instance labelMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (Label n) := ⟨fun _ => trivial⟩

theorem integral_circuit_empiricalMean {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n)
    (N : ℕ) (hN : 0 < N) :
    (∫ xs, empiricalMean (circuitEstimator V hG c x y) N xs
      ∂iidLaw (circuitSamplerPMF V hG c x y) N) = (probability c x y : ℂ) :=
  integral_pauli_empiricalMean V c (circuit_inFrame_isClifford V hG c) x y N hN

theorem circuit_complex_tail {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n)
    (N : ℕ) (hN : 0 < N) (η : ℝ) (hη : 0 ≤ η) :
    (iidLaw (circuitSamplerPMF V hG c x y) N).real
      {xs | η < ‖empiricalMean (circuitEstimator V hG c x y) N xs -
        (probability c x y : ℂ)‖} ≤ 4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) :=
  pauli_empiricalMean_tail V c (circuit_inFrame_isClifford V hG c) x y N hN η hη

theorem circuit_probability_tail {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n)
    (N : ℕ) (hN : 0 < N) (η : ℝ) (hη : 0 ≤ η) :
    (iidLaw (circuitSamplerPMF V hG c x y) N).real
      {xs | η < |probabilityEstimate (empiricalMean (circuitEstimator V hG c x y) N xs) -
        probability c x y|} ≤ 4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) := by
  have hsub :
      {xs : Fin N → Label n |
        η < |probabilityEstimate (empiricalMean (circuitEstimator V hG c x y) N xs) -
          probability c x y|} ⊆
      {xs | η < ‖empiricalMean (circuitEstimator V hG c x y) N xs -
        (probability c x y : ℂ)‖} := by
    intro xs hx
    exact lt_of_lt_of_le hx (probabilityEstimate_error (probability_nonneg c x y)
      (probability_le_one c x y) _)
  exact (measureReal_mono (μ := iidLaw (circuitSamplerPMF V hG c x y) N) hsub).trans
    (circuit_complex_tail V hG c x y N hN η hη)

theorem circuit_modulus_bad_subset {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n)
    (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    {xs : Fin N → Label n |
      ε < |modulusEstimate (empiricalMean (circuitEstimator V hG c x y) N xs) -
        modulus c x y|} ⊆
    {xs | ε ^ 2 < ‖empiricalMean (circuitEstimator V hG c x y) N xs -
      (probability c x y : ℂ)‖} := by
  intro xs hx
  by_contra hn
  exact (not_lt_of_ge (modulusEstimate_error c x y _ ε hε (le_of_not_gt hn))) hx

theorem circuit_modulus_tail {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n)
    (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 ≤ ε) :
    (iidLaw (circuitSamplerPMF V hG c x y) N).real
      {xs | ε < |modulusEstimate (empiricalMean (circuitEstimator V hG c x y) N xs) -
        modulus c x y|} ≤ 4 * Real.exp (-(N : ℝ) * ε ^ 4 / 8) := by
  have h := (measureReal_mono (μ := iidLaw (circuitSamplerPMF V hG c x y) N)
    (circuit_modulus_bad_subset V hG c x y N ε hε)).trans
      (circuit_complex_tail V hG c x y N hN (ε ^ 2) (sq_nonneg ε))
  have hp : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
  simpa only [hp] using h

theorem circuit_complex_sufficient_samples {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n)
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    (iidLaw (circuitSamplerPMF V hG c x y) (sufficientSamples η δ)).real
      {xs | η < ‖empiricalMean (circuitEstimator V hG c x y) (sufficientSamples η δ) xs -
        (probability c x y : ℂ)‖} ≤ δ := by
  unfold circuitSamplerPMF circuitEstimator pauliSamplerPMF pauliEstimator
  rw [probability_eq_pauli_overlap V c (circuit_inFrame_isClifford V hG c) x y,
    sampler_iidLaw_eq]
  exact mixture_estimator_sufficient_samples _ _ _ _
    (endpointCoordinates_unit V x) (endpointCoordinates_unit V y)
    (signedPhase_norm _ (circuit_inFrame_isClifford V hG c)) η δ hη hδ

theorem circuit_probability_sufficient_samples {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n)
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    (iidLaw (circuitSamplerPMF V hG c x y) (sufficientSamples η δ)).real
      {xs | η < |probabilityEstimate
          (empiricalMean (circuitEstimator V hG c x y) (sufficientSamples η δ) xs) -
        probability c x y|} ≤ δ := by
  apply le_trans (measureReal_mono (μ := iidLaw (circuitSamplerPMF V hG c x y)
    (sufficientSamples η δ)) ?_) (circuit_complex_sufficient_samples V hG c x y η δ hη hδ)
  intro xs hx
  exact lt_of_lt_of_le hx (probabilityEstimate_error (probability_nonneg c x y)
    (probability_le_one c x y) _)

theorem circuit_modulus_sufficient_samples {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (c : Circuit G n) (x y : Bits n)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (iidLaw (circuitSamplerPMF V hG c x y) (sufficientSamples (ε ^ 2) δ)).real
      {xs | ε < |modulusEstimate
          (empiricalMean (circuitEstimator V hG c x y) (sufficientSamples (ε ^ 2) δ) xs) -
        modulus c x y|} ≤ δ := by
  exact (measureReal_mono (μ := iidLaw (circuitSamplerPMF V hG c x y)
    (sufficientSamples (ε ^ 2) δ))
    (circuit_modulus_bad_subset V hG c x y (sufficientSamples (ε ^ 2) δ) ε hε.le)).trans
      (circuit_complex_sufficient_samples V hG c x y (ε ^ 2) δ (sq_pos_of_pos hε) hδ)

end Probability

/-! ## Degenerate native libraries and widths -/

theorem libraryCliffordIn_of_size_zero (G : GateLibrary) (hG : G.size = 0)
    (V : UnaryFrame) : LibraryCliffordIn G V := by
  intro g
  have hg := g.isLt
  omega

/-- A scalar native gate can be placed on any width, including zero. -/
theorem zero_arity_place_isClifford {n : ℕ} (p : Placement 0 n)
    {U : QubitMatrix 0} (hU : IsCliffordUnitary U) : IsCliffordUnitary (place p U) :=
  place_isCliffordUnitary p hU

/-- Width zero is an ordinary instance; its sole complete endpoint is kept. -/
theorem zero_width_native_probability_eq_pauli_overlap {G : GateLibrary}
    (V : UnaryFrame) (hG : LibraryCliffordIn G V) (c : Circuit G 0) (x y : Bits 0) :
    (probability c x y : ℂ) = overlap (endpointCoordinates V x) (endpointCoordinates V y)
      (circuitPhase V hG c) (circuitPermutation V hG c) :=
  native_probability_eq_pauli_overlap V hG c x y

theorem empty_circuit_native_probability {G : GateLibrary} (V : UnaryFrame)
    (hG : LibraryCliffordIn G V) {n : ℕ} (x y : Bits n) :
    overlap (endpointCoordinates V x) (endpointCoordinates V y)
      (circuitPhase V hG ([] : Circuit G n)) (circuitPermutation V hG []) =
      if y = x then 1 else 0 := by
  rw [← native_probability_eq_pauli_overlap, probability_nil]
  split_ifs <;> simp

end

end AdditiveDichotomyRebuild.CliffordCircuitEstimator
