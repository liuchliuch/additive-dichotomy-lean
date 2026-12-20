import AdditiveDichotomyRebuild.NativeInversePlacement
import AdditiveDichotomyRebuild.FreshCompressionRealization

/-!
# Fresh ancilla composition of actual positive native circuit words

Every output letter is an original `GateApplication G`, with its ordered
placement composed with an explicit wire injection. The exact placement and
word transport laws are proved from `AgreeOff`, not supplied as synthesis
or width-transport premises. Two circuits receive disjoint auxiliary wire
blocks, and their one complete final endpoint is exactly the product of
individual unnormalized endpoint blocks, with all complex phases retained.

List lengths and native gate call counts are exact. These constructions do
not assert an encoded classical bit-runtime, an unknown-phase controlled
operation, or a success-amplitude normalization.
-/

namespace AdditiveDichotomyRebuild.NativeFreshAncillaComposition

open GateSemantics FreshCompressionRealization WeakCompressionBounds
open scoped BigOperators Kronecker

noncomputable section

/-- Outside a composite placement means outside the outer register or
outside the inner placement within that register. -/
theorem agreeOff_trans_iff {k n m : ℕ} (p : Placement k n) (e : Placement n m)
    (y x : Bits m) :
    AgreeOff (p.trans e) y x ↔
      AgreeOff e y x ∧ AgreeOff p (restrict e y) (restrict e x) := by
  constructor
  · intro h
    constructor
    · intro w hw
      apply h w
      rintro ⟨i, hi⟩
      exact hw ⟨p i, hi⟩
    · intro w hw
      apply h (e w)
      rintro ⟨i, hi⟩
      exact hw ⟨i, e.injective hi⟩
  · rintro ⟨he, hp⟩ w hw
    by_cases hwe : w ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hwe
      apply hp j
      rintro ⟨i, rfl⟩
      exact hw ⟨i, rfl⟩
    · exact he w hwe

/-- Literal placement composes, including zero arities and arbitrary port
orders. No matrix-phase quotient is used. -/
theorem place_trans {k n m : ℕ} (p : Placement k n) (e : Placement n m)
    (U : QubitMatrix k) : place e (place p U) = place (p.trans e) U := by
  classical
  ext y x
  simp only [place, agreeOff_trans_iff]
  by_cases he : AgreeOff e y x <;>
    by_cases hp : AgreeOff p (restrict e y) (restrict e x) <;>
    simp only [he, hp, and_self, ite_true, ite_false, false_and, and_false]
  rfl

/-- Keep the gate identifier and its port order, changing only wire labels. -/
def transportApplication {G : GateLibrary} {n m : ℕ} (e : Placement n m)
    (a : GateApplication G n) : GateApplication G m :=
  ⟨a.gate, a.placement.trans e⟩

@[simp] theorem transportApplication_gate {G : GateLibrary} {n m : ℕ}
    (e : Placement n m) (a : GateApplication G n) :
    (transportApplication e a).gate = a.gate := rfl

@[simp] theorem transportApplication_matrix {G : GateLibrary} {n m : ℕ}
    (e : Placement n m) (a : GateApplication G n) :
    (transportApplication e a).matrix = place e a.matrix :=
  (place_trans a.placement e (G.matrix a.gate)).symm

/-- An actual positive word over the same fixed native gate library. -/
def transportCircuit {G : GateLibrary} {n m : ℕ} (e : Placement n m)
    (c : Circuit G n) : Circuit G m := c.map (transportApplication e)

@[simp] theorem transportCircuit_length {G : GateLibrary} {n m : ℕ}
    (e : Placement n m) (c : Circuit G n) :
    (transportCircuit e c).length = c.length := List.length_map _

/-- The complete full-register matrix is the literal identity-padded input
matrix. This is a theorem about evaluated original native words. -/
theorem evaluate_transportCircuit {G : GateLibrary} {n m : ℕ}
    (e : Placement n m) (c : Circuit G n) :
    evaluate (transportCircuit e c) = place e (evaluate c) := by
  induction c with
  | nil => simp [transportCircuit]
  | cons a c ih =>
      simp only [transportCircuit, List.map_cons, evaluate_cons] at *
      rw [ih, transportApplication_matrix, ← place_mul]

/-- Every gate occurrence, and therefore each gate type and native arity,
is retained exactly. -/
theorem transportCircuit_gate_list {G : GateLibrary} {n m : ℕ}
    (e : Placement n m) (c : Circuit G n) :
    (transportCircuit e c).map GateApplication.gate = c.map GateApplication.gate := by
  simp [transportCircuit, List.map_map, Function.comp_def]

/-- Literal per-native-gate call count, including repeated occurrences. -/
def calls {G : GateLibrary} {n : ℕ} (g : Fin G.size) (c : Circuit G n) : ℕ :=
  (c.map GateApplication.gate).count g

@[simp] theorem calls_transportCircuit {G : GateLibrary} {n m : ℕ}
    (e : Placement n m) (g : Fin G.size) (c : Circuit G n) :
    calls g (transportCircuit e c) = calls g c := by
  simp [calls, transportCircuit_gate_list]

/-- Native operator error survives width changes exactly, with no loss
that depends on register width or unused spectator bits. -/
theorem transportCircuit_error {G : GateLibrary} {n m : ℕ}
    (e : Placement n m) (c : Circuit G n) (U : QubitMatrix n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (evaluate (transportCircuit e c) - place e U)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (evaluate c - U)‖ := by
  rw [evaluate_transportCircuit, ← NativeInversePlacement.place_sub,
    NativeInversePlacement.norm_place]

/-- Actual contiguous bit splitting and joining. -/
def bitsEquiv (n m : ℕ) : Bits (n + m) ≃ Bits n × Bits m where
  toFun x := (fun i => x (Fin.castAdd m i), fun j => x (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  right_inv p := by
    ext i <;> simp

@[simp] theorem bitsEquiv_symm_apply {n m : ℕ} (x : Bits n) (a : Bits m) :
    (bitsEquiv n m).symm (x, a) = Fin.append x a := rfl

/-- The ambient register is data, then the first auxiliaries, then fresh
second auxiliaries. -/
def tripleBitsEquiv (n p q : ℕ) :
    Bits ((n + p) + q) ≃ Bits n × (Bits p × Bits q) :=
  ((bitsEquiv (n + p) q).trans
    (Equiv.prodCongr (bitsEquiv n p) (Equiv.refl (Bits q)))).trans
      (Equiv.prodAssoc (Bits n) (Bits p) (Bits q))

@[simp] theorem tripleBitsEquiv_symm_apply {n p q : ℕ}
    (x : Bits n) (a : Bits p) (b : Bits q) :
    (tripleBitsEquiv n p q).symm (x, (a, b)) = Fin.append (Fin.append x a) b := rfl

/-- First word uses its original wires and leaves the last block alone. -/
def firstWires (n p q : ℕ) : Placement (n + p) ((n + p) + q) := Fin.castAddEmb q

/-- Second word uses the original data followed by fresh auxiliaries,
skipping every first-word auxiliary wire. -/
def lastWires (n p q : ℕ) : Placement (n + q) ((n + p) + q) where
  toFun := Fin.append (fun i => Fin.castAdd q (Fin.castAdd p i)) (Fin.natAdd (n + p))
  inj' := by
    intro i j hij
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at hij
    all_goals
      apply Fin.ext
      have h := congrArg Fin.val hij
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h ⊢
      omega

@[simp] theorem lastWires_apply {n p q : ℕ} (i : Fin (n + q)) :
    lastWires n p q i =
      Fin.append (fun j => Fin.castAdd q (Fin.castAdd p j)) (Fin.natAdd (n + p)) i := rfl

@[simp] theorem restrict_firstWires {n p q : ℕ}
    (x : Bits n) (a : Bits p) (b : Bits q) :
    restrict (firstWires n p q) (Fin.append (Fin.append x a) b) = Fin.append x a := by
  funext i
  simp [restrict, firstWires]

@[simp] theorem restrict_lastWires {n p q : ℕ}
    (x : Bits n) (a : Bits p) (b : Bits q) :
    restrict (lastWires n p q) (Fin.append (Fin.append x a) b) = Fin.append x b := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
    simp only [restrict, lastWires_apply, Fin.append_left, Fin.append_right]

/-- The first word's spectators are exactly the second auxiliary block. -/
theorem agreeOff_firstWires {n p q : ℕ}
    (y x : Bits n) (a' a : Bits p) (b' b : Bits q) :
    AgreeOff (firstWires n p q) (Fin.append (Fin.append y a') b')
      (Fin.append (Fin.append x a) b) ↔ b' = b := by
  constructor
  · intro h
    funext j
    have hw : Fin.natAdd (n + p) j ∉ Set.range (firstWires n p q) := by
      rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      have hil := i.isLt
      simp only [firstWires, Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simpa using h _ hw
  · rintro rfl w hw
    induction w using Fin.addCases with
    | left i => exact False.elim (hw ⟨i, rfl⟩)
    | right j => simp

/-- The second word's spectators are exactly the first auxiliary block. -/
theorem agreeOff_lastWires {n p q : ℕ}
    (y x : Bits n) (a' a : Bits p) (b' b : Bits q) :
    AgreeOff (lastWires n p q) (Fin.append (Fin.append y a') b')
      (Fin.append (Fin.append x a) b) ↔ a' = a := by
  constructor
  · intro h
    funext j
    have hw : Fin.castAdd q (Fin.natAdd n j) ∉ Set.range (lastWires n p q) := by
      rintro ⟨i, hi⟩
      induction i using Fin.addCases <;>
        simp only [lastWires_apply, Fin.append_left, Fin.append_right] at hi
      · have := congrArg Fin.val hi
        rename_i i
        have hil := i.isLt
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      · have := congrArg Fin.val hi
        have hjl := j.isLt
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
    simpa using h _ hw
  · rintro rfl w hw
    induction w using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => exact False.elim (hw ⟨Fin.castAdd q i, by simp⟩)
      | right j => simp
    | right j => exact False.elim (hw ⟨Fin.natAdd n j, by simp⟩)

/-- Matrix in the explicit data/auxiliary product basis. -/
def splitMatrix {n p : ℕ} (U : QubitMatrix (n + p)) :
    Matrix (Bits n × Bits p) (Bits n × Bits p) ℂ :=
  Matrix.reindex (bitsEquiv n p) (bitsEquiv n p) U

/-- Matrix in the explicit data/first-auxiliary/second-auxiliary basis. -/
def tripleSplitMatrix {n p q : ℕ} (U : QubitMatrix ((n + p) + q)) :
    Matrix (Bits n × (Bits p × Bits q)) (Bits n × (Bits p × Bits q)) ℂ :=
  Matrix.reindex (tripleBitsEquiv n p q) (tripleBitsEquiv n p q) U

theorem tripleSplitMatrix_place_first {n p q : ℕ} (U : QubitMatrix (n + p)) :
    tripleSplitMatrix (place (firstWires n p q) U) =
      liftFirst (Q := Bits q) (splitMatrix U) := by
  classical
  ext ⟨y, a', b'⟩ ⟨x, a, b⟩
  simp only [tripleSplitMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    tripleBitsEquiv_symm_apply, place, agreeOff_firstWires, restrict_firstWires,
    liftFirst_apply]
  by_cases h : b' = b <;> simp [h, splitMatrix, Matrix.reindex_apply]

theorem tripleSplitMatrix_place_last {n p q : ℕ} (V : QubitMatrix (n + q)) :
    tripleSplitMatrix (place (lastWires n p q) V) =
      liftLast (P := Bits p) (splitMatrix V) := by
  classical
  ext ⟨y, a', b'⟩ ⟨x, a, b⟩
  simp only [tripleSplitMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    tripleBitsEquiv_symm_apply, place, agreeOff_lastWires, restrict_lastWires,
    liftLast_apply]
  by_cases h : a' = a <;> simp [h, splitMatrix, Matrix.reindex_apply]

/-- Chronological native concatenation with separate fresh auxiliary blocks.
No inverse gate, control construction, measurement or postselection is added. -/
def appendFreshCircuit {G : GateLibrary} {n p q : ℕ}
    (c : Circuit G (n + p)) (d : Circuit G (n + q)) : Circuit G ((n + p) + q) :=
  transportCircuit (firstWires n p q) c ++ transportCircuit (lastWires n p q) d

@[simp] theorem appendFreshCircuit_length {G : GateLibrary} {n p q : ℕ}
    (c : Circuit G (n + p)) (d : Circuit G (n + q)) :
    (appendFreshCircuit c d).length = c.length + d.length := by
  simp [appendFreshCircuit]

@[simp] theorem appendFreshCircuit_calls {G : GateLibrary} {n p q : ℕ}
    (g : Fin G.size) (c : Circuit G (n + p)) (d : Circuit G (n + q)) :
    calls g (appendFreshCircuit c d) = calls g c + calls g d := by
  simp [appendFreshCircuit, calls, List.map_append, transportCircuit_gate_list]

/-- Exact native-circuit realization of the abstract fresh-register matrix. -/
theorem evaluate_appendFreshCircuit {G : GateLibrary} {n p q : ℕ}
    (c : Circuit G (n + p)) (d : Circuit G (n + q)) :
    tripleSplitMatrix (evaluate (appendFreshCircuit c d)) =
      appendFresh (splitMatrix (evaluate c)) (splitMatrix (evaluate d)) := by
  rw [appendFreshCircuit, evaluate_append, evaluate_transportCircuit, evaluate_transportCircuit]
  change (Matrix.reindexAlgEquiv ℂ ℂ (tripleBitsEquiv n p q)) (_ * _) = _
  rw [map_mul]
  change tripleSplitMatrix (place (lastWires n p q) (evaluate d)) *
    tripleSplitMatrix (place (firstWires n p q) (evaluate c)) = _
  rw [tripleSplitMatrix_place_last, tripleSplitMatrix_place_first]
  rfl

/-- A general complete block allows different initial and final auxiliary
strings. It is not divided by a success amplitude. -/
def endpointMatrix {D A : Type*} (U : Matrix (D × A) (D × A) ℂ)
    (a b : A) : Matrix D D ℂ := fun y x => U (y, b) (x, a)

/-- The single final complete endpoint of the actual positive native word
is precisely the product of the two full complex endpoint matrices. -/
theorem endpoint_appendFreshCircuit {G : GateLibrary} {n p q : ℕ}
    (c : Circuit G (n + p)) (d : Circuit G (n + q))
    (a₁ b₁ : Bits p) (a₂ b₂ : Bits q) :
    endpointMatrix (tripleSplitMatrix (evaluate (appendFreshCircuit c d)))
      (a₁, a₂) (b₁, b₂) =
      endpointMatrix (splitMatrix (evaluate d)) a₂ b₂ *
        endpointMatrix (splitMatrix (evaluate c)) a₁ b₁ := by
  rw [evaluate_appendFreshCircuit]
  ext y x
  simp [endpointMatrix, appendFresh, Matrix.mul_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul]

/-- Same exact identity in the genuine Euclidean operator algebra used in
analytic clean-control error bounds. -/
theorem endpointOperator_appendFreshCircuit {G : GateLibrary} {n p q : ℕ}
    (c : Circuit G (n + p)) (d : Circuit G (n + q))
    (a₁ b₁ : Bits p) (a₂ b₂ : Bits q) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (endpointMatrix
      (tripleSplitMatrix (evaluate (appendFreshCircuit c d))) (a₁, a₂) (b₁, b₂)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (endpointMatrix (splitMatrix (evaluate d)) a₂ b₂) *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (endpointMatrix (splitMatrix (evaluate c)) a₁ b₁) := by
  rw [endpoint_appendFreshCircuit, map_mul]

/-- Every amplitude on the left is one complete native circuit entry. -/
theorem complete_amplitude_appendFreshCircuit {G : GateLibrary} {n p q : ℕ}
    (c : Circuit G (n + p)) (d : Circuit G (n + q))
    (a₁ b₁ : Bits p) (a₂ b₂ : Bits q) (x y : Bits n) :
    amplitude (appendFreshCircuit c d)
      (Fin.append (Fin.append x a₁) a₂) (Fin.append (Fin.append y b₁) b₂) =
      ∑ z : Bits n, amplitude d (Fin.append z a₂) (Fin.append y b₂) *
        amplitude c (Fin.append x a₁) (Fin.append z b₁) := by
  have h := congrFun (congrFun (endpoint_appendFreshCircuit c d a₁ b₁ a₂ b₂) y) x
  simpa only [endpointMatrix, tripleSplitMatrix, splitMatrix, Matrix.reindex_apply,
    Matrix.submatrix_apply, tripleBitsEquiv_symm_apply, bitsEquiv_symm_apply,
    Matrix.mul_apply, amplitude] using h

/-- Full wire permutations have no spectators. -/
theorem place_equiv_apply {n m : ℕ} (e : Fin n ≃ Fin m) (U : QubitMatrix n)
    (y x : Bits m) : place e.toEmbedding U y x =
      U (restrict e.toEmbedding y) (restrict e.toEmbedding x) := by
  classical
  have h : AgreeOff e.toEmbedding y x := by
    intro w hw
    exact False.elim (hw ⟨e.symm w, e.apply_symm_apply w⟩)
  simp only [place, ite_eq_left h]

/-- Only associativity of width notation is changed, by an actual native
wire-label transport that preserves the two auxiliary blocks. -/
def appendFreshGrouped {G : GateLibrary} {n p q : ℕ}
    (c : Circuit G (n + p)) (d : Circuit G (n + q)) : Circuit G (n + (p + q)) :=
  transportCircuit (finCongr (Nat.add_assoc n p q)).toEmbedding (appendFreshCircuit c d)

@[simp] theorem appendFreshGrouped_length {G : GateLibrary} {n p q : ℕ}
    (c : Circuit G (n + p)) (d : Circuit G (n + q)) :
    (appendFreshGrouped c d).length = c.length + d.length := by
  simp [appendFreshGrouped]

@[simp] theorem appendFreshGrouped_calls {G : GateLibrary} {n p q : ℕ}
    (g : Fin G.size) (c : Circuit G (n + p)) (d : Circuit G (n + q)) :
    calls g (appendFreshGrouped c d) = calls g c + calls g d := by
  simp [appendFreshGrouped]

/-- A complete grouped computational endpoint is the same explicit full
bitstring after width reassociation. -/
theorem complete_amplitude_appendFreshGrouped {G : GateLibrary} {n p q : ℕ}
    (c : Circuit G (n + p)) (d : Circuit G (n + q))
    (a₁ b₁ : Bits p) (a₂ b₂ : Bits q) (x y : Bits n) :
    amplitude (appendFreshGrouped c d)
      (Fin.append x (Fin.append a₁ a₂)) (Fin.append y (Fin.append b₁ b₂)) =
      ∑ z : Bits n, amplitude d (Fin.append z a₂) (Fin.append y b₂) *
        amplitude c (Fin.append x a₁) (Fin.append z b₁) := by
  unfold amplitude appendFreshGrouped
  rw [evaluate_transportCircuit, place_equiv_apply]
  have hi : restrict (finCongr (Nat.add_assoc n p q)).toEmbedding
      (Fin.append x (Fin.append a₁ a₂)) = Fin.append (Fin.append x a₁) a₂ :=
    (Fin.append_assoc x a₁ a₂).symm
  have ho : restrict (finCongr (Nat.add_assoc n p q)).toEmbedding
      (Fin.append y (Fin.append b₁ b₂)) = Fin.append (Fin.append y b₁) b₂ :=
    (Fin.append_assoc y b₁ b₂).symm
  rw [hi, ho]
  exact complete_amplitude_appendFreshCircuit c d a₁ b₁ a₂ b₂ x y

/-- The recursive compiler-facing factorization uses one contiguous total
auxiliary register and records its complete input and output strings. -/
theorem endpoint_appendFreshGrouped {G : GateLibrary} {n p q : ℕ}
    (c : Circuit G (n + p)) (d : Circuit G (n + q))
    (a₁ b₁ : Bits p) (a₂ b₂ : Bits q) :
    endpointMatrix (splitMatrix (evaluate (appendFreshGrouped c d)))
      (Fin.append a₁ a₂) (Fin.append b₁ b₂) =
      endpointMatrix (splitMatrix (evaluate d)) a₂ b₂ *
        endpointMatrix (splitMatrix (evaluate c)) a₁ b₁ := by
  ext y x
  exact complete_amplitude_appendFreshGrouped c d a₁ b₁ a₂ b₂ x y

/-- A native clean candidate stores its actual positive circuit and every
auxiliary endpoint bit, not an abstract endpoint realization promise. -/
structure NativeBlock (G : GateLibrary) (n : ℕ) where
  auxiliary : ℕ
  circuit : Circuit G (n + auxiliary)
  input : Bits auxiliary
  output : Bits auxiliary

namespace NativeBlock

variable {G : GateLibrary} {n : ℕ}

def block (c : NativeBlock G n) : QubitMatrix n :=
  endpointMatrix (splitMatrix (evaluate c.circuit)) c.input c.output

def operator (c : NativeBlock G n) : Operator (Bits n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) c.block

def length (c : NativeBlock G n) : ℕ := c.circuit.length

def identity (G : GateLibrary) (n : ℕ) : NativeBlock G n where
  auxiliary := 0
  circuit := []
  input := Fin.elim0
  output := Fin.elim0

@[simp] theorem block_identity : (identity G n).block = 1 := by
  have h : splitMatrix (1 : QubitMatrix (n + 0)) =
      (1 : Matrix (Bits n × Bits 0) (Bits n × Bits 0) ℂ) :=
    (Matrix.reindexAlgEquiv ℂ ℂ (bitsEquiv n 0)).map_one
  unfold block identity
  simp only [evaluate_nil, h]
  ext y x
  simp [endpointMatrix, Matrix.one_apply]

/-- Concatenate actual words after assigning disjoint fresh auxiliary wires. -/
def thenFresh (c d : NativeBlock G n) : NativeBlock G n where
  auxiliary := c.auxiliary + d.auxiliary
  circuit := appendFreshGrouped c.circuit d.circuit
  input := Fin.append c.input d.input
  output := Fin.append c.output d.output

@[simp] theorem thenFresh_auxiliary (c d : NativeBlock G n) :
    (c.thenFresh d).auxiliary = c.auxiliary + d.auxiliary := rfl

@[simp] theorem thenFresh_length (c d : NativeBlock G n) :
    (c.thenFresh d).length = c.length + d.length := by
  exact appendFreshGrouped_length c.circuit d.circuit

@[simp] theorem thenFresh_calls (c d : NativeBlock G n) (g : Fin G.size) :
    calls g (c.thenFresh d).circuit = calls g c.circuit + calls g d.circuit := by
  exact appendFreshGrouped_calls g c.circuit d.circuit

@[simp] theorem thenFresh_block (c d : NativeBlock G n) :
    (c.thenFresh d).block = d.block * c.block :=
  endpoint_appendFreshGrouped c.circuit d.circuit c.input c.output d.input d.output

@[simp] theorem thenFresh_operator (c d : NativeBlock G n) :
    (c.thenFresh d).operator = d.operator * c.operator := by
  simp only [operator, thenFresh_block, map_mul]

/-- Every repeat is an actual circuit on data plus a new copy of all the
primitive block's auxiliary wires. Previous auxiliary wires are spectators. -/
def repeatFresh (c : NativeBlock G n) : ℕ → NativeBlock G n
  | 0 => identity G n
  | M + 1 => (repeatFresh c M).thenFresh c

@[simp] theorem repeatFresh_auxiliary (c : NativeBlock G n) (M : ℕ) :
    (c.repeatFresh M).auxiliary = M * c.auxiliary := by
  induction M with
  | zero => simp [repeatFresh, identity]
  | succ M ih => simp only [repeatFresh, thenFresh_auxiliary, ih, Nat.succ_mul]

@[simp] theorem repeatFresh_length (c : NativeBlock G n) (M : ℕ) :
    (c.repeatFresh M).length = M * c.length := by
  induction M with
  | zero => simp [repeatFresh, identity, length]
  | succ M ih => simp only [repeatFresh, thenFresh_length, ih, Nat.succ_mul]

@[simp] theorem repeatFresh_calls (c : NativeBlock G n) (g : Fin G.size) (M : ℕ) :
    calls g (c.repeatFresh M).circuit = M * calls g c.circuit := by
  induction M with
  | zero => simp [repeatFresh, identity, calls]
  | succ M ih => simp only [repeatFresh, thenFresh_calls, ih, Nat.succ_mul]

/-- One final complete endpoint of the repeated actual native circuit is
exactly the power of the primitive unnormalized endpoint matrix. -/
@[simp] theorem repeatFresh_block (c : NativeBlock G n) (M : ℕ) :
    (c.repeatFresh M).block = c.block ^ M := by
  induction M with
  | zero => exact block_identity
  | succ M ih => simp only [repeatFresh, thenFresh_block, ih, pow_succ']

@[simp] theorem repeatFresh_operator (c : NativeBlock G n) (M : ℕ) :
    (c.repeatFresh M).operator = c.operator ^ M := by
  simp only [operator, repeatFresh_block, map_pow]

/-- An arbitrary finite chronological schedule, with each occurrence given
fresh auxiliary wires even if the same primitive block appears repeatedly. -/
def compose : List (NativeBlock G n) → NativeBlock G n
  | [] => identity G n
  | c :: cs => c.thenFresh (compose cs)

@[simp] theorem compose_auxiliary (cs : List (NativeBlock G n)) :
    (compose cs).auxiliary = (cs.map NativeBlock.auxiliary).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [compose, thenFresh_auxiliary, ih, List.map_cons, List.sum_cons]

@[simp] theorem compose_length (cs : List (NativeBlock G n)) :
    (compose cs).length = (cs.map NativeBlock.length).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [compose, thenFresh_length, ih, List.map_cons, List.sum_cons]

@[simp] theorem compose_calls (cs : List (NativeBlock G n)) (g : Fin G.size) :
    calls g (compose cs).circuit = (cs.map (fun c => calls g c.circuit)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [compose, thenFresh_calls, ih, List.map_cons, List.sum_cons]

/-- Reverse is required because original native lists are chronological. -/
theorem compose_block (cs : List (NativeBlock G n)) :
    (compose cs).block = (cs.reverse.map NativeBlock.block).prod := by
  induction cs with
  | nil => exact block_identity
  | cons c cs ih => simp [compose, thenFresh_block, ih]

/-- The repeated description is still an ordinary positive native circuit,
so unitarity follows from the original gate semantics at its actual width. -/
theorem compose_isUnitary (cs : List (NativeBlock G n)) :
    IsUnitary (evaluate (compose cs).circuit) := evaluate_isUnitary _

end NativeBlock

end
end AdditiveDichotomyRebuild.NativeFreshAncillaComposition
