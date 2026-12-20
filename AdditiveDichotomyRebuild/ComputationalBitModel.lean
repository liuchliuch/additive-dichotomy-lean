import AdditiveDichotomyRebuild.GateSemantics
import Mathlib.Computability.TuringMachine.Computable

/-!
# Explicit binary input and classical resource model

The alphabet is `Bool`. All numbers in circuit descriptions are ordinary
binary naturals, with an explicit self-delimiting framing. Validity checks
include complete endpoints and ordered, distinct, in-range ports. The gate
library is fixed and is not serialized with the circuit.

Classical computation below uses Mathlib's actual stack-machine operational
semantics. Unlike the bare `FinTM2` bundle, we require *every* stack alphabet
to be finite. No real-number or algebraic-number arithmetic oracle occurs.
This file supplies definitions and elementary encoding theorems, not the
polynomial-time estimator or clean compiler promised by the paper.
-/
namespace AdditiveDichotomyRebuild.ComputationalBitModel

open GateSemantics
open scoped BigOperators

abbrev Binary := List Bool

/-- Payload bits are escaped as `false,b`; `true` terminates the block. -/
def block : Binary → Binary
  | [] => [true]
  | b :: bs => false :: b :: block bs

def readBlock : Binary → Option (Binary × Binary)
  | [] => none
  | true :: tail => some ([], tail)
  | false :: [] => none
  | false :: b :: tail => (readBlock tail).map fun p => (b :: p.1, p.2)

@[simp] theorem readBlock_block_append (bs tail : Binary) :
    readBlock (block bs ++ tail) = some (bs, tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [block, readBlock, ih]

@[simp] theorem length_block (bs : Binary) : (block bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [block, ih]; omega

/-- A prefix codec has a proved streaming left inverse. -/
structure Codec (α : Type) where
  put : α → Binary
  get : Binary → Option (α × Binary)
  get_put : ∀ a tail, get (put a ++ tail) = some (a, tail)

attribute [simp] Codec.get_put

def Codec.decode {α : Type} (c : Codec α) (bits : Binary) : Option α := do
  let (a, tail) ← c.get bits
  if tail = [] then some a else none

@[simp] theorem Codec.decode_put {α : Type} (c : Codec α) (a : α) :
    c.decode (c.put a) = some a := by
  have h := c.get_put a []
  simp only [List.append_nil] at h
  simp [Codec.decode, h]

theorem Codec.put_injective {α : Type} (c : Codec α) : Function.Injective c.put := by
  intro a b h
  have := congrArg c.decode h
  simpa using this

def binaryCodec : Codec Binary where
  put := block
  get := readBlock
  get_put := readBlock_block_append

def natCodec : Codec ℕ where
  put n := block (Computability.encodeNat n)
  get bits := (readBlock bits).map fun p => (Computability.decodeNat p.1, p.2)
  get_put n tail := by simp

def Codec.pair {α β : Type} (ca : Codec α) (cb : Codec β) : Codec (α × β) where
  put p := ca.put p.1 ++ cb.put p.2
  get bits := do
    let (a, rest) ← ca.get bits
    let (b, tail) ← cb.get rest
    pure ((a, b), tail)
  get_put p tail := by simp [List.append_assoc]

def readMany {α : Type} (c : Codec α) : ℕ → Binary → Option (List α × Binary)
  | 0, bits => some ([], bits)
  | n + 1, bits => do
    let (a, rest) ← c.get bits
    let (as, tail) ← readMany c n rest
    pure (a :: as, tail)

@[simp] theorem readMany_put {α : Type} (c : Codec α) (as : List α) (tail : Binary) :
    readMany c as.length (as.flatMap c.put ++ tail) = some (as, tail) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [readMany, List.append_assoc, ih]

def Codec.list {α : Type} (c : Codec α) : Codec (List α) where
  put as := natCodec.put as.length ++ as.flatMap c.put
  get bits := do
    let (n, rest) ← natCodec.get bits
    readMany c n rest
  get_put as tail := by simp [List.append_assoc]

/-- Gate indices and the ordered port list, without validity proofs. -/
abbrev RawApplication := ℕ × List ℕ

/-- Width, complete input, complete output, and chronological gate list. -/
abbrev RawInstance := ℕ × Binary × Binary × List RawApplication

def rawCodec : Codec RawInstance :=
  natCodec.pair (binaryCodec.pair (binaryCodec.pair
    ((natCodec.pair natCodec.list).list)))

/-- Only arities and the finite number of gates enter syntax checks. -/
structure Signature where
  size : ℕ
  arity : Fin size → ℕ

def nativeSignature (G : GateLibrary) : Signature := ⟨G.size, G.arity⟩

def RawApplication.Valid (S : Signature) (n : ℕ) (a : RawApplication) : Prop :=
  ∃ h : a.1 < S.size,
    a.2.length = S.arity ⟨a.1, h⟩ ∧ a.2.Nodup ∧ ∀ w ∈ a.2, w < n

instance (S : Signature) (n : ℕ) (a : RawApplication) :
    Decidable (a.Valid S n) := by
  unfold RawApplication.Valid
  infer_instance

def RawInstance.Valid (S : Signature) (r : RawInstance) : Prop :=
  r.2.1.length = r.1 ∧ r.2.2.1.length = r.1 ∧
    ∀ a ∈ r.2.2.2, a.Valid S r.1

instance (S : Signature) (r : RawInstance) : Decidable (r.Valid S) := by
  unfold RawInstance.Valid
  infer_instance

/-- Invalid encodings are excluded by a decidable syntactic predicate. -/
abbrev Instance (S : Signature) := {r : RawInstance // r.Valid S}

def encodeInstance {S : Signature} (i : Instance S) : Binary := rawCodec.put i.val

def decodeInstance (S : Signature) (bits : Binary) : Option (Instance S) := do
  let r ← rawCodec.decode bits
  if h : r.Valid S then some ⟨r, h⟩ else none

@[simp] theorem decode_encode_instance {S : Signature} (i : Instance S) :
    decodeInstance S (encodeInstance i) = some i := by
  rcases i with ⟨r, h⟩
  simp [decodeInstance, encodeInstance, h]

theorem encodeInstance_injective (S : Signature) :
    Function.Injective (@encodeInstance S) := by
  intro a b h
  exact Subtype.ext (rawCodec.put_injective h)

/-- A checked placement is an actual injection, preserving list order. -/
def RawApplication.placement {S : Signature} {n : ℕ} (a : RawApplication)
    (h : a.Valid S n) : Placement (S.arity ⟨a.1, h.choose⟩) n where
  toFun j := ⟨a.2[j.val]'(by have := h.choose_spec.1; omega),
    h.choose_spec.2.2 _ (List.getElem_mem _)⟩
  inj' := by
    intro i j hij
    apply Fin.ext
    apply (List.Nodup.getElem_inj_iff h.choose_spec.2.1).mp
    exact congrArg Fin.val hij

/-- Convert a validated symbolic application to the existing matrix semantics. -/
def RawApplication.toNative {G : GateLibrary} {n : ℕ} (a : RawApplication)
    (h : a.Valid (nativeSignature G) n) : GateApplication G n where
  gate := ⟨a.1, h.choose⟩
  placement := a.placement h

def Instance.width {S : Signature} (i : Instance S) : ℕ := i.val.1

def Instance.input {S : Signature} (i : Instance S) : Bits i.width :=
  fun j => if i.val.2.1[j.val]'(by have h := i.property.1; have hj := j.isLt; change j.val < i.val.1 at hj; omega)
    then 1 else 0

def Instance.output {S : Signature} (i : Instance S) : Bits i.width :=
  fun j => if i.val.2.2.1[j.val]'(by have h := i.property.2.1; have hj := j.isLt; change j.val < i.val.1 at hj; omega)
    then 1 else 0

def Instance.circuit {G : GateLibrary} (i : Instance (nativeSignature G)) :
    Circuit G i.width :=
  i.val.2.2.2.attach.map fun a => a.val.toNative (i.property.2.2 a.val a.property)

noncomputable def Instance.amplitude {G : GateLibrary} (i : Instance (nativeSignature G)) : ℂ :=
  GateSemantics.amplitude i.circuit i.input i.output

noncomputable def Instance.modulus {G : GateLibrary} (i : Instance (nativeSignature G)) : ℝ :=
  ‖i.amplitude‖

noncomputable def Instance.probability {G : GateLibrary} (i : Instance (nativeSignature G)) : ℝ :=
  i.modulus ^ 2

@[simp] theorem Instance.probability_eq_modulus_sq {G : GateLibrary}
    (i : Instance (nativeSignature G)) : i.probability = i.modulus ^ 2 := rfl

@[simp] theorem Instance.amplitude_eq_native {G : GateLibrary}
    (i : Instance (nativeSignature G)) :
    i.amplitude = evaluate i.circuit i.output i.input := rfl

/-- Both full endpoint strings are charged in the bit input length. -/
theorem width_le_encoding_length {S : Signature} (i : Instance S) :
    i.width ≤ (encodeInstance i).length := by
  have hx := i.property.1
  simp only [encodeInstance, rawCodec, Codec.pair, Codec.list, binaryCodec,
    List.length_append, length_block]
  change i.val.1 ≤ _
  omega

/-- The input alphabet and output alphabet are Boolean, and *all* working
alphabets are finite. Since states, labels and each label's statement are
also finite, a label transition has a fixed finite bit cost. -/
structure BitMachine where
  machine : Turing.TM2ComputableAux Bool Bool
  finiteAlphabet : ∀ k, Finite (machine.tm.Γ k)

/-- This is the actual step relation, not a field asserting an unspecified
algorithm is efficient. Halting outputs have no residual work stacks. -/
abbrev BitMachine.OutputsWithin (M : BitMachine) (input output : Binary) (t : ℕ) :=
  Turing.TM2OutputsInTime M.machine.tm
    (input.map M.machine.inputAlphabet.invFun)
    (some (output.map M.machine.outputAlphabet.invFun)) t

/-- A single machine on all bitstrings, with one polynomial step bound. -/
def BitPolyTime (f : Binary → Binary) : Prop :=
  ∃ (M : BitMachine) (p : Polynomial ℕ),
    ∀ x, Nonempty (M.OutputsWithin x (f x) (p.eval x.length))

/-- Sanity witness: the resource class is inhabited by a real halting machine. -/
theorem bitPolyTime_id : BitPolyTime id := by
  refine ⟨⟨(Turing.idComputableInPolyTime (id : Binary → Binary)).toTM2ComputableAux,
    fun _ => by change Finite Bool; infer_instance⟩, 1, ?_⟩
  intro x
  exact ⟨(Turing.idComputableInPolyTime (id : Binary → Binary)).outputsFun x⟩

/-- Uniform seeds represent exactly `m` independent fair coin tosses. -/
abbrev Seed (m : ℕ) := Fin m → Bool

def seedBits {m : ℕ} (s : Seed m) : Binary := List.ofFn s

/-- Exact finite counting probability; no random or real arithmetic oracle. -/
noncomputable def fairProbability (m : ℕ) (event : Seed m → Prop) : ℝ := by
  classical
  exact (Fintype.card {s : Seed m // event s} : ℝ) / 2 ^ m

@[simp] theorem fairProbability_true (m : ℕ) : fairProbability m (fun _ => True) = 1 := by
  classical
  simp [fairProbability, Seed, Fintype.card_subtype_true]

/-- A dyadic numerical output, encoded as a sign, binary numerator and binary
exponent. Its real interpretation is specification-only, never a machine input. -/
abbrev Dyadic := Bool × ℕ × ℕ

def dyadicCodec : Codec Dyadic :=
  { put := fun d => binaryCodec.put [d.1] ++ (natCodec.pair natCodec).put d.2
    get := fun bits => do
      let (sign, rest) ← binaryCodec.get bits
      let (d, tail) ← (natCodec.pair natCodec).get rest
      match sign with
      | [s] => some ((s, d), tail)
      | _ => none
    get_put := by intro d tail; simp [List.append_assoc] }

noncomputable def Dyadic.value (d : Dyadic) : ℝ :=
  (if d.1 then -1 else 1) * (d.2.1 : ℝ) / 2 ^ d.2.2

/-- Accuracy `1/(a+1)` and failure probability `2^(-(s+1))` are requested
using unary `a,s`. Hence polynomial time in the request length is polynomial
in inverse accuracy and log inverse failure, not in log inverse accuracy. -/
def estimationRequest (instanceBits : Binary) (a s : ℕ) : Binary :=
  (binaryCodec.pair (binaryCodec.pair binaryCodec)).put
    (instanceBits, List.replicate a true, List.replicate s true)

@[simp] theorem length_estimationRequest (bits : Binary) (a s : ℕ) :
    (estimationRequest bits a s).length = 2 * bits.length + 2 * a + 2 * s + 3 := by
  simp [estimationRequest, Codec.pair, binaryCodec, length_block]
  omega

/-- Bounded-coin randomized bit computation. One deterministic machine must
halt for every seed. The polynomial coin count is explicit and depends only
on the request length; there are no unbounded exact-sampling loops. -/
structure RandomizedBitAlgorithm where
  machine : BitMachine
  time : Polynomial ℕ
  coins : Polynomial ℕ
  output : (x : Binary) → Seed (coins.eval x.length) → Binary
  runs : ∀ x seed, Nonempty (machine.OutputsWithin
    ((binaryCodec.pair binaryCodec).put (x, seedBits seed))
    (output x seed) (time.eval x.length))

/-- Function-estimation semantics on the valid complete native inputs.
Malformed outputs count as failure. The predicate expands to a finite
machine, finite seed counting, and polynomial bit-step bounds. -/
def AdditiveFBPP {S : Signature} (f : Instance S → ℝ) : Prop :=
  ∃ A : RandomizedBitAlgorithm, ∀ (i : Instance S) (a s : ℕ),
    let req := estimationRequest (encodeInstance i) a s
    1 - (1 / (2 : ℝ) ^ (s + 1)) ≤
      fairProbability (A.coins.eval req.length) (fun seed =>
        ∃ d : Dyadic, dyadicCodec.decode (A.output req seed) = some d ∧
          |d.value - f i| ≤ 1 / ((a : ℝ) + 1))

/-- A promise problem is explicitly a pair of disjoint sets of bitstrings. -/
structure PromiseProblem where
  yes : Binary → Prop
  no : Binary → Prop
  disjoint : ∀ x, ¬ (yes x ∧ no x)

/-- Karp reductions use an actual deterministic polynomial-time bit machine. -/
def ManyOneReduction (P Q : PromiseProblem) : Prop :=
  ∃ f : Binary → Binary, BitPolyTime f ∧
    (∀ x, P.yes x → Q.yes (f x)) ∧ (∀ x, P.no x → Q.no (f x))

theorem manyOneReduction_refl (P : PromiseProblem) : ManyOneReduction P P :=
  ⟨id, bitPolyTime_id, fun _ h => h, fun _ h => h⟩

end AdditiveDichotomyRebuild.ComputationalBitModel
