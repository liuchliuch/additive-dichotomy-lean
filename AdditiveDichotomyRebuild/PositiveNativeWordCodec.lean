import AdditiveDichotomyRebuild.PositiveWordSubstitution
import AdditiveDichotomyRebuild.BinaryNativeApplicationParserStream
import AdditiveDichotomyRebuild.BinaryFiniteLocalPermutationCircuit
import Mathlib.Data.Fintype.Pi

/-! Exact finite alphabets for original placed native gates and signed native
words. Only the finite codebook is compiled classically. Runtime decoding
reads an escaped payload and scans that fixed table by Boolean word equality.
Gate indices, ordered ports, and the inverse flag are retained literally. -/
namespace AdditiveDichotomyRebuild.PositiveNativeWordCodec

open GateSemantics PositiveWordSubstitution ComputationalBitModel
open BinaryNativeApplicationParser (rawApplicationCodec)

/-- The original gate number and every ordered port, including arity zero. -/
def rawApplication {G : GateLibrary} {n : ℕ} (a : GateApplication G n) : RawApplication :=
  (a.gate.val, List.ofFn (fun i => (a.placement i).val))

theorem rawApplication_injective (G : GateLibrary) (n : ℕ) :
    Function.Injective (@rawApplication G n) := by
  rintro ⟨g, p⟩ ⟨h, q⟩ he
  have hg : g = h := Fin.ext (congrArg Prod.fst he)
  subst h
  have hp : p = q := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    have hports := congrArg Prod.snd he
    exact congrFun (List.ofFn_injective hports) i
  subst q
  rfl

/-- This payload is exactly the existing native application serialization. -/
def applicationPayload {G : GateLibrary} {n : ℕ} (a : GateApplication G n) : Binary :=
  rawApplicationCodec.put (rawApplication a)

theorem applicationPayload_injective (G : GateLibrary) (n : ℕ) :
    Function.Injective (@applicationPayload G n) :=
  rawApplicationCodec.put_injective.comp (rawApplication_injective G n)

/-- A signed payload starts with the escaped one-bit adjoint flag. -/
def signedApplicationPayload {G : GateLibrary} {n : ℕ} (a : SignedApplication G n) : Binary :=
  (binaryCodec.pair rawApplicationCodec).put ([a.inverse], rawApplication a.application)

theorem signedApplicationPayload_injective (G : GateLibrary) (n : ℕ) :
    Function.Injective (@signedApplicationPayload G n) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ he
  have h := (binaryCodec.pair rawApplicationCodec).put_injective he
  have hab := rawApplication_injective G n (congrArg Prod.snd h)
  change a = b at hab
  have hst : s = t := by simpa using congrArg Prod.fst h
  subst b
  subst t
  rfl

/-- No gate can be listed without an actual embedding of all its ports. -/
def applicationEquiv (G : GateLibrary) (n : ℕ) :
    GateApplication G n ≃ (g : Fin G.size) × Placement (G.arity g) n where
  toFun a := ⟨a.gate, a.placement⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance applicationFintype (G : GateLibrary) (n : ℕ) :
    Fintype (GateApplication G n) :=
  Fintype.ofEquiv ((g : Fin G.size) × Placement (G.arity g) n) (applicationEquiv G n).symm

def signedApplicationEquiv (G : GateLibrary) (n : ℕ) :
    SignedApplication G n ≃ GateApplication G n × Bool where
  toFun a := (a.application, a.inverse)
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance signedApplicationFintype (G : GateLibrary) (n : ℕ) :
    Fintype (SignedApplication G n) :=
  Fintype.ofEquiv (GateApplication G n × Bool) (signedApplicationEquiv G n).symm

/-- The whole finite table is fixed before any runtime input is read. -/
noncomputable def applicationAlphabet (G : GateLibrary) (n : ℕ) : List (GateApplication G n) :=
  by classical exact (Finset.univ : Finset (GateApplication G n)).toList

noncomputable def signedApplicationAlphabet (G : GateLibrary) (n : ℕ) :
    List (SignedApplication G n) :=
  by classical exact (Finset.univ : Finset (SignedApplication G n)).toList

@[simp] theorem mem_applicationAlphabet (G : GateLibrary) (n : ℕ) (a : GateApplication G n) :
    a ∈ applicationAlphabet G n := by classical simp [applicationAlphabet]

@[simp] theorem mem_signedApplicationAlphabet (G : GateLibrary) (n : ℕ)
    (a : SignedApplication G n) : a ∈ signedApplicationAlphabet G n := by
  classical simp [signedApplicationAlphabet]

/-- Runtime lookup compares only finite Boolean lists; it never chooses a
new mathematical letter from the input. Empty tables always reject. -/
def lookup {α : Type} (payload : α → Binary) : List α → Binary → Option α
  | [], _ => none
  | a :: alphabet, bits => if payload a = bits then some a else lookup payload alphabet bits

theorem lookup_payload {α : Type} (payload : α → Binary) (hinj : Function.Injective payload)
    (alphabet : List α) (a : α) (ha : a ∈ alphabet) :
    lookup payload alphabet (payload a) = some a := by
  induction alphabet with
  | nil => simp at ha
  | cons b alphabet ih =>
    by_cases h : payload b = payload a
    · rw [lookup, if_pos h, hinj h]
    · rw [lookup, if_neg h]
      apply ih
      rcases List.mem_cons.mp ha with hab | ha
      · exact (h (congrArg payload hab.symm)).elim
      · exact ha

/-- One escaped codebook payload is a prefix codec even when the alphabet is empty. -/
def tableCodec {α : Type} (alphabet : List α) (payload : α → Binary)
    (hinj : Function.Injective payload) (hall : ∀ a, a ∈ alphabet) : Codec α where
  put a := block (payload a)
  get bits := do
    let (item, tail) ← readBlock bits
    let a ← lookup payload alphabet item
    pure (a, tail)
  get_put a tail := by simp [lookup_payload payload hinj alphabet a (hall a)]

noncomputable def applicationCodec (G : GateLibrary) (n : ℕ) : Codec (GateApplication G n) :=
  tableCodec (applicationAlphabet G n) applicationPayload (applicationPayload_injective G n)
    (mem_applicationAlphabet G n)

noncomputable def signedApplicationCodec (G : GateLibrary) (n : ℕ) :
    Codec (SignedApplication G n) :=
  tableCodec (signedApplicationAlphabet G n) signedApplicationPayload
    (signedApplicationPayload_injective G n) (mem_signedApplicationAlphabet G n)

noncomputable def circuitCodec (G : GateLibrary) (n : ℕ) : Codec (Circuit G n) :=
  (applicationCodec G n).list

noncomputable def signedWordCodec (G : GateLibrary) (n : ℕ) : Codec (SignedWord G n) :=
  (signedApplicationCodec G n).list

noncomputable def encodeCircuit {G : GateLibrary} {n : ℕ} (c : Circuit G n) : Binary :=
  (circuitCodec G n).put c

noncomputable def decodeCircuit (G : GateLibrary) (n : ℕ) : Binary → Option (Circuit G n) :=
  (circuitCodec G n).decode

noncomputable def encodeSignedWord {G : GateLibrary} {n : ℕ} (w : SignedWord G n) : Binary :=
  (signedWordCodec G n).put w

noncomputable def decodeSignedWord (G : GateLibrary) (n : ℕ) : Binary → Option (SignedWord G n) :=
  (signedWordCodec G n).decode

@[simp] theorem decode_encode_circuit {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    decodeCircuit G n (encodeCircuit c) = some c := Codec.decode_put _ _

@[simp] theorem decode_encode_signedWord {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    decodeSignedWord G n (encodeSignedWord w) = some w := Codec.decode_put _ _

@[simp] theorem applicationCodec_put {G : GateLibrary} {n : ℕ} (a : GateApplication G n) :
    (applicationCodec G n).put a = block (applicationPayload a) := rfl

@[simp] theorem signedApplicationCodec_put {G : GateLibrary} {n : ℕ} (a : SignedApplication G n) :
    (signedApplicationCodec G n).put a = block (signedApplicationPayload a) := rfl

@[simp] theorem encodeCircuit_eq {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    encodeCircuit c = natCodec.put c.length ++
      BinaryFramedListFold.stream (c.map applicationPayload) := by
  simp [encodeCircuit, circuitCodec, Codec.list, applicationCodec, tableCodec,
    BinaryFramedListFold.stream, List.flatMap_map]

@[simp] theorem encodeSignedWord_eq {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    encodeSignedWord w = natCodec.put w.length ++
      BinaryFramedListFold.stream (w.map signedApplicationPayload) := by
  simp [encodeSignedWord, signedWordCodec, Codec.list, signedApplicationCodec, tableCodec,
    BinaryFramedListFold.stream, List.flatMap_map]

/-- Stable short name for the entire compiled signed alphabet. -/
noncomputable def signedAlphabet (G : GateLibrary) (n : ℕ) : List (SignedApplication G n) :=
  signedApplicationAlphabet G n

@[simp] theorem mem_signedAlphabet (G : GateLibrary) (n : ℕ) (a : SignedApplication G n) :
    a ∈ signedAlphabet G n := mem_signedApplicationAlphabet G n a

theorem signedAlphabet_nodup (G : GateLibrary) (n : ℕ) : (signedAlphabet G n).Nodup := by
  classical
  exact Finset.nodup_toList _

/-- Decode an unescaped item payload supplied by a physical stream parser.
Malformed and unknown payloads are rejected by the fixed table. -/
noncomputable def rawSignedApplication (G : GateLibrary) (n : ℕ) :
    Binary → Option (SignedApplication G n) :=
  lookup signedApplicationPayload (signedAlphabet G n)

@[simp] theorem rawSignedApplication_payload {G : GateLibrary} {n : ℕ}
    (a : SignedApplication G n) :
    rawSignedApplication G n (signedApplicationPayload a) = some a :=
  lookup_payload _ (signedApplicationPayload_injective G n) _ a (mem_signedAlphabet G n a)

/-- Decode the complete single-letter code, including its escaped envelope. -/
noncomputable def decodeSignedApplication (G : GateLibrary) (n : ℕ) :
    Binary → Option (SignedApplication G n) := (signedApplicationCodec G n).decode

@[simp] theorem decodeSignedApplication_put {G : GateLibrary} {n : ℕ}
    (a : SignedApplication G n) :
    decodeSignedApplication G n ((signedApplicationCodec G n).put a) = some a :=
  Codec.decode_put _ _

/-- Fixed-codebook dispatch passes the full original input to its branch.
Only the key extractor and selected branch execute at runtime. -/
noncomputable def signedDispatch (G : GateLibrary) (n : ℕ)
    (key fallback : Binary → Binary) (branch : SignedApplication G n → Binary → Binary) :
    Binary → Binary :=
  BinaryConditionalMachine.dispatchBy key fallback
    ((signedAlphabet G n).map (fun a => (signedApplicationPayload a, branch a)))

theorem bitPolyTime_signedDispatch (G : GateLibrary) (n : ℕ)
    {key fallback : Binary → Binary} (hkey : BitPolyTime key) (hfallback : BitPolyTime fallback)
    (branch : SignedApplication G n → Binary → Binary) (hbranch : ∀ a, BitPolyTime (branch a)) :
    BitPolyTime (signedDispatch G n key fallback branch) := by
  apply BinaryConditionalMachine.bitPolyTime_dispatchBy hkey hfallback
  intro entry he
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
  exact hbranch a

private theorem dispatchBy_payload {α : Type} (payload : α → Binary)
    (hinj : Function.Injective payload) (alphabet : List α) (a : α) (ha : a ∈ alphabet)
    (key fallback : Binary → Binary) (branch : α → Binary → Binary)
    (bits : Binary) (hkey : key bits = payload a) :
    BinaryConditionalMachine.dispatchBy key fallback
      (alphabet.map (fun b => (payload b, branch b))) bits = branch a bits := by
  induction alphabet with
  | nil => simp at ha
  | cons b alphabet ih =>
    simp only [List.map_cons, BinaryConditionalMachine.dispatchBy]
    by_cases he : key bits = payload b
    · rw [if_pos he]
      have hba : b = a := hinj (he.symm.trans hkey)
      subst b
      rfl
    · rw [if_neg he]
      apply ih
      rcases List.mem_cons.mp ha with hab | ha
      · exact (he (hkey.trans (congrArg payload hab))).elim
      · exact ha

theorem signedDispatch_exact (G : GateLibrary) (n : ℕ)
    (key fallback : Binary → Binary) (branch : SignedApplication G n → Binary → Binary)
    (bits : Binary) (a : SignedApplication G n) (hkey : key bits = signedApplicationPayload a) :
    signedDispatch G n key fallback branch bits = branch a bits :=
  dispatchBy_payload _ (signedApplicationPayload_injective G n) _ a (mem_signedAlphabet G n a)
    key fallback branch bits hkey

end AdditiveDichotomyRebuild.PositiveNativeWordCodec
