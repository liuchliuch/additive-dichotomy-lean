import AdditiveDichotomyRebuild.BinaryAdditionSemantics
import AdditiveDichotomyRebuild.BinaryDuplicatePairMachine

/-! Total escaped-block parsing and normalization for Mathlib's actual natural
decoder. These recursive functions specify the finite machine implemented in
the companion module; they are not machine primitives. -/
namespace AdditiveDichotomyRebuild.BinaryPairPreparation

open ComputationalBitModel BinaryAdditionMachine Computability

structure Parsed where
  ok : Bool
  remainder : Binary
  reversed : Binary

def parse : Binary → Binary → Parsed
  | [], acc => ⟨false, [], acc⟩
  | true :: tail, acc => ⟨true, tail, acc⟩
  | [false], acc => ⟨false, [], acc⟩
  | false :: b :: tail, acc => parse tail (b :: acc)

def parseSteps : Binary → ℕ
  | [] => 1
  | true :: _ => 1
  | [false] => 1
  | false :: _ :: tail => parseSteps tail + 1

theorem parseSteps_le (bits : Binary) : parseSteps bits ≤ bits.length + 1 := by
  induction bits using List.twoStepInduction with
  | nil => simp [parseSteps]
  | singleton b => cases b <;> simp [parseSteps]
  | cons_cons a b tail ih _ => cases a <;> simp [parseSteps]; omega

theorem parse_bounds (bits acc : Binary) :
    (parse bits acc).remainder.length ≤ bits.length ∧
      (parse bits acc).reversed.length ≤ bits.length + acc.length := by
  induction bits using List.twoStepInduction generalizing acc with
  | nil => simp [parse]
  | singleton b => cases b <;> simp [parse]
  | cons_cons a b tail ih _ =>
      cases a
      · have h := ih (b :: acc)
        simp only [parse, List.length_cons] at *
        omega
      · simp [parse]

theorem parse_failure_remainder (bits acc : Binary) (h : (parse bits acc).ok = false) :
    (parse bits acc).remainder = [] := by
  induction bits using List.twoStepInduction generalizing acc with
  | nil => rfl
  | singleton b => cases b <;> simp_all [parse]
  | cons_cons a b tail ih _ => cases a <;> simp_all [parse]

@[simp] theorem parse_block_append (a tail acc : Binary) :
    parse (block a ++ tail) acc = ⟨true, tail, a.reverse ++ acc⟩ := by
  induction a generalizing acc with
  | nil => rfl
  | cons b a ih => simp [block, parse, ih, List.append_assoc]

theorem readBlock_some_reconstruct (bits a tail : Binary)
    (h : readBlock bits = some (a, tail)) : bits = block a ++ tail := by
  induction bits using List.twoStepInduction generalizing a tail with
  | nil => simp [readBlock] at h
  | singleton b =>
      cases b
      · simp [readBlock] at h
      · simp only [readBlock, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
  | cons_cons b c bs ih _ =>
      cases b
      · cases hr : readBlock bs with
        | none => simp [readBlock, hr] at h
        | some p =>
            rcases p with ⟨payload, suffix⟩
            simp only [readBlock, hr, Option.map_some, Option.some.injEq,
              Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [block, ih payload suffix hr]
      · simp only [readBlock, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl

/-- Noncanonical payloads ending in zero carry an implicit high one under
Mathlib's `decodePosNum [] = 1` convention. Materialize precisely that bit. -/
def normalizeReverse : Binary → Binary
  | [] => []
  | false :: tail => true :: false :: tail
  | true :: tail => true :: tail

theorem normalizeReverse_length (bits : Binary) :
    (normalizeReverse bits).length ≤ bits.length + 1 := by
  cases bits with
  | nil => simp [normalizeReverse]
  | cons b bits => cases b <;> simp [normalizeReverse]

theorem normalizeReverse_append (xs ys : Binary) (h : xs ≠ []) :
    normalizeReverse (xs ++ ys) = normalizeReverse xs ++ ys := by
  cases xs with
  | nil => contradiction
  | cons b xs => cases b <;> rfl

def normalizePayload : Binary → Binary
  | [] => []
  | [false] => [false, true]
  | [true] => [true]
  | b :: c :: tail => b :: normalizePayload (c :: tail)

theorem normalize_reverse (bits : Binary) :
    normalizeReverse bits.reverse = (normalizePayload bits).reverse := by
  induction bits using List.twoStepInduction with
  | nil => rfl
  | singleton b => cases b <;> rfl
  | cons_cons b c tail _ ih =>
      rw [List.reverse_cons, normalizeReverse_append _ _ (by simp), ih]
      simp [normalizePayload]

theorem normalizePayload_nonempty (bits : Binary) (h : bits ≠ []) :
    normalizePayload bits ≠ [] := by
  cases bits with
  | nil => contradiction
  | cons b bits => cases bits <;> cases b <;> simp [normalizePayload]

theorem normalizePayload_canonical (bits : Binary) : Canonical (normalizePayload bits) := by
  induction bits using List.twoStepInduction with
  | nil => trivial
  | singleton b => cases b <;> rfl
  | cons_cons b c tail _ ih =>
      simpa only [normalizePayload] using
        canonical_prepend b _ (ih c) (normalizePayload_nonempty _ (List.cons_ne_nil _ _))

theorem normalizePayload_decodeNat (bits : Binary) :
    decodeNat (normalizePayload bits) = decodeNat bits := by
  induction bits using List.twoStepInduction with
  | nil => rfl
  | singleton b => cases b <;> rfl
  | cons_cons b c tail _ ih =>
      rw [normalizePayload, decodeNat_cons_nonempty _ _
        (normalizePayload_nonempty _ (List.cons_ne_nil _ _)), ih,
        decodeNat_cons_nonempty _ _ (List.cons_ne_nil _ _)]

/-- Malformed first or second blocks yield the empty interleaved stream.
Any suffix following two complete blocks is ignored. -/
def prepare (bits : Binary) : Binary :=
  let first := parse bits []
  if first.ok then
    let second := parse first.remainder []
    if second.ok then
      interleave (normalizeReverse first.reversed).reverse
        (normalizeReverse second.reversed).reverse
    else []
  else []

theorem prepare_blocks (a b suffix : Binary) :
    prepare (block a ++ block b ++ suffix) =
      interleave (normalizePayload a) (normalizePayload b) := by
  simp [prepare, List.append_assoc, normalize_reverse]

theorem prepare_accepted (bits a tail b suffix : Binary)
    (ha : readBlock bits = some (a, tail))
    (hb : readBlock tail = some (b, suffix)) :
    prepare bits = interleave (normalizePayload a) (normalizePayload b) := by
  rw [readBlock_some_reconstruct bits a tail ha,
    readBlock_some_reconstruct tail b suffix hb, ← List.append_assoc, prepare_blocks]

end AdditiveDichotomyRebuild.BinaryPairPreparation
