import AdditiveDichotomyRebuild.BinaryConditionalMachine

/-! Fixed finite dispatch tables built from actual finite equality tests.
Natural keys are interpreted by the existing total natural decoder and
canonicalized by the genuine multiplication-by-one machine. Consequently
accepted noncanonical encodings select the same entry as canonical ones.
The table is fixed program data, never an uncharged runtime loop count. -/
namespace AdditiveDichotomyRebuild.BinaryConditionalMachine

open ComputationalBitModel Computability BinaryBlockDecoderMachine
open BinaryNaturalPower (pack productPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryNaturalMultiplication

theorem bitPolyTime_canonicalNatural :
    BitPolyTime (fun bits : Binary => encodeNat (decodeNat bits)) := by
  have h := bitPolyTime_productPayload.comp
    (bitPolyTime_id.pair (bitPolyTime_const (encodeNat 1)))
  have hp : BitPolyTime (fun bits : Binary => productPayload (pack bits (encodeNat 1))) := by
    simpa only [Function.comp_def, pack, binaryCodec, id_eq] using h
  simpa only [productPayload_pack, decode_encodeNat, Nat.mul_one] using hp

private theorem encodeNat_injective : Function.Injective encodeNat := by
  intro a b h
  simpa only [decode_encodeNat] using congrArg decodeNat h

/-- Exact equality to a fixed natural, valid for every raw payload word. -/
theorem bitPolyTime_natPayloadEq_fixed (n : ℕ) :
    BitPolyTime (fun bits : Binary => [decide (decodeNat bits = n)]) := by
  have h := (bitPolyTime_eq_fixed (encodeNat n)).comp bitPolyTime_canonicalNatural
  simpa only [Function.comp_def, encodeNat_injective.eq_iff] using h

/-- Exact equality of the first decoded natural to a fixed key. Malformed
framing is interpreted by the total first-payload decoder. -/
theorem bitPolyTime_natPrefixEq_fixed (n : ℕ) :
    BitPolyTime (fun bits : Binary => [decide (decodeNat (firstPayload bits) = n)]) := by
  simpa only [Function.comp_def] using (bitPolyTime_natPayloadEq_fixed n).comp bitPolyTime_firstPayload

/-- First matching binary key wins. Every selected branch receives the
original full input, so further fields can carry an approximation precision. -/
def dispatchBy (key : Binary → Binary) (fallback : Binary → Binary) :
    List (Binary × (Binary → Binary)) → Binary → Binary
  | [], bits => fallback bits
  | (word, branch) :: entries, bits =>
      if key bits = word then branch bits else dispatchBy key fallback entries bits

theorem bitPolyTime_dispatchBy {key fallback : Binary → Binary}
    (hkey : BitPolyTime key) (hfallback : BitPolyTime fallback)
    (entries : List (Binary × (Binary → Binary)))
    (hbranches : ∀ entry ∈ entries, BitPolyTime entry.2) :
    BitPolyTime (dispatchBy key fallback entries) := by
  induction entries with
  | nil => exact hfallback
  | cons entry entries ih =>
      obtain ⟨word, branch⟩ := entry
      have hb := hbranches (word, branch) (by simp)
      have hr := ih (fun e he => hbranches e (by simp [he]))
      have hp := (bitPolyTime_eq_fixed word).comp hkey
      have h := hp.ite hb hr
      change BitPolyTime (fun bits => if key bits = word then branch bits else
        dispatchBy key fallback entries bits)
      simpa only [Function.comp_def] using h

/-- Natural-key dispatch, including accepted noncanonical key payloads. -/
def dispatchNatural (payload : Binary → Binary) (fallback : Binary → Binary) :
    List (ℕ × (Binary → Binary)) → Binary → Binary
  | [], bits => fallback bits
  | (n, branch) :: entries, bits =>
      if decodeNat (payload bits) = n then branch bits else dispatchNatural payload fallback entries bits

theorem bitPolyTime_dispatchNatural {payload fallback : Binary → Binary}
    (hpayload : BitPolyTime payload) (hfallback : BitPolyTime fallback)
    (entries : List (ℕ × (Binary → Binary)))
    (hbranches : ∀ entry ∈ entries, BitPolyTime entry.2) :
    BitPolyTime (dispatchNatural payload fallback entries) := by
  induction entries with
  | nil => exact hfallback
  | cons entry entries ih =>
      obtain ⟨n, branch⟩ := entry
      have hb := hbranches (n, branch) (by simp)
      have hr := ih (fun e he => hbranches e (by simp [he]))
      have hp := (bitPolyTime_natPayloadEq_fixed n).comp hpayload
      have h := hp.ite hb hr
      change BitPolyTime (fun bits => if decodeNat (payload bits) = n then branch bits else
        dispatchNatural payload fallback entries bits)
      simpa only [Function.comp_def] using h

def tableValue : List (ℕ × Binary) → Binary → ℕ → Binary
  | [], fallback, _ => fallback
  | (n, value) :: entries, fallback, key =>
      if key = n then value else tableValue entries fallback key

/-- A fixed exact natural-key table, with an explicit value for missing keys. -/
def naturalLookup (entries : List (ℕ × Binary)) (fallback : Binary) (bits : Binary) : Binary :=
  tableValue entries fallback (decodeNat (firstPayload bits))

theorem bitPolyTime_naturalLookup (entries : List (ℕ × Binary)) (fallback : Binary) :
    BitPolyTime (naturalLookup entries fallback) := by
  induction entries with
  | nil => exact bitPolyTime_const fallback
  | cons entry entries ih =>
      obtain ⟨n, value⟩ := entry
      have h := (bitPolyTime_natPrefixEq_fixed n).ite (bitPolyTime_const value) ih
      change BitPolyTime (fun bits => if decodeNat (firstPayload bits) = n then value else
        naturalLookup entries fallback bits)
      exact h

/-- Streaming natural-code acceptance alone determines the exact lookup
result; canonicalization and the remaining suffix need not be assumed. -/
theorem naturalLookup_accepted_exact (entries : List (ℕ × Binary)) (fallback bits tail : Binary)
    (n : ℕ) (h : natCodec.get bits = some (n, tail)) :
    naturalLookup entries fallback bits = tableValue entries fallback n := by
  have hv : decodeNat (firstPayload bits) = n := by
    cases hr : readBlock bits with
    | none => simp [natCodec, hr] at h
    | some pair =>
        obtain ⟨payload, rest⟩ := pair
        simp only [natCodec, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        simpa only [firstPayload, hr, Option.map_some, Option.getD_some] using h.1
  rw [naturalLookup, hv]

@[simp] theorem naturalLookup_encoded (entries : List (ℕ × Binary)) (fallback : Binary)
    (n : ℕ) (suffix : Binary) :
    naturalLookup entries fallback (natCodec.put n ++ suffix) = tableValue entries fallback n :=
  naturalLookup_accepted_exact entries fallback _ suffix n (natCodec.get_put n suffix)

end AdditiveDichotomyRebuild.BinaryConditionalMachine
