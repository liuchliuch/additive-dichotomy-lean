import AdditiveDichotomyRebuild.BinaryAlgebraicComplexApproximationTable
import AdditiveDichotomyRebuild.BinaryConditionalMachineLookup
import Mathlib.Data.List.FinRange

/-! A dynamically selected entry of a fixed algebraic table. The natural
index and unary precision word are runtime data. Every table branch is a
literal finite algebraic approximation machine; the table is fixed program
data and selection accepts noncanonical natural index payloads. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicTableLookup

open ComputationalBitModel Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryAlgebraicComplexApproximation BinaryConditionalMachine
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)

theorem dispatchNatural_eq_of_mem (payload fallback : Binary → Binary)
    (entries : List (ℕ × (Binary → Binary)))
    (hkeys : (entries.map Prod.fst).Nodup) (key : ℕ) (branch : Binary → Binary)
    (hmem : (key, branch) ∈ entries) (bits : Binary)
    (hkey : decodeNat (payload bits) = key) :
    dispatchNatural payload fallback entries bits = branch bits := by
  induction entries with
  | nil => simp at hmem
  | cons entry entries ih =>
    rcases entry with ⟨n, f⟩
    have hnodup := List.nodup_cons.mp hkeys
    rcases List.mem_cons.mp hmem with he | hm
    · cases he
      simp [dispatchNatural, hkey]
    · have hne : key ≠ n := by
        intro he
        apply hnodup.1
        exact List.mem_map.mpr ⟨(key,branch), hm, he⟩
      simp only [dispatchNatural, hkey, hne, ite_false]
      exact ih hnodup.2 hm

section FixedTable
variable {N : ℕ} (z : Fin N → ℂ) (hz : ∀ i, IsAlgebraic ℚ (z i))

noncomputable def branch (i : Fin N) (bits : Binary) : Binary :=
  complexOutput (z i) (hz i) (secondPayload bits)

noncomputable def branches : List (ℕ × (Binary → Binary)) :=
  List.ofFn (fun i : Fin N => (i.val, branch z hz i))

def zeroCode : Binary := complexCodec.put ((false,0,0), (false,0,0))

noncomputable def lookupOutput (bits : Binary) : Binary :=
  dispatchNatural firstPayload (fun _ => zeroCode) (branches z hz) bits

theorem bitPolyTime_branch (i : Fin N) : BitPolyTime (branch z hz i) :=
  (bitPolyTime_complexOutput (z i) (hz i)).comp bitPolyTime_secondPayload

theorem bitPolyTime_lookupOutput : BitPolyTime (lookupOutput z hz) := by
  unfold lookupOutput
  apply bitPolyTime_dispatchNatural bitPolyTime_firstPayload
    (BinaryNaturalDivision.bitPolyTime_const zeroCode)
  intro entry he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  exact bitPolyTime_branch z hz i

theorem branches_keys_nodup : ((branches z hz).map Prod.fst).Nodup := by
  simp only [branches, List.map_ofFn, Function.comp_def]
  exact List.nodup_ofFn_ofInjective Fin.val_injective

theorem lookupOutput_select (bits : Binary) (i : Fin N)
    (hi : decodeNat (firstPayload bits) = i.val) :
    lookupOutput z hz bits = complexOutput (z i) (hz i) (secondPayload bits) := by
  exact dispatchNatural_eq_of_mem firstPayload (fun _ => zeroCode) (branches z hz)
    (branches_keys_nodup z hz) i.val (branch z hz i)
    (List.mem_ofFn.mpr ⟨i,rfl⟩) bits hi

theorem lookupOutput_correct (bits : Binary) (i : Fin N)
    (hi : decodeNat (firstPayload bits) = i.val) :
    ∃ d : DyadicComplex, complexCodec.decode (lookupOutput z hz bits) = some d ∧
      ‖complexValue d - z i‖ ≤ (2 : ℝ) ^ (-((secondPayload bits).length : ℤ)) := by
  rw [lookupOutput_select z hz bits i hi]
  exact complexOutput_correct (z i) (hz i) (secondPayload bits)

theorem lookupOutput_on_encoded (i : Fin N) (clock suffix : Binary) :
    lookupOutput z hz (natCodec.put i.val ++ (block clock ++ suffix)) =
      complexOutput (z i) (hz i) clock := by
  have hi : decodeNat (firstPayload
      (natCodec.put i.val ++ (block clock ++ suffix))) = i.val := by
    simp [natCodec]
  rw [lookupOutput_select z hz _ i hi]
  simp [secondPayload, natCodec]

end FixedTable

end AdditiveDichotomyRebuild.BinaryAlgebraicTableLookup
