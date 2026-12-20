import AdditiveDichotomyRebuild.BinaryNaturalDivision

/-!
# Fair finite seeds and ordinary positional binary integers

The seed integer uses positional `valueBits`, rather than `decodeNat` on
an arbitrary word. Its actual map is injective at every fixed length and
is therefore a bijection onto all integers below `2^m`. The corresponding
finite probability transport is proved by a subtype equivalence.
-/
namespace AdditiveDichotomyRebuild.BinaryFiniteCoinSampling

open ComputationalBitModel BinaryAdditionMachine
attribute [local instance] Classical.propDecidable

theorem valueBits_injective_of_length {a b : Binary}
    (hlen : a.length = b.length) (hval : valueBits a = valueBits b) : a = b := by
  induction a generalizing b with
  | nil =>
      have hb : b = [] := by simpa using hlen.symm
      exact hb.symm
  | cons x a ih =>
      cases b with
      | nil => simp at hlen
      | cons y b =>
          have hxy : x = y := by
            cases x <;> cases y <;> simp_all [valueBits, bitValue] <;> omega
          subst y
          have hv : valueBits a = valueBits b := by simp only [valueBits] at hval; omega
          exact congrArg (x :: ·) (ih (by simpa using hlen) hv)

def seedValue {m : ℕ} (s : Seed m) : Fin (2 ^ m) :=
  ⟨valueBits (seedBits s), by
    simpa [seedBits] using BinaryNaturalPower.valueBits_lt_two_pow_length (seedBits s)⟩

theorem seedValue_injective (m : ℕ) : Function.Injective (@seedValue m) := by
  intro s t h
  apply List.ofFn_injective
  apply valueBits_injective_of_length (by simp)
  exact congrArg Fin.val h

theorem seedValue_bijective (m : ℕ) : Function.Bijective (@seedValue m) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨seedValue_injective m, by simp [Seed]⟩

noncomputable def seedValueEquiv (m : ℕ) : Seed m ≃ Fin (2 ^ m) :=
  Equiv.ofBijective seedValue (seedValue_bijective m)

@[simp] theorem seedValueEquiv_apply (m : ℕ) (s : Seed m) : seedValueEquiv m s = seedValue s := rfl

/-- Exact finite counting transport for every event, including `m = 0`. -/
theorem fairProbability_seedValue (m : ℕ) (event : Fin (2 ^ m) → Prop) :
    fairProbability m (fun s => event (seedValue s)) =
      (Fintype.card {x : Fin (2 ^ m) // event x} : ℝ) / (2 : ℝ) ^ m := by
  classical
  unfold fairProbability
  have hcard := Fintype.card_congr ((seedValueEquiv m).subtypeEquiv
    (p := fun s => event (seedValue s)) (q := event) (fun _ => Iff.rfl))
  rw [hcard]

end AdditiveDichotomyRebuild.BinaryFiniteCoinSampling
