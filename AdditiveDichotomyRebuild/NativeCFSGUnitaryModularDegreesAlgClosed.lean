import AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Algebra.ZMod

/-! Algebraically closed characteristic-two scalar fields need no supplied
embedding of the field of four elements.  The embedding is constructed
by Mathlib's algebraic-extension lifting theorem. -/
namespace AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees

open CFSG.LieType.Universal.Unitary CFSG.LieType.SpecialLinear.ExteriorModel

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [Finite F] [CharP F 2]
  (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]

/-- Construct the scalar embedding; it is not a classification input. -/
def scalarEmbedding : F →+* k := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  let : Algebra (ZMod 2) k := ZMod.algebra k 2
  exact (IsAlgClosed.lift (R := ZMod 2) (S := F) (M := k)).toRingHom

variable {F k}
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]

/-- The minimum degree for an ordinary irreducible representation over
any algebraically closed field of characteristic two. -/
theorem algClosed_irreducible_finrank_ge_n (hF : Nat.card F = 4) (hn : 5 ≤ n)
    (ρ : Representation k (StandardSU F n) V) [Representation.IsIrreducible ρ]
    (hnt : ∃ (g : StandardSU F n) (v : V), ρ g v ≠ v) :
    n ≤ Module.finrank k V := by
  let : Algebra F k := (scalarEmbedding F k).toAlgebra
  exact irreducible_finrank_ge_n hF hn ρ hnt

/-- A nontrivial irreducible below `choose n 2` has a literal first or
last fundamental digit in the actual CFSG model, for an internally
constructed scalar embedding. -/
theorem algClosed_low_dimension_digit_classification
    (hF : Nat.card F = 4) (hn : 5 ≤ n)
    (ρ : Representation k (StandardSU F n) V) [Representation.IsIrreducible ρ]
    (hnt : ∃ (g : StandardSU F n) (v : V), ρ g v ≠ v)
    (hd : Module.finrank k V < n.choose 2) :
    ∃ φ : F →+* k, ∃ S : Finset (Fin n),
      (S = {(⟨1, by omega⟩ : Fin n)} ∨ S = {(⟨n - 1, by omega⟩ : Fin n)}) ∧
      ∃ β : V ≃ₗ[k] BModel k (fun _ : Fin 1 => S),
        ∀ (g : StandardSU F n) (v : V),
          β (ρ g v) = suRep φ n (fun _ : Fin 1 => S) g (β v) := by
  let φ := scalarEmbedding F k
  let : Algebra F k := φ.toAlgebra
  have h := low_dimension_digit_classification hF hn ρ
    (isSimpleRep_of_irreducible ρ) hnt hd
  rcases h with h | h
  · exact ⟨φ, {(⟨1, by omega⟩ : Fin n)}, Or.inl rfl, h⟩
  · exact ⟨φ, {(⟨n - 1, by omega⟩ : Fin n)}, Or.inr rfl, h⟩

end
end AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees
