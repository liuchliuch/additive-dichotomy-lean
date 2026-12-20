import CFSG.LieType.Universal.Unitary.BinaryModel.CurtisType
import Mathlib.RepresentationTheory.Irreducible

/-! Actual defining-characteristic classification for the standard finite
special unitary group over the field of four elements.  The Curtis type
and binary highest-weight digit are constructed internally from the
simple representation, using the pinned CFSG proofs. -/
namespace AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees

open Matrix CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
  CFSG.LieType.BorelTits CFSG.LieType.RootSystem
  CFSG.LieType.SpecialLinear.ExteriorModel CFSG.Quasithin.SmithCurtis

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open scoped MonoidAlgebra

/-- The CFSG simple-representation predicate follows from Mathlib's
ordinary irreducibility typeclass. -/
theorem isSimpleRep_of_irreducible {G k V : Type*} [Group G] [Field k]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    [Representation.IsIrreducible ρ] : IsSimpleRep ρ := by
  have hV : Nontrivial ρ.asModule := IsSimpleModule.nontrivial k[G] ρ.asModule
  refine ⟨hV, ?_⟩
  intro W hW
  let S : Subrepresentation ρ := ⟨W, fun g _ hw => hW g _ hw⟩
  rcases eq_bot_or_eq_top S with h | h
  · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule h)

abbrev StandardSU (F : Type) [Field F] [Finite F] [CharP F 2] (n : ℕ) :=
  SU (unitaryInvolution F 2 1) n

variable {F : Type} [Field F] [Finite F] [CharP F 2]
  {k : Type} [Field k] [CharP k 2] [Algebra F k]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]

/-- Every simple representation of the standard `SU_n(2)` is actually
equivalent to CFSG's binary exterior model.  No Curtis-type certificate
is an input. -/
theorem exists_binary_model (hF : Nat.card F = 4) (hn : 2 ≤ n)
    (ρ : Representation k (StandardSU F n) V) (hρ : IsSimpleRep ρ) :
    ∃ ε : Fin 1 → Finset (Fin n),
      (∀ r, (⟨0, by omega⟩ : Fin n) ∉ ε r) ∧
      ∃ β : V ≃ₗ[k] BModel k ε,
        ∀ (g : StandardSU F n) (v : V),
          β (ρ g v) = suRep (algebraMap F k) n ε g (β v) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hF' : Nat.card F = (2 ^ 1) ^ 2 := by simpa using hF
  obtain ⟨ζ, hζ⟩ := exists_traceZero_ne_zero (p := 2) (f := 1) hF'
  let D := curtisDatum hF' n hn ζ hζ
  have hsplit : SplitOver k D.H := curtisDatum_splitOver hF' n hn ζ hζ k
  let : Finite (coxeterMatrix (isFiniteType_cartan n)).Group :=
    finite_group (isFiniteType_cartan n)
  obtain ⟨y, χ, μ, ht⟩ := D.exists_isCurtisType hsplit hρ
  obtain ⟨ε, h0, _, _, β, hβ⟩ :=
    exists_iso_suRep hF' hn ζ hζ (algebraMap F k) hρ ht
  exact ⟨ε, h0, β, hβ⟩

/-- In the field-of-four-elements case there is one actual binary digit. -/
theorem exists_single_digit_model (hF : Nat.card F = 4) (hn : 2 ≤ n)
    (ρ : Representation k (StandardSU F n) V) (hρ : IsSimpleRep ρ) :
    ∃ S : Finset (Fin n), (⟨0, by omega⟩ : Fin n) ∉ S ∧
      ∃ β : V ≃ₗ[k] BModel k (fun _ : Fin 1 => S),
        ∀ (g : StandardSU F n) (v : V),
          β (ρ g v) = suRep (algebraMap F k) n (fun _ : Fin 1 => S) g (β v) := by
  obtain ⟨ε, h0, β, hβ⟩ := exists_binary_model hF hn ρ hρ
  have hε : ε = fun _ : Fin 1 => ε 0 := by
    funext r
    exact congrArg ε (Subsingleton.elim r 0)
  refine ⟨ε 0, h0 0, ?_⟩
  exact hε ▸ (show ∃ β : V ≃ₗ[k] BModel k ε,
    ∀ (g : StandardSU F n) (v : V),
      β (ρ g v) = suRep (algebraMap F k) n ε g (β v) from ⟨β, hβ⟩)

end
end AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees
