import AdditiveDichotomyRebuild.Reconstruction.NormalRestrictionProjection
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite actual normal-constituent classes and their common dimension

The source of finiteness is the finite direct-extension chain constructed
inside the ambient representation. The ambient group need not be finite.
Every class is represented by an actual translated constituent, and all
constituents have the same dimension. No class list or coverage premise is
supplied separately.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport

open IsotypicClassAction IsotypicConjugation IsotypicConstituentBridge

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The actual conjugation action is a permutation representation, with its
group laws inherited from the proved action on equivariant isomorphism classes. -/
def constituentClassRepresentation
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hn : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H) :
    G →* Equiv.Perm (ActualClass ρ H) where
  toFun := classEquiv ρ H hn
  map_one' := by
    ext c
    exact classMap_one ρ H hn c
  map_mul' g k := by
    ext c
    exact classMap_mul ρ H hn g k c

/-- A finite direct chain covers the actual isomorphism quotient. -/
theorem actual_classes_covered_by_chain
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hn : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (P : Constituent ρ H) (gs : List G)
    (hc : OrbitDirectChain ρ P.val ⊥ gs ⊤) (c : ActualClass ρ H) :
    ∃ g ∈ gs, classOf ρ H (translated ρ H hn P g) = c := by
  refine Quotient.inductionOn c ?_
  intro Q
  obtain ⟨g, hg, e, he⟩ := every_constituent_iso_orbit_factor
    ρ H hn P.val Q.val P.property Q.property gs hc
  refine ⟨g, hg, ?_⟩
  symm
  exact Quotient.sound ⟨e, he⟩

/-- Finiteness follows from finite ambient dimension and irreducibility,
even when the group itself is infinite. -/
theorem actual_classes_finite
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hn : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (hirr : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule K V)) :
    Finite (ActualClass ρ H) := by
  classical
  have htop : IsInvariant ρ H (⊤ : Submodule K V) := by
    intro h hh x hx
    trivial
  obtain ⟨P, _, hP⟩ := exists_simple_invariant_le ρ H ⊤ htop hirr.2.1
  obtain ⟨gs, hc⟩ := exists_finite_orbit_direct_chain_from_bot
    ρ H hn hirr P hP
  let f : {g // g ∈ gs.toFinset} → ActualClass ρ H :=
    fun g => classOf ρ H (translated ρ H hn ⟨P, hP⟩ g.val)
  apply Finite.of_surjective f
  intro c
  obtain ⟨g, hg, he⟩ := actual_classes_covered_by_chain
    ρ H hn ⟨P, hP⟩ gs hc c
  exact ⟨⟨g, List.mem_toFinset.mpr hg⟩, he⟩

/-- All actual simple normal constituents have the same carrier dimension.
The equivalence with a translated factor comes from the constructed chain. -/
theorem constituent_finrank_eq
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hn : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (hirr : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule K V))
    (P Q : Constituent ρ H) :
    Module.finrank K P.val = Module.finrank K Q.val := by
  obtain ⟨gs, hc⟩ := exists_finite_orbit_direct_chain_from_bot
    ρ H hn hirr P.val P.property
  obtain ⟨g, _, e, _⟩ := every_constituent_iso_orbit_factor
    ρ H hn P.val Q.val P.property Q.property gs hc
  exact (carrierTransport ρ P.val g).finrank_eq.trans e.finrank_eq.symm

/-- Each direct extension adds one actual translated copy of the same
carrier, so the length of the chain gives an exact dimension equation. -/
theorem orbitDirectChain_finrank
    (ρ : G →* (V ≃ₗ[K] V)) (P Q R : Submodule K V) (gs : List G)
    (hc : OrbitDirectChain ρ P Q gs R) :
    Module.finrank K R = Module.finrank K Q + gs.length * Module.finrank K P := by
  induction hc with
  | nil Q => simp
  | @cons Q R g gs hdis hrest ih =>
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q (translate ρ g P)
    rw [inf_comm, hdis, finrank_bot, add_zero] at hsum
    rw [← (carrierTransport ρ P g).finrank_eq] at hsum
    rw [ih, hsum]
    simp only [List.length_cons, Nat.add_mul, one_mul]
    omega

/-- The common constituent dimension divides the ambient dimension. The
integer multiplier is the length of a derived actual direct-sum chain. -/
theorem constituent_finrank_dvd
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hn : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (hirr : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule K V))
    (P : Constituent ρ H) : Module.finrank K P.val ∣ Module.finrank K V := by
  obtain ⟨gs, hc⟩ := exists_finite_orbit_direct_chain_from_bot
    ρ H hn hirr P.val P.property
  have hd := orbitDirectChain_finrank ρ P.val ⊥ ⊤ gs hc
  refine ⟨gs.length, ?_⟩
  simpa [Nat.mul_comm] using hd

end AdditiveDichotomyRebuild.NormalInvariantTransport
