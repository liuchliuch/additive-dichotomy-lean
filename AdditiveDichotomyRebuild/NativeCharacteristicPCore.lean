import Mathlib

/-!
# Fixed vectors in characteristic p and the characteristic normal p-core

This is the elementary group-theoretic step used in `cor:power-two-pauli`.
The action is an actual linear representation on a nonzero finite module.
No fixed vector, invariant fixed space, or trivial-core conclusion is an input.
-/

namespace AdditiveDichotomyRebuild.NativeCharacteristicPCore

open Representation

variable {p : ℕ} [Fact p.Prime]
variable {K Q V : Type*} [Field K] [Group Q] [AddCommGroup V] [Module K V]

/-- The underlying additive group of a nonzero characteristic-p module
has an actual element of order p, so its finite cardinality is divisible by p. -/
theorem prime_dvd_module_card [CharP K p] [Nontrivial V] : p ∣ Nat.card V := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hz : p • v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K p, zero_smul]
  have ho : addOrderOf v = p := addOrderOf_eq_prime hz hv
  rw [← ho]
  exact addOrderOf_dvd_natCard v

/-- The orbit-counting theorem is applied to the literal linear action.
The zero vector is one fixed point and divisibility forces another one. -/
theorem pGroup_exists_nonzero_fixed [CharP K p] [Finite V] [Nontrivial V]
    (ρ : Representation K Q V) (hQ : IsPGroup p Q) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : Q, ρ g v = v := by
  letI : MulAction Q V := {
    smul := fun g v => ρ g v
    one_smul := fun v => by change ρ 1 v = v; rw [map_one]; rfl
    mul_smul := fun g h v => by
      change ρ (g * h) v = ρ g (ρ h v)
      rw [map_mul]
      rfl }
  have h0 : (0 : V) ∈ MulAction.fixedPoints Q V := by
    intro g
    exact map_zero (ρ g)
  obtain ⟨v, hv, hne⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    V (prime_dvd_module_card (K := K) (V := V) (p := p)) h0
  exact ⟨v, Ne.symm hne, hv⟩

/-- Fixed vectors of a normal subgroup form a genuine subrepresentation
of the full group. Normality supplies the conjugated subgroup element. -/
noncomputable def normalFixedSubrepresentation (ρ : Representation K Q V)
    (N : Subgroup Q) [N.Normal] : Subrepresentation ρ where
  toSubmodule := Representation.invariants (ρ.comp N.subtype)
  apply_mem_toSubmodule g v hv := by
    intro n
    have hn : g⁻¹ * n.val * g ∈ N :=
      Subgroup.Normal.conj_mem' inferInstance n.val n.property g
    have he := hv ⟨g⁻¹ * n.val * g, hn⟩
    change ρ (g⁻¹ * n.val * g) v = v at he
    change ρ n.val (ρ g v) = ρ g v
    calc
      ρ n.val (ρ g v) = ρ (n.val * g) v := by rw [map_mul]; rfl
      _ = ρ (g * (g⁻¹ * n.val * g)) v := by congr 2; group
      _ = ρ g (ρ (g⁻¹ * n.val * g) v) := by rw [map_mul]; rfl
      _ = ρ g v := congrArg (ρ g) he

@[simp] theorem mem_normalFixedSubrepresentation (ρ : Representation K Q V)
    (N : Subgroup Q) [N.Normal] (v : V) :
    v ∈ normalFixedSubrepresentation ρ N ↔ ∀ n : N, ρ n.val v = v := Iff.rfl

/-- Irreducibility supplies the nonzero underlying module itself. -/
theorem representation_nontrivial (ρ : Representation K Q V) [IsIrreducible ρ] :
    Nontrivial V := by
  letI : IsSimpleModule (MonoidAlgebra K Q) ρ.asModule :=
    (irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra K Q) ρ.asModule
  exact ρ.asModuleEquiv.symm.toEquiv.nontrivial

theorem normal_p_fixed_space_eq_top [CharP K p] [Finite V]
    (ρ : Representation K Q V) [IsIrreducible ρ]
    (N : Subgroup Q) [N.Normal] (hN : IsPGroup p N) :
    normalFixedSubrepresentation ρ N = ⊤ := by
  letI : Nontrivial V := representation_nontrivial ρ
  obtain ⟨v, hv, hfix⟩ := pGroup_exists_nonzero_fixed (ρ.comp N.subtype) hN
  rcases eq_bot_or_eq_top (normalFixedSubrepresentation ρ N) with h | h
  · have hm : v ∈ normalFixedSubrepresentation ρ N := hfix
    rw [h] at hm
    exact (hv hm).elim
  · exact h

/-- A faithful irreducible finite characteristic-p action kills every
normal p-subgroup: its fixed space is nonzero, invariant, and therefore full. -/
theorem normal_p_subgroup_eq_bot [CharP K p] [Finite V]
    (ρ : Representation K Q V) [IsIrreducible ρ] (hfaith : Function.Injective ρ)
    (N : Subgroup Q) [N.Normal] (hN : IsPGroup p N) : N = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  change g = 1
  apply hfaith
  ext v
  have hv : v ∈ normalFixedSubrepresentation ρ N := by
    rw [normal_p_fixed_space_eq_top ρ N hN]
    trivial
  change ∀ n : N, ρ n.val v = v at hv
  simpa only [map_one, Module.End.one_apply] using hv ⟨g, hg⟩

/-! ## The actual largest normal p-subgroup and its characteristic property -/

/-- The normal p-core is the supremum of all actual normal p-subgroups. -/
def pCore (p : ℕ) (Q : Type*) [Group Q] : Subgroup Q :=
  sSup {N : Subgroup Q | N.Normal ∧ IsPGroup p N}

instance pCore_normal (p : ℕ) (Q : Type*) [Group Q] : (pCore p Q).Normal :=
  Subgroup.sSup_normal _ (fun _ h => h.1)

theorem pCore_isPGroup (p : ℕ) [Fact p.Prime] (Q : Type*) [Group Q] :
    IsPGroup p (pCore p Q) :=
  Sylow.sSup_of_normal _ (fun _ h => h.2) (fun _ h => h.1)

theorem normal_p_subgroup_le_pCore (N : Subgroup Q) [N.Normal] (hN : IsPGroup p N) :
    N ≤ pCore p Q := le_sSup ⟨inferInstance, hN⟩

instance pCore_characteristic (p : ℕ) [Fact p.Prime] (Q : Type*) [Group Q] :
    (pCore p Q).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro φ
  letI : ((pCore p Q).map φ.toMonoidHom).Normal :=
    Subgroup.Normal.map inferInstance φ.toMonoidHom φ.surjective
  exact normal_p_subgroup_le_pCore _ ((pCore_isPGroup p Q).map φ.toMonoidHom)

theorem pCore_eq_bot_of_faithful_irreducible [CharP K p] [Finite V]
    (ρ : Representation K Q V) [IsIrreducible ρ] (hfaith : Function.Injective ρ) :
    pCore p Q = ⊥ :=
  normal_p_subgroup_eq_bot ρ hfaith (pCore p Q) (pCore_isPGroup p Q)

/-- The characteristic-two source specialization. -/
theorem twoCore_eq_bot_of_faithful_irreducible [CharP K 2] [Finite V]
    (ρ : Representation K Q V) [IsIrreducible ρ] (hfaith : Function.Injective ρ) :
    pCore 2 Q = ⊥ :=
  pCore_eq_bot_of_faithful_irreducible (p := 2) ρ hfaith

/-- A normal p-subgroup whose quotient admits a faithful irreducible finite
characteristic-p action is the entire p-core of the ambient group. -/
theorem normal_p_subgroup_eq_pCore_of_quotient
    [CharP K p] [Finite V] (N : Subgroup Q) [N.Normal]
    (hN : IsPGroup p N) (ρ : Representation K (Q ⧸ N) V)
    [IsIrreducible ρ] (hfaith : Function.Injective ρ) : N = pCore p Q := by
  apply le_antisymm (normal_p_subgroup_le_pCore N hN)
  have hnormal : ((pCore p Q).map (QuotientGroup.mk' N)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)
  letI := hnormal
  have hmap : (pCore p Q).map (QuotientGroup.mk' N) = ⊥ :=
    normal_p_subgroup_eq_bot ρ hfaith _
      ((pCore_isPGroup p Q).map (QuotientGroup.mk' N))
  simpa only [QuotientGroup.ker_mk'] using ((Subgroup.map_eq_bot_iff _).mp hmap)

/-- In particular this intrinsic characterization makes the normal p-subgroup
characteristic in the full ambient group, rather than only normal. -/
theorem normal_p_subgroup_characteristic_of_quotient
    [CharP K p] [Finite V] (N : Subgroup Q) [N.Normal]
    (hN : IsPGroup p N) (ρ : Representation K (Q ⧸ N) V)
    [IsIrreducible ρ] (hfaith : Function.Injective ρ) : N.Characteristic := by
  rw [normal_p_subgroup_eq_pCore_of_quotient N hN ρ hfaith]
  infer_instance

end AdditiveDichotomyRebuild.NativeCharacteristicPCore
