import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddPSL2
import CFSG.GH74.Filter.Small.Eigenbasis
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! Physical permutations impose a lower dimension bound on faithful
odd-characteristic defining models of a normal Pauli subgroup. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativeParityPrimeCore
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private def fourSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

private def fourSlotAction : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 4) where
  toFun x := fourSwap ^ (Multiplicative.toAdd x).val
  map_one' := by decide
  map_mul' := by decide +kernel

private theorem fourSlotAction_injective : Function.Injective fourSlotAction := by
  decide +kernel

private theorem fourSlotAction_even (x : Multiplicative (ZMod 2)) :
    Equiv.Perm.sign (fourSlotAction x) = 1 := by
  change Equiv.Perm.sign (fourSwap ^ (Multiplicative.toAdd x).val) = 1
  have h : Equiv.Perm.sign fourSwap = 1 := by
    rw [fourSwap, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    decide
  rw [map_pow,h,one_pow]

/-- Disjoint double transpositions give one independent bit for each
four physical wires. -/
theorem exists_alternating_elementary_binary_embedding {k n : ℕ} (hkn : 4*k ≤ n) :
    ∃ φ : (Fin k → Multiplicative (ZMod 2)) →* alternatingGroup (Fin n),
      Function.Injective φ := by
  classical
  let e : Fin k × Fin 4 ↪ Fin n :=
    ⟨fun a => ⟨4*a.1.val+a.2.val,by
        have := a.1.isLt
        have := a.2.isLt
        omega⟩,fun a b h => by
      have := a.2.isLt
      have := b.2.isLt
      have hab := congrArg Fin.val h
      change 4*a.1.val+a.2.val = 4*b.1.val+b.2.val at hab
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  let slots : (Fin k → Multiplicative (ZMod 2)) →* Equiv.Perm (Fin k × Fin 4) :=
    { toFun := fun x => Equiv.prodCongrRight (fourSlotAction ∘ x)
      map_one' := by
        apply Equiv.ext
        rintro ⟨i,j⟩
        change (i,fourSlotAction 1 j) = (i,j)
        simp only [map_one,Equiv.Perm.one_apply]
      map_mul' := by
        intro x y
        apply Equiv.ext
        rintro ⟨i,j⟩
        change (i,fourSlotAction (x i * y i) j) =
          (i,fourSlotAction (x i) (fourSlotAction (y i) j))
        simp only [map_mul,Equiv.Perm.mul_apply] }
  have hinj : Function.Injective slots := fun x y h => by
    funext i
    apply fourSlotAction_injective
    apply Equiv.ext
    intro j
    exact congrArg Prod.snd (congrArg (fun t : Equiv.Perm (Fin k × Fin 4) => t (i,j)) h)
  let s := (Equiv.Perm.viaEmbeddingHom e).comp slots
  have hs (x : Fin k → Multiplicative (ZMod 2)) : s x ∈ alternatingGroup (Fin n) := by
    apply Equiv.Perm.mem_alternatingGroup.mpr
    change Equiv.Perm.sign (Equiv.Perm.viaEmbedding (Equiv.prodCongrRight (fourSlotAction ∘ x)) e) = 1
    rw [Equiv.Perm.viaEmbedding, Equiv.Perm.sign_extendDomain, Equiv.Perm.sign_prodCongrRight]
    simp [fourSlotAction_even]
  refine ⟨s.codRestrict _ hs,fun x y h => ?_⟩
  exact hinj (Equiv.Perm.viaEmbeddingHom_injective e (congrArg Subtype.val h))

/-- The simultaneous sign eigenvalues faithfully encode an elementary
abelian two-group acting on a vector space of odd characteristic. -/
theorem card_elementary_two_le_pow_defining_degree {A K V : Type*}
    [CommGroup A] [Finite A] [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h2 : (2 : K) ≠ 0) (hsq : ∀ a : A, a^2 = 1)
    (ρ : A →* Module.End K V) (hρ : Function.Injective ρ) :
    Nat.card A ≤ 2^(Module.finrank K V) := by
  classical
  have hpow (a : A) : ρ a ^ 2 = 1 := by rw [← map_pow,hsq,map_one]
  obtain ⟨b,μ,hμ⟩ := CFSG.GH74.Filter.exists_basis_common_eigenvectors_of_sq_eq_one h2 ρ
    (fun a c => by rw [commute_iff_eq,← map_mul,← map_mul, mul_comm a c]) hpow
  let S : Finset K := {1,-1}
  have hsign (a : A) (i : Fin (Module.finrank K V)) : μ a i ∈ S := by
    have h := congrArg (fun F : Module.End K V => F (b i)) (hpow a)
    simp only [pow_two, Module.End.mul_apply, Module.End.one_apply, hμ, map_smul, smul_smul] at h
    have hz : ((μ a i) * (μ a i) - 1) • b i = 0 := by rw [sub_smul,h,one_smul,sub_self]
    have h' : μ a i * μ a i = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (b.ne_zero i))
    rcases mul_self_eq_one_iff.mp h' with hp | hn
    · simp [S,hp]
    · simp [S,hn]
  let f : A → (Fin (Module.finrank K V) → S) := fun a i => ⟨μ a i,hsign a i⟩
  have hf : Function.Injective f := fun a c h => by
    apply hρ
    apply b.ext
    intro i
    have he : μ a i = μ c i := congrArg Subtype.val (congrFun h i)
    rw [hμ,hμ,he]
  have hS : Nat.card S ≤ 2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact Finset.card_le_two
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fun,Nat.card_fin] at hle
  exact hle.trans (Nat.pow_le_pow_left hS _)

private theorem binary_bit_sq : ∀ x : Multiplicative (ZMod 2), x^2 = 1 := by
  decide +kernel

/-- An alternating wire subgroup embedded in a faithful odd-characteristic
action bounds the dimension through its disjoint double transpositions. -/
theorem defining_degree_lower_bound_of_alternating_embedding {N : Type} [Group N] {d : ℕ}
    (a : alternatingGroup (Fin (d+1)) →* N) (ha : Function.Injective a)
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h2 : (2 : K) ≠ 0) (ρ : N →* Module.End K V) (hρ : Function.Injective ρ) :
    (d+1)/4 ≤ Module.finrank K V := by
  let k := (d+1)/4
  obtain ⟨φ,hφ⟩ := exists_alternating_elementary_binary_embedding (k := k) (n := d+1) (by omega)
  let R := (ρ.comp a).comp φ
  have hR : Function.Injective R := hρ.comp (ha.comp hφ)
  have hb (x : Fin k → Multiplicative (ZMod 2)) : x^2 = 1 := by
    funext i
    exact binary_bit_sq (x i)
  have hc := card_elementary_two_le_pow_defining_degree h2 hb R hR
  rw [Nat.card_fun,Nat.card_fin] at hc
  change Nat.card (ZMod 2) ^ k ≤ _ at hc
  rw [Nat.card_zmod] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hc


variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- A faithful odd-characteristic defining action of a normal Pauli
subgroup must have dimension at least one quarter of the wire count. -/
theorem actualPauli_defining_degree_lower_bound
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hd : 4 ≤ d) (N : Subgroup (linearPauliAction s L hN).range)
    [N.Normal] [Group.IsSolvable (Outer N)]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N)))
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h2 : (2 : K) ≠ 0) (ρ : N →* Module.End K V) (hρ : Function.Injective ρ) :
    (d+1)/4 ≤ Module.finrank K V := by
  obtain ⟨a,ha⟩ := actualPauli_alternating_embeds_faithful_normal s L hN hperm hd N hfaith
  exact defining_degree_lower_bound_of_alternating_embedding a ha h2 ρ hρ

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
