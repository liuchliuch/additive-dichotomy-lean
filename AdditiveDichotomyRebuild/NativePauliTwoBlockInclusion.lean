import AdditiveDichotomyRebuild.NativeCharacteristicPCore

/-! Group-theoretic reduction for the actual embedded pair of Pauli blocks. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockInclusion

open NativeCharacteristicPCore Representation
open scoped commutatorElement
noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {B H : Type*} [Group B] [Group H]
  {X V : Type*} [AddCommGroup X] [Module (ZMod 2) X]
  [AddCommGroup V] [Module (ZMod 2) V]

theorem intersection_bot_or_contains_pauli (P K : Subgroup B) [K.Normal]
    (labels : Multiplicative X ≃* P) (ρ : Representation (ZMod 2) B X)
    [IsIrreducible ρ]
    (hρ : ∀ g x, (labels (Multiplicative.ofAdd (ρ g x))).val =
      g * (labels (Multiplicative.ofAdd x)).val * g⁻¹) :
    P ⊓ K = ⊥ ∨ P ≤ K := by
  let f := P.subtype.comp labels.toMonoidHom
  let W : Subrepresentation ρ :=
    { toSubmodule := AddSubgroup.toZModSubmodule 2 (K.comap f).toAddSubgroup
      apply_mem_toSubmodule := fun g x hx => by
        change f (Multiplicative.ofAdd x) ∈ K at hx
        change f (Multiplicative.ofAdd (ρ g x)) ∈ K
        change (labels (Multiplicative.ofAdd (ρ g x))).val ∈ K
        rw [hρ]
        exact Subgroup.Normal.conj_mem inferInstance _ hx g }
  rcases eq_bot_or_eq_top W with h | h
  · left
    apply le_antisymm ?_ bot_le
    intro p hp
    obtain ⟨x, hx⟩ := labels.surjective ⟨p, hp.1⟩
    have hm : Multiplicative.toAdd x ∈ W := by
      change (labels x).val ∈ K
      rw [hx]
      exact hp.2
    rw [h] at hm
    have h0 : (Multiplicative.toAdd x : X) = 0 := hm
    have hx1 : x = 1 := h0
    apply Subgroup.mem_bot.mpr
    simpa only [hx1, map_one, Subgroup.coe_one] using (congrArg Subtype.val hx).symm
  · right
    intro p hp
    obtain ⟨x, hx⟩ := labels.surjective ⟨p, hp⟩
    have hm : Multiplicative.toAdd x ∈ W := by rw [h]; trivial
    change (labels x).val ∈ K at hm
    rwa [hx] at hm

/-- A normal subgroup of a product of centerless groups is trivial if its
intersections with both factor subgroups are trivial. -/
theorem normal_prod_eq_bot_of_intersections {T : Type*} [Group T]
    (hcenter : Subgroup.center T = ⊥) (N : Subgroup (T × T)) [N.Normal]
    (hl : ∀ x : T, (x, (1:T)) ∈ N → x = 1)
    (hr : ∀ x : T, ((1:T), x) ∈ N → x = 1) : N = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  have hcomm (y : T × T) : ⁅x,y⁆ ∈ N := by
    rw [commutatorElement_def, mul_assoc, mul_assoc]
    exact N.mul_mem hx (by
      simpa only [mul_assoc] using
        Subgroup.Normal.conj_mem (H := N) inferInstance x⁻¹ (N.inv_mem hx) y)
  have h₁ : x.1 ∈ Subgroup.center T := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hy : (⁅x.1,y⁆, (1:T)) ∈ N := by
      have he : ⁅x, (y, (1:T))⁆ = (⁅x.1,y⁆, (1:T)) := by
        apply Prod.ext
        · rfl
        · change x.2 * 1 * x.2⁻¹ * (1:T)⁻¹ = 1
          simp
      exact he ▸ hcomm (y,1)
    exact (commutatorElement_eq_one_iff_commute.mp (hl _ hy)).symm.eq
  have h₂ : x.2 ∈ Subgroup.center T := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hy : ((1:T), ⁅x.2,y⁆) ∈ N := by
      have he : ⁅x, ((1:T), y)⁆ = ((1:T), ⁅x.2,y⁆) := by
        apply Prod.ext
        · change x.1 * 1 * x.1⁻¹ * (1:T)⁻¹ = 1
          simp
        · rfl
      exact he ▸ hcomm (1,y)
    exact (commutatorElement_eq_one_iff_commute.mp (hr _ hy)).symm.eq
  rw [hcenter] at h₁ h₂
  exact Subgroup.mem_bot.mpr (Prod.ext (Subgroup.mem_bot.mp h₁) (Subgroup.mem_bot.mp h₂))

/-- The block Pauli groups either both lie in the actual ambient Pauli
group or the product of their core lifts acts faithfully on the ambient
binary Pauli labels. The alternative is derived from the actual block
embedding, conjugating swap, and normal subgroup intersections. -/
theorem blockPauli_inclusion_or_faithful_product
    (P T : Subgroup B) (A : Subgroup H) [A.Normal]
    (hA : IsPGroup 2 A) (hcore : pCore 2 T = P.subgroupOf T)
    (hcenter : Subgroup.center T = ⊥)
    (labels : Multiplicative X ≃* P) (ρ : Representation (ZMod 2) B X)
    [IsIrreducible ρ]
    (hρ : ∀ g x, (labels (Multiplicative.ofAdd (ρ g x))).val =
      g * (labels (Multiplicative.ofAdd x)).val * g⁻¹)
    (embed : B × B →* H) (he : Function.Injective embed)
    (swap : H) (hswap : ∀ x : B, embed (1,x) = swap * embed (x,1) * swap⁻¹)
    (ambient : Representation (ZMod 2) (H ⧸ A) V) (ha : Function.Injective ambient) :
    (P.map (embed.comp (MonoidHom.inl B B)) ≤ A ∧
      P.map (embed.comp (MonoidHom.inr B B)) ≤ A) ∨
      ∃ σ : Representation (ZMod 2) (T × T) V, Function.Injective σ := by
  let left := embed.comp (MonoidHom.inl B B)
  let right := embed.comp (MonoidHom.inr B B)
  let K := A.comap left
  let : K.Normal := Subgroup.Normal.comap inferInstance left
  have hk (x : B) : right x ∈ A ↔ x ∈ K := by
    change embed (1,x) ∈ A ↔ embed (x,1) ∈ A
    rw [hswap]
    exact ((Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer_of_normal
      (H := A) (K := ⊤) (show swap ∈ (⊤ : Subgroup H) from trivial))) _).symm
  rcases intersection_bot_or_contains_pauli P K labels ρ hρ with hp | hp
  · right
    let f := embed.comp (T.subtype.prodMap T.subtype)
    let N := A.comap f
    let : N.Normal := Subgroup.Normal.comap inferInstance f
    have hL : Function.Injective (left.comp T.subtype) :=
      fun _ _ h => Subtype.ext (congrArg Prod.fst (he h))
    have hkP : IsPGroup 2 (K.comap T.subtype) := by
      change IsPGroup 2 (A.comap (left.comp T.subtype))
      exact hA.comap_of_injective _ hL
    let : (K.comap T.subtype).Normal := Subgroup.Normal.comap inferInstance T.subtype
    have hle : K.comap T.subtype ≤ P.subgroupOf T := by
      rw [← hcore]
      exact normal_p_subgroup_le_pCore _ hkP
    have hleft (x : T) (hx : x.val ∈ K) : x = 1 := by
      apply Subtype.ext
      apply Subgroup.mem_bot.mp
      rw [← hp]
      exact ⟨hle (show x ∈ K.comap T.subtype from hx), hx⟩
    have hN : N = ⊥ := normal_prod_eq_bot_of_intersections hcenter N
      (fun x hx => hleft x hx) (fun x hx => hleft x ((hk x.val).mp hx))
    let projection := (QuotientGroup.mk' A).comp f
    have hi : Function.Injective projection := by
      apply (MonoidHom.ker_eq_bot_iff _).mp
      rw [← hN]
      ext x
      change QuotientGroup.mk' A (f x) = 1 ↔ f x ∈ A
      exact QuotientGroup.eq_one_iff (f x)
    exact ⟨ambient.comp projection, ha.comp hi⟩
  · left
    exact ⟨Subgroup.map_le_iff_le_comap.mpr hp,
      Subgroup.map_le_iff_le_comap.mpr fun x hx => (hk x).mpr (hp hx)⟩

end
end AdditiveDichotomyRebuild.NativePauliTwoBlockInclusion
