import AdditiveDichotomyRebuild.NativePauliTwoBlockInclusion
import AdditiveDichotomyRebuild.NativePauliTwoBlockModules
import AdditiveDichotomyRebuild.NativeCFSGG2ModularDegrees

/-! Two-block Pauli inclusion from the actual normal simple core and
the established defining-characteristic degree bounds. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockCoreInclusion

open NativeCharacteristicPCore NativePauliTwoBlockInclusion
open NativePauliTwoBlockModuleBounds NativePauliTwoBlockModules
open Representation
open CFSG.Open (StatedSp)
open NativeCFSGG2ModularDegrees (G2)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {F : Type} [Field F] [Finite F] {s b : ℕ}

theorem symplectic_core_degrees [CharP F 2] (hF : Nat.card F = 2^s) (hbs : 4 ≤ b*s) :
    CoreDegreeBounds (StatedSp b F) (2*b*s) where
  single ρ h := by
    obtain ⟨g,v,hv⟩ := h
    exact NativeCFSGSymplecticModularDegrees.module_finrank_ge_two_mul hF hbs ρ ⟨g,v,hv⟩
  product ρ hl hr := by
    obtain ⟨g,v,hv⟩ := hl
    obtain ⟨a,w,hw⟩ := hr
    have h := NativeCFSGSymplecticModularDegrees.product_module_finrank_ge_four_mul
      hF hbs ρ ⟨g,v,hv⟩ ⟨a,w,hw⟩
    convert h using 1
    ring

theorem g2_core_degrees (hF : Nat.card F = 2^s) (hs : 2 ≤ s) :
    CoreDegreeBounds (G2 F) (6*s) where
  single ρ h := by
    obtain ⟨g,v,hv⟩ := h
    exact NativeCFSGG2ModularDegrees.module_finrank_ge_six_mul hF hs ρ ⟨g,v,hv⟩
  product ρ hl hr := by
    obtain ⟨g,v,hv⟩ := hl
    obtain ⟨a,w,hw⟩ := hr
    have h := NativeCFSGG2ModularDegrees.product_module_finrank_ge_twelve_mul
      hF hs ρ ⟨g,v,hv⟩ ⟨a,w,hw⟩
    convert h using 1
    ring

section StandardCore
variable {T V : Type} [Group T] [Finite T] [AddCommGroup V] [Module Binary V]
  [FiniteDimensional Binary V]

theorem no_faithful_symplectic_extension [CharP F 2]
    (hF : Nat.card F = 2^s) (hbs : 4 ≤ b*s)
    (q : T →* StatedSp b F) (hq : Function.Surjective q)
    (hp : IsPGroup 2 q.ker) (hK : q.ker ≠ ⊥)
    (ρ : Representation Binary (T × T) V) (hd : Module.finrank Binary V ≤ 2*(2*b*s)) :
    ¬ Function.Injective ρ := by
  let : IsSimpleGroup (StatedSp b F) :=
    NativeCFSGSymplecticModularDegrees.statedSp_isSimple hF hbs
  apply no_faithful_product q hq hp hK
    NativeCFSGSymplecticModularDegrees.statedSp_center_eq_bot
    (by simpa only [mul_assoc] using Nat.mul_pos (by decide : 0 < 2) (show 0 < b*s by omega)) (symplectic_core_degrees hF hbs) ρ hd

theorem no_faithful_g2_extension (hF : Nat.card F = 2^s) (hs : 2 ≤ s)
    (q : T →* G2 F) (hq : Function.Surjective q)
    (hp : IsPGroup 2 q.ker) (hK : q.ker ≠ ⊥)
    (ρ : Representation Binary (T × T) V) (hd : Module.finrank Binary V ≤ 2*(6*s)) :
    ¬ Function.Injective ρ := by
  let : IsSimpleGroup (G2 F) := NativeCFSGG2ModularDegrees.g2_isSimple hF hs
  apply no_faithful_product q hq hp hK
    NativeCFSGG2ModularDegrees.g2_center_eq_bot
    (by omega : 0 < 6*s) (g2_core_degrees hF hs) ρ hd

end StandardCore

/-- The G₂ logical width relation `d = 3s` is absent at a dyadic width. -/
theorem g2_width_ne_power_two (a s : ℕ) : 2^a ≠ 3*s := by
  intro h
  have hd : 3 ∣ (2:ℕ)^a := ⟨s,h⟩
  have := Nat.prime_eq_prime_of_dvd_pow Nat.prime_three Nat.prime_two hd
  omega

variable {B H S X V : Type} [Group B] [Group H] [Group S]
  [AddCommGroup X] [Module Binary X] [AddCommGroup V] [Module Binary V]

theorem lift_twoCore_eq_ker {T : Subgroup B} (q : T →* S) (hq : Function.Surjective q)
    [Finite S] [IsSimpleGroup S] (hc : Subgroup.center S = ⊥) (hp : IsPGroup 2 q.ker) :
    pCore 2 T = q.ker := by
  have hm : ((pCore 2 T).map q).Normal := Subgroup.Normal.map inferInstance q hq
  let : ((pCore 2 T).map q).Normal := hm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((pCore 2 T).map q) with hbot | htop
  · exact le_antisymm ((Subgroup.map_eq_bot_iff _).mp hbot)
      (normal_p_subgroup_le_pCore _ hp)
  · have hp' : IsPGroup 2 ((pCore 2 T).map q) := (pCore_isPGroup 2 T).map q
    rw [htop] at hp'
    exact (ne_of_lt (hp'.of_equiv Subgroup.topEquiv).bot_lt_center hc.symm).elim

theorem lift_center_eq_bot {P T : Subgroup B} [T.Normal] (q : T →* S)
    (hq : Function.Surjective q) [Nontrivial S] (hc : Subgroup.center S = ⊥)
    (hker : q.ker = P.subgroupOf T)
    (labels : Multiplicative X ≃* P) (ρ : Representation Binary B X)
    [IsIrreducible ρ] (hρker : ρ.ker = P)
    (hρ : ∀ g x, (labels (Multiplicative.ofAdd (ρ g x))).val =
      g * (labels (Multiplicative.ofAdd x)).val * g⁻¹) :
    Subgroup.center T = ⊥ := by
  let W := normalFixedSubrepresentation ρ T
  have hw : W = ⊥ := by
    rcases eq_bot_or_eq_top W with h | h
    · exact h
    · exfalso
      obtain ⟨s,hs⟩ := exists_ne (1:S)
      obtain ⟨t,ht⟩ := hq s
      have hρt : t.val ∈ ρ.ker := by
        apply LinearMap.ext
        intro x
        have hx : x ∈ W := by rw [h]; trivial
        exact hx t
      rw [hρker] at hρt
      have ht' : t ∈ q.ker := by rw [hker]; exact hρt
      exact hs (ht.symm.trans ht')
  apply le_antisymm ?_ bot_le
  intro z hz
  have hzS : q z ∈ Subgroup.center S := by
    apply Subgroup.mem_center_iff.mpr
    intro a
    obtain ⟨t,rfl⟩ := hq a
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz t]
  rw [hc] at hzS
  have hqz : z ∈ q.ker := Subgroup.mem_bot.mp hzS
  rw [hker] at hqz
  obtain ⟨x,hx⟩ := labels.surjective ⟨z.val,hqz⟩
  have hxz : (labels x).val = z.val := congrArg Subtype.val hx
  have hfix : Multiplicative.toAdd x ∈ W := by
    intro t
    change ρ t.val (Multiplicative.toAdd x) = Multiplicative.toAdd x
    apply_fun fun y : X => (labels (Multiplicative.ofAdd y)).val
    · change (labels (Multiplicative.ofAdd (ρ t.val (Multiplicative.toAdd x)))).val =
        (labels x).val
      rw [hρ]
      change t.val * (labels x).val * t.val⁻¹ = (labels x).val
      rw [hxz]
      have ht : t.val * z.val = z.val * t.val :=
        congrArg Subtype.val (Subgroup.mem_center_iff.mp hz t)
      rw [ht, mul_assoc, mul_inv_cancel, mul_one]
    · exact Subtype.val_injective.comp labels.injective
  rw [hw] at hfix
  have hx1 : x = 1 := (show Multiplicative.toAdd x = 0 from hfix)
  rw [hx1, map_one, Subgroup.coe_one] at hxz
  exact Subgroup.mem_bot.mpr (Subtype.ext hxz.symm)

/-- On the actual embedded product of two equal blocks, the characteristic
Paulis of each block land in the ambient Pauli subgroup. The simple
quotient map is the original core lift, whose center and two-core are
derived before applying the module obstruction. -/
theorem blockPauli_le_of_core_degrees
    [Finite B] [Finite S] [IsSimpleGroup S] [FiniteDimensional Binary V]
    (P T : Subgroup B) [T.Normal] (A : Subgroup H) [A.Normal]
    (hA : IsPGroup 2 A) (q : T →* S) (hq : Function.Surjective q)
    (hp : IsPGroup 2 q.ker) (hK : q.ker ≠ ⊥) (hc : Subgroup.center S = ⊥)
    (hker : q.ker = P.subgroupOf T)
    (labels : Multiplicative X ≃* P) (ρ : Representation Binary B X)
    [IsIrreducible ρ] (hρker : ρ.ker = P)
    (hρ : ∀ g x, (labels (Multiplicative.ofAdd (ρ g x))).val =
      g * (labels (Multiplicative.ofAdd x)).val * g⁻¹)
    (embed : B × B →* H) (he : Function.Injective embed)
    (swap : H) (hswap : ∀ x : B, embed (1,x) = swap * embed (x,1) * swap⁻¹)
    (ambient : Representation Binary (H ⧸ A) V) (ha : Function.Injective ambient)
    {m : ℕ} (hm : 0 < m) (D : CoreDegreeBounds S m) (hd : Module.finrank Binary V ≤ 2*m) :
    P.map (embed.comp (MonoidHom.inl B B)) ≤ A ∧
      P.map (embed.comp (MonoidHom.inr B B)) ≤ A := by
  have hcore := (lift_twoCore_eq_ker q hq hc hp).trans hker
  have hcenter := lift_center_eq_bot q hq hc hker labels ρ hρker hρ
  rcases blockPauli_inclusion_or_faithful_product P T A hA hcore hcenter
      labels ρ hρ embed he swap hswap ambient ha with h | ⟨σ,hσ⟩
  · exact h
  · exact (no_faithful_product q hq hp hK hc hm D σ hd hσ).elim

end
end AdditiveDichotomyRebuild.NativePauliTwoBlockCoreInclusion
