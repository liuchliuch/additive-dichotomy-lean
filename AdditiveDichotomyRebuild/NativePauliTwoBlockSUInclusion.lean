import AdditiveDichotomyRebuild.NativePauliTwoBlockSUCore
import AdditiveDichotomyRebuild.NativePauliTwoBlockSUProductDegree
import AdditiveDichotomyRebuild.NativePauliTwoBlockNativeInclusion

/-! Pauli inclusion on actual ordered placements in the special unitary
core case. The group is the actual standard model, and the degree and
center hypotheses are discharged using its verified module theory. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockSUInclusion

open GateSemantics ProjectiveTower Representation
open NativeCFSGUnitaryModularDegrees NativePauliTwoBlockSUCore
open NativePauliTwoBlockSUBinaryDegree NativePauliTwoBlockSUProductDegree
open NativePauliTwoBlockNativeInclusion
open NativePauliTwoBlockModuleBounds (CoreDegreeBounds)
open NativeFlowPlacementFamily (placementUnitHom)
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

theorem su_core_degrees [IsSimpleGroup (StandardSU F n)]
    (hF : Nat.card F = 4) (hn : 9 ≤ n) : CoreDegreeBounds (StandardSU F n) (2*n) where
  single ρ h := by
    obtain ⟨g,v,hv⟩ := h
    exact binary_su_finrank_ge_twice hF (le_trans (by decide : 5 ≤ 9) hn) ρ ⟨g,v,hv⟩
  product ρ hl hr := by
    obtain ⟨g,v,hgv⟩ := hl
    obtain ⟨t,w,htw⟩ := hr
    have h := binary_su_product_finrank_ge_four hF hn ρ ⟨g,v,hgv⟩ ⟨t,w,htw⟩
    convert h using 1
    ring

/-- The inverse image of an actual normal subgroup of the Pauli
quotient supplies the extension data used by the block theorem. -/
theorem exists_normal_core_lift {B S : Type} [Group B] [Group S]
    (P : Subgroup B) [P.Normal] (hP : IsPGroup 2 P) (hP₀ : P ≠ ⊥)
    (C : Subgroup (B ⧸ P)) [C.Normal] (e : C ≃* S) :
    ∃ T : Subgroup B, T.Normal ∧
      ∃ q : T →* S, Function.Surjective q ∧ IsPGroup 2 q.ker ∧ q.ker ≠ ⊥ ∧
        q.ker = P.subgroupOf T := by
  let π := QuotientGroup.mk' P
  let T := C.comap π
  let g : T →* C := (π.comp T.subtype).codRestrict C (fun x => x.property)
  let q : T →* S := e.toMonoidHom.comp g
  have hT : T.Normal := Subgroup.Normal.comap inferInstance π
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨c,rfl⟩ := e.surjective y
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective P c.val
    have hxT : x ∈ T := by
      change π x ∈ C
      rw [show π x = c.val from hx]
      exact c.property
    refine ⟨⟨x,hxT⟩, ?_⟩
    apply congrArg e
    exact Subtype.ext hx
  have hk : q.ker = P.subgroupOf T := by
    ext x
    change e (g x) = 1 ↔ x.val ∈ P
    rw [← map_one e, e.injective.eq_iff]
    change g x = (1:C) ↔ _
    exact Subtype.ext_iff.trans (QuotientGroup.eq_one_iff x.val)
  have hq₂ : IsPGroup 2 q.ker := by
    let f := T.subtype.comp q.ker.subtype
    let f' := f.codRestrict P (fun x => by
      change x.val.val ∈ P
      exact (show x.val ∈ P.subgroupOf T from hk.le x.property))
    apply hP.of_injective f'
    intro x y he
    have hx := congrArg (fun y : P => y.val) he
    change x.val.val = y.val.val at hx
    exact Subtype.ext (Subtype.ext hx)
  have hn : q.ker ≠ ⊥ := by
    intro he
    obtain ⟨p,hp⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hP₀
    have hpT : p.val ∈ T := by
      change π p.val ∈ C
      have hπ : π p.val = 1 := (QuotientGroup.eq_one_iff p.val).mpr p.property
      rw [hπ]
      exact C.one_mem
    let x : T := ⟨p.val,hpT⟩
    have hx : x ∈ q.ker := by
      rw [hk]
      exact p.property
    rw [he] at hx
    have hx₁ : x = (1:T) := Subgroup.mem_bot.mp hx
    exact hp (Subtype.ext (congrArg (fun y : T => y.val) hx₁))
  exact ⟨T,hT,q,hq,hq₂,hn,hk⟩

/-- The block Pauli image is in the actual ambient Pauli group for every
ordered physical placement, in the dyadic-width special unitary case. -/
theorem native_placed_pauli_of_su_core
    {X V : Type} [AddCommGroup X] [Module Binary X] [AddCommGroup V] [Module Binary V]
    [FiniteDimensional Binary V] (G : GateLibrary) (k : ℕ) [Finite (Block G k)]
    (hF : Nat.card F = 4) (hk : 16 ≤ k) (hdyadic : ∃ a : ℕ, k = 2^a)
    (P T : Subgroup (Block G k)) [T.Normal] (A : Subgroup (Ambient G k)) [A.Normal]
    (hA : IsPGroup 2 A) (q : T →* StandardSU F k) (hq : Function.Surjective q)
    (hp : IsPGroup 2 q.ker) (hK : q.ker ≠ ⊥)
    (hker : q.ker = P.subgroupOf T)
    (labels : Multiplicative X ≃* P) (ρ : Representation Binary (Block G k) X)
    [IsIrreducible ρ] (hρker : ρ.ker = P)
    (hρ : ∀ g x, (labels (Multiplicative.ofAdd (ρ g x))).val =
      g * (labels (Multiplicative.ofAdd x)).val * g⁻¹)
    (ambient : Representation Binary ((Ambient G k) ⧸ A) V) (ha : Function.Injective ambient)
    (hd : Module.finrank Binary V ≤ 4*k)
    (p : Placement k (k+k)) (u : AmbientGroup k) (hu : u ∈ widthGroup G k)
    (hP : (⟨projectivize k u,projectivize_mem_widthGroup hu⟩ : Block G k) ∈ P) :
    ∃ a : Ambient G k, a ∈ A ∧ a.val = projectivize (k+k) (placementUnitHom p u) := by
  have h₃ : ¬ 3 ∣ k := by
    obtain ⟨a, rfl⟩ := hdyadic
    intro h
    have := Nat.prime_eq_prime_of_dvd_pow Nat.prime_three Nat.prime_two h
    omega
  obtain ⟨hsimple,hcenter⟩ := simple_centerless_su hF (by omega : 5 ≤ k) h₃
  let : IsSimpleGroup (StandardSU F k) := hsimple
  have D := su_core_degrees hF (by omega : 9 ≤ k)
  have hd' : Module.finrank Binary V ≤ 2*(2*k) := by
    rw [show 2*(2*k) = 4*k by ring]
    exact hd
  exact native_placed_pauli_of_core_degrees G k P T A hA q hq hp hK hcenter hker
    labels ρ hρker hρ ambient ha (by omega) D hd' p u hu hP

end
end AdditiveDichotomyRebuild.NativePauliTwoBlockSUInclusion
