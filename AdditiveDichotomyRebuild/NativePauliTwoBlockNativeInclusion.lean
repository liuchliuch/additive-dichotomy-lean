import AdditiveDichotomyRebuild.NativePauliTwoBlockCoreInclusion
import AdditiveDichotomyRebuild.NativePauliTwoBlockPhysicalPlacement

/-! The two-block inclusion transported to every literal ordered placement
in the original permutation-augmented native group. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockNativeInclusion

open GateSemantics ProjectiveTower NativeFlowPlacementFamily
open NativePauliTwoBlockModuleBounds NativePauliTwoBlockCoreInclusion
open NativePauliTwoBlockPhysicalPlacement Representation
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev Block (G : GateLibrary) (k : ℕ) := projectiveWidthGroup G k
abbrev Ambient (G : GateLibrary) (k : ℕ) := projectiveWidthGroup G (k+k)

/-- The canonical first block can be carried to every ordered placement
by an actual permutation in the ambient group. -/
theorem all_ordered_blocks_of_left
    (G : GateLibrary) (k : ℕ) (P : Subgroup (Block G k)) (A : Subgroup (Ambient G k)) [A.Normal]
    (hl : P.map (leftProjectiveWidthHom G k) ≤ A)
    (p : Placement k (k+k)) (u : AmbientGroup k) (hu : u ∈ widthGroup G k)
    (hP : (⟨projectivize k u,projectivize_mem_widthGroup hu⟩ : Block G k) ∈ P) :
    ∃ a : Ambient G k, a ∈ A ∧
      a.val = projectivize (k+k) (placementUnitHom p u) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (leftPlacement k) p
    (leftPlacement k).injective p.injective
  have hp : relabelPlacement σ (leftPlacement k) = p := by
    apply Function.Embedding.ext
    exact hσ
  let b : Block G k := ⟨projectivize k u,projectivize_mem_widthGroup hu⟩
  let x := leftProjectiveWidthHom G k b
  have hx : x ∈ A := hl (Subgroup.mem_map_of_mem _ hP)
  let s : Ambient G k :=
    ⟨projectivize (k+k) (physicalPermutationHom (k+k) σ),
      projectivize_mem_widthGroup (physicalPermutation_mem_widthGroup G σ)⟩
  refine ⟨s*x*s⁻¹,Subgroup.Normal.conj_mem inferInstance x hx s,?_⟩
  change projectivize (k+k) (physicalPermutationHom (k+k) σ) * x.val *
    (projectivize (k+k) (physicalPermutationHom (k+k) σ))⁻¹ =
      projectivize (k+k) (placementUnitHom p u)
  have hx' : x.val = projectivize (k+k) (placementUnitHom (leftPlacement k) u) :=
    leftProjectiveWidthHom_apply G k hu
  rw [hx', ← map_inv, ← map_mul, ← map_mul, ← hp, placementUnitHom_relabel]

/-- Actual native block Pauli inclusion under the proved dimension bounds
for its original simple core. The product embedding, physical swap, and
transport to every placement are all constructed. -/
theorem native_placed_pauli_of_core_degrees
    {S X V : Type} [Group S] [IsSimpleGroup S] [Finite S]
    [AddCommGroup X] [Module Binary X] [AddCommGroup V] [Module Binary V]
    [FiniteDimensional Binary V]
    (G : GateLibrary) (k : ℕ) [Finite (Block G k)]
    (P T : Subgroup (Block G k)) [T.Normal] (A : Subgroup (Ambient G k)) [A.Normal]
    (hA : IsPGroup 2 A) (q : T →* S) (hq : Function.Surjective q)
    (hp : IsPGroup 2 q.ker) (hK : q.ker ≠ ⊥) (hc : Subgroup.center S = ⊥)
    (hker : q.ker = P.subgroupOf T)
    (labels : Multiplicative X ≃* P) (ρ : Representation Binary (Block G k) X)
    [IsIrreducible ρ] (hρker : ρ.ker = P)
    (hρ : ∀ g x, (labels (Multiplicative.ofAdd (ρ g x))).val =
      g * (labels (Multiplicative.ofAdd x)).val * g⁻¹)
    (ambient : Representation Binary ((Ambient G k) ⧸ A) V) (ha : Function.Injective ambient)
    {m : ℕ} (hm : 0 < m) (D : CoreDegreeBounds S m) (hd : Module.finrank Binary V ≤ 2*m)
    (p : Placement k (k+k)) (u : AmbientGroup k) (hu : u ∈ widthGroup G k)
    (hP : (⟨projectivize k u,projectivize_mem_widthGroup hu⟩ : Block G k) ∈ P) :
    ∃ a : Ambient G k, a ∈ A ∧ a.val = projectivize (k+k) (placementUnitHom p u) := by
  have h := (blockPauli_le_of_core_degrees P T A hA q hq hp hK hc hker labels ρ hρker hρ
    (twoBlockEmbedding G k) (twoBlockEmbedding_injective G k)
    (blockSwapElement G k) (twoBlockEmbedding_swap G k) ambient ha hm D hd).1
  have hl : (twoBlockEmbedding G k).comp (MonoidHom.inl (Block G k) (Block G k)) =
      leftProjectiveWidthHom G k := by
    apply MonoidHom.ext
    exact twoBlockEmbedding_left G k
  rw [hl] at h
  exact all_ordered_blocks_of_left G k P A h p u hu hP

end
end AdditiveDichotomyRebuild.NativePauliTwoBlockNativeInclusion
