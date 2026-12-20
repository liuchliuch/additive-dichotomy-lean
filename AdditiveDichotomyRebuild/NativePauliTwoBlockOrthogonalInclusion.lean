import AdditiveDichotomyRebuild.NativePauliTwoBlockOrthogonalEmbedding
import AdditiveDichotomyRebuild.NativePauliTwoBlockSUInclusion

/-! Split orthogonal core degrees by restricting to its actual embedded
standard unitary subgroup, and the resulting physical Pauli inclusion. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockOrthogonalInclusion

open GateSemantics ProjectiveTower Representation
open NativeCFSGUnitaryModularDegrees NativePauliTwoBlockSUCore
open NativePauliTwoBlockSUInclusion
open NativePauliTwoBlockOrthogonalEmbedding NativePauliTwoBlockNativeInclusion
open NativePauliTwoBlockModuleBounds (CoreDegreeBounds)
open NativeFlowPlacementFamily (placementUnitHom)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem nontrivial_restriction {S G V : Type} [Group S] [Group G] [Nontrivial S]
    [IsSimpleGroup G] [AddCommGroup V] [Module Binary V]
    (f : S →* G) (hf : Function.Injective f) (ρ : Representation Binary G V)
    (hnt : ∃ g v, ρ g v ≠ v) : ∃ s v, ρ (f s) v ≠ v := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker with hb | ht
  · obtain ⟨s,hs⟩ := exists_ne (1:S)
    refine ⟨s, ?_⟩
    by_contra h
    push Not at h
    have hg : f s ∈ ρ.ker := LinearMap.ext h
    rw [hb] at hg
    exact hs (hf ((Subgroup.mem_bot.mp hg).trans (map_one f).symm))
  · obtain ⟨a,v,hv⟩ := hnt
    have he : ρ = 1 := MonoidHom.ker_eq_top_iff.mp ht
    rw [he] at hv
    exact (hv rfl).elim

private theorem target_centerless {S G : Type} [Group S] [Group G]
    [IsSimpleGroup G] [Nontrivial S] (f : S →* G) (hf : Function.Injective f)
    (hc : Subgroup.center S = ⊥) : Subgroup.center G = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with hb | ht
  · exact hb
  · exfalso
    obtain ⟨s,hs⟩ := exists_ne (1:S)
    apply hs
    apply Subgroup.mem_bot.mp
    rw [← hc]
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply hf
    rw [map_mul,map_mul]
    have hs : f s ∈ Subgroup.center G := by rw [ht]; trivial
    exact Subgroup.mem_center_iff.mp hs (f x)

/-- An actual split orthogonal core at dyadic width has both binary
degree bounds. The unitary subgroup used in the restriction is built
from CFSG's Hermitian norm form and explicit isometry to the split model. -/
theorem omega_plus_core_data {n : ℕ} (hn : 16 ≤ n) (hdyadic : ∃ a : ℕ, n = 2^a) :
    IsSimpleGroup (StandardOmegaPlus n) ∧ Subgroup.center (StandardOmegaPlus n) = ⊥ ∧
      CoreDegreeBounds (StandardOmegaPlus n) (2*n) := by
  let F := GaloisField 2 2
  have hF : Nat.card F = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨a,ha⟩ := hdyadic
  have heventhree : Even n ∧ ¬ 3 ∣ n := by
    constructor
    · rw [ha, even_iff_two_dvd]
      have ha1 : 1 ≤ a := by
        by_contra h
        have ha0 : a = 0 := by omega
        simp [ha0] at ha
        omega
      simpa only [pow_one] using pow_dvd_pow 2 ha1
    · rw [ha]
      intro h
      have := Nat.prime_eq_prime_of_dvd_pow Nat.prime_three Nat.prime_two h
      omega
  obtain ⟨hsu,hcenter⟩ := simple_centerless_su hF (by omega : 5 ≤ n) heventhree.2
  let : IsSimpleGroup (StandardSU F n) := hsu
  obtain ⟨f,hf⟩ := exists_standard_su_embedding hF (by omega : 5 ≤ n) heventhree.1
  have hΩ := standardOmegaPlus_simple (by omega : 3 ≤ n)
  let : IsSimpleGroup (StandardOmegaPlus n) := hΩ
  have D₀ := su_core_degrees hF (show 9 ≤ n by omega)
  refine ⟨hΩ, target_centerless f hf hcenter, ?_⟩
  constructor
  · intro U _ _ _ ρ h
    obtain ⟨g,v,hv⟩ := nontrivial_restriction f hf ρ (by
      obtain ⟨y,w,hy⟩ := h
      exact ⟨y,w,hy⟩)
    exact D₀.single (ρ.comp f) ⟨g,v,hv⟩
  · intro U _ _ _ ρ hl hr
    obtain ⟨g,v,hgv⟩ := nontrivial_restriction f hf (ρ.comp (MonoidHom.inl _ _)) (by
      obtain ⟨y,w,hy⟩ := hl
      exact ⟨y,w,hy⟩)
    obtain ⟨s,w,hsw⟩ := nontrivial_restriction f hf (ρ.comp (MonoidHom.inr _ _)) (by
      obtain ⟨y,u,hu⟩ := hr
      exact ⟨y,u,hu⟩)
    have hl' : ∃ g v, (ρ.comp (f.prodMap f)) (g,1) v ≠ v := by
      refine ⟨g,v,?_⟩
      change ρ (f g, f 1) v ≠ v
      rw [map_one]
      exact hgv
    have hr' : ∃ s w, (ρ.comp (f.prodMap f)) (1,s) w ≠ w := by
      refine ⟨s,w,?_⟩
      change ρ (f 1,f s) w ≠ w
      rw [map_one]
      exact hsw
    exact D₀.product (ρ.comp (f.prodMap f)) hl' hr'

/-- Every original placed block Pauli belongs to the ambient Pauli group
in the split orthogonal simple core case. -/
theorem native_placed_pauli_of_omega_plus_core
    {X V : Type} [AddCommGroup X] [Module Binary X] [AddCommGroup V] [Module Binary V]
    [FiniteDimensional Binary V] (G : GateLibrary) (k : ℕ) [Finite (Block G k)]
    (hk : 16 ≤ k) (hdyadic : ∃ a : ℕ, k = 2^a)
    (P T : Subgroup (Block G k)) [T.Normal] (A : Subgroup (Ambient G k)) [A.Normal]
    (hA : IsPGroup 2 A) (q : T →* StandardOmegaPlus k) (hq : Function.Surjective q)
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
  obtain ⟨hsimple,hcenter,D⟩ := omega_plus_core_data hk hdyadic
  let : IsSimpleGroup (StandardOmegaPlus k) := hsimple
  have hd' : Module.finrank Binary V ≤ 2*(2*k) := by
    rw [show 2*(2*k) = 4*k by ring]
    exact hd
  exact native_placed_pauli_of_core_degrees G k P T A hA q hq hp hK hcenter hker
    labels ρ hρker hρ ambient ha (by omega) D hd' p u hu hP

end
end AdditiveDichotomyRebuild.NativePauliTwoBlockOrthogonalInclusion
