import AdditiveDichotomyRebuild.NativeParityLabelIrreducibility
import AdditiveDichotomyRebuild.NativeExtraspecialSymplecticDegree

/-! An extraspecial subgroup from complementary physical blocks places
its central block-parity ray in the ambient Pauli group. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySymplecticRefinements
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeExtraspecialSymplecticOrbit
open CFSG.FeitThompson Function QuadraticMap
open NativePauliEvenToUnary (naturalLabelEquiv)
open NativePauliNormalizerTrace
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [Group E]

private theorem center_generator_mem_of_normal_ne_bot (hE : IsExtraspecial 2 E)
    {z : E} (hz : Subgroup.zpowers z = Subgroup.center E) (ho : orderOf z = 2)
    {N : Subgroup E} [hN : N.Normal] (hne : N ≠ ⊥) : z ∈ N := by
  classical
  obtain ⟨⟨x,hx⟩,hx1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hx1 : x ≠ 1 := fun he => hx1' (Subtype.ext he)
  by_cases hc : x ∈ Subgroup.center E
  · exact ((center_elem_eq_one_or_generator hz ho hc).resolve_left hx1) ▸ hx
  · obtain ⟨y,hy⟩ := not_forall.mp (mt Subgroup.mem_center_iff.mpr hc)
    have hxy : ⁅y,x⁆ ∈ Subgroup.center E := by
      rw [hE.center_eq_commutator]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x)
    have he : ⁅y,x⁆ ≠ 1 := mt commutatorElement_eq_one_iff_mul_comm.mp hy
    have hm : ⁅y,x⁆ ∈ N :=
      N.mul_mem (hN.conj_mem x hx y) (N.inv_mem hx)
    exact ((center_elem_eq_one_or_generator hz ho hxy).resolve_left he) ▸ hm

/-- A too-small binary symplectic image kills the center of an extraspecial
group of the stated order, even when the action has an unknown kernel. -/
theorem central_involution_eq_one_of_small_symplectic_degree {r : ℕ} (hE : IsExtraspecial 2 E)
    (hr : 0 < r) (hcard : Nat.card E = 2^(2*r+1))
    {z : E} (hz : Subgroup.zpowers z = Subgroup.center E) (ho : orderOf z = 2)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (ρ : E →* (V ≃ₗ[ZMod 2] V)) (hIso : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (hsmall : Module.finrank (ZMod 2) V < r+3) : ρ z = 1 := by
  have := hE.finite
  have hn : ρ.ker ≠ ⊥ := by
    intro hbot
    have hlarge := finrank_ge_of_faithful_symplectic hE hr hcard hz ho B hAlt hB ρ
      ((MonoidHom.ker_eq_bot_iff ρ).mp hbot) hIso
    exact (Nat.not_lt_of_ge hlarge) hsmall
  exact center_generator_mem_of_normal_ne_bot hE hz ho hn

variable {d r : ℕ} {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]

local instance : Fact (∀ p : Label d, p*p=1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

/-- In the literal ambient sector, the center of the given complementary
block group lies in the represented Pauli subgroup. The map may be given
directly on the joint projective sector, through its actual label quotient. -/
theorem extraspecial_center_mem_canonicalPaulis
    (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set (ProjectiveMatrixGroup ι)))
    (h : ∀ p, labelProjective s p ∈ sectorImage u)
    (hE : IsExtraspecial 2 E) (hr : 0 < r) (hcard : Nat.card E = 2^(2*r+1))
    {z : E} (hz : Subgroup.zpowers z = Subgroup.center E) (ho : orderOf z = 2)
    (j : E →* sectorImage u)
    (hsmall : 2*d < r+3) :
    j z ∈ pauliImage s u h := by
  let _ := canonicalPauliNormal s u hn h
  obtain ⟨e,_⟩ := canonicalPauliQuotient s u hn h
  let f : sectorImage u →* canonicalLabelQuotient s u hn :=
    e.toMonoidHom.comp (QuotientGroup.mk' (pauliImage s u h))
  let ρ : E →* HyperbolicLinear d :=
    (canonicalLabelQuotient s u hn).subtype.comp (f.comp j)
  let w := (naturalLabelEquiv d).symm
  let B := LinearMap.compl₁₂ (form s) w.toLinearMap w.toLinearMap
  have hAlt : B.IsAlt := fun x => form_alternating s (w x)
  have hNd : B.Nondegenerate := by
    constructor
    · intro x hx
      apply w.injective
      rw [map_zero]
      apply (form_nondegenerate s).1
      intro y
      obtain ⟨y,rfl⟩ := w.surjective y
      exact hx y
    · intro y hy
      apply w.injective
      rw [map_zero]
      apply (form_nondegenerate s).2
      intro x
      obtain ⟨x,rfl⟩ := w.surjective x
      exact hy x
  have hIso (g : E) (x y : HyperbolicSpace d) : B (ρ g x) (ρ g y) = B x y := by
    obtain ⟨a,ha⟩ := canonicalLabelProjection_surjective s u hn (f (j g))
    change B ((f (j g)).val x) ((f (j g)).val y) = B x y
    rw [← ha]
    let τ := labelAut (canonicalLabelProjection s u hn a : HyperbolicLinear d)
    change binaryValue s (τ (Multiplicative.ofAdd x)) (τ (Multiplicative.ofAdd y)) =
        binaryValue s (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
    simp only [binaryValue,NativeParityPrimeCore.pairing_preserved_of_realizesAction s
      (u a) τ (canonicalLabelProjection_realizes s u hn a)]
  have hf : Module.finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace, two_mul]
  have hc := central_involution_eq_one_of_small_symplectic_degree hE hr hcard hz ho B
    hAlt hNd ρ hIso (hf.symm ▸ hsmall)
  have hquot : f (j z) = 1 := Subtype.ext hc
  apply (QuotientGroup.eq_one_iff _).mp
  apply e.injective
  change f (j z) = e 1
  rwa [map_one]

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
