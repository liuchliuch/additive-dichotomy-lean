import AdditiveDichotomyRebuild.NativeParitySubdirect
import AdditiveDichotomyRebuild.NativeParityOrthogonalGraphCoupling
import Mathlib.Algebra.Module.ZMod

/-! Self-centralization and irreducibility on actual Pauli labels give
the sector normal-subgroup condition used by Goursat. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]

variable (s : System (Label d) ι) (u : Γ →* MatUnit ι)
variable (h : ∀ p, labelProjective s p ∈ sectorImage u)

abbrev pauliImage := (sectorPauli s u h).range

theorem sectorPauli_injective : Function.Injective (sectorPauli s u h) :=
  fun _ _ he => projective_representatives_injective s (congrArg Subtype.val he)

theorem pauliImage_selfCentralizing :
    Subgroup.centralizer (pauliImage s u h : Set (sectorImage u)) = pauliImage s u h := by
  apply le_antisymm
  · intro x hx
    obtain ⟨g,hg⟩ := x.property
    change project (u g) = x.val at hg
    obtain ⟨p,hp⟩ := projective_centralizer_representative s (u g) (fun r => by
      have hr := hx (sectorPauli s u h r) ⟨r,rfl⟩
      have he := congrArg Subtype.val hr
      change project (s.representative r) * x.val = x.val * project (s.representative r) at he
      rwa [hg])
    exact ⟨p,Subtype.ext (hp.symm.trans hg)⟩
  · rintro _ ⟨p,rfl⟩ _ ⟨r,rfl⟩
    rw [← map_mul, ← map_mul, mul_comm r p]

variable {Q : Subgroup (HyperbolicLinear d)} (q : Γ →* Q)
variable (hu : ∀ g, RealizesAction s (u g) (labelAut (q g : HyperbolicLinear d)))

include hu in
theorem sectorPauli_conjugation (g : Γ) (p : Label d) :
    sectorProjection u g * sectorPauli s u h p * (sectorProjection u g)⁻¹ =
      sectorPauli s u h (labelAut (q g : HyperbolicLinear d) p) := by
  apply Subtype.ext
  change project (u g) * project (s.representative p) * (project (u g))⁻¹ =
    project (s.representative (labelAut (q g : HyperbolicLinear d) p))
  simpa only [map_mul, map_inv] using hu g p

include hu in
theorem pauliImage_normal : (pauliImage s u h).Normal where
  conj_mem := by
    rintro _ ⟨p,rfl⟩ g
    obtain ⟨z,rfl⟩ := (project.comp u).rangeRestrict_surjective g
    rw [sectorPauli_conjugation s u h q hu]
    exact ⟨_,rfl⟩

instance : IsMulCommutative (pauliImage s u h) := by
  apply isMulCommutative_iff.mpr
  intro a b
  obtain ⟨p,hp⟩ := a.property
  obtain ⟨r,hr⟩ := b.property
  apply Subtype.ext
  change a.val * b.val = b.val * a.val
  rw [← hp, ← hr, ← map_mul, ← map_mul, mul_comm p r]

theorem pauliImage_ne_bot (hd : 0 < d) : pauliImage s u h ≠ ⊥ := by
  intro he
  let i : Fin d := ⟨0,hd⟩
  let p : Label d := Multiplicative.ofAdd (Pi.single i 1,0)
  have hp : sectorPauli s u h p ∈ pauliImage s u h := ⟨p,rfl⟩
  have h1 : sectorPauli s u h p = 1 := by simpa only [he,Subgroup.mem_bot] using hp
  have hp' : p = 1 := (sectorPauli_injective s u h) (h1.trans (map_one _).symm)
  have hcoord := congrArg (fun r : Label d => r.toAdd.1 i) hp'
  simp [p] at hcoord

/-- The actual inclusion representation of the subgroup of linear Pauli
label automorphisms. -/
def labelRepresentation (Q : Subgroup (HyperbolicLinear d)) :
    Representation (ZMod 2) Q (HyperbolicSpace d) where
  toFun g := g.val.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

include hu in
theorem normalContains_pauliImage_of_irreducible
    (hq : Function.Surjective q) (hi : IsIrreducible (labelRepresentation Q)) :
    NormalContains (pauliImage s u h) := by
  have := pauliImage_normal s u h q hu
  apply normalContains_of_selfCentralizing _ (pauliImage_selfCentralizing s u h)
  intro N hN
  let K : Submodule (ZMod 2) (HyperbolicSpace d) :=
    AddSubgroup.toZModSubmodule 2 (N.comap (sectorPauli s u h)).toAddSubgroup'
  let T : Subrepresentation (labelRepresentation Q) := {
    toSubmodule := K
    apply_mem_toSubmodule := by
      intro g x hx
      obtain ⟨z,rfl⟩ := hq g
      change sectorPauli s u h (Multiplicative.ofAdd x) ∈ N at hx
      change sectorPauli s u h (labelAut (q z : HyperbolicLinear d) (Multiplicative.ofAdd x)) ∈ N
      rw [← sectorPauli_conjugation s u h q hu]
      exact hN.conj_mem _ hx _ }
  have : IsIrreducible (labelRepresentation Q) := hi
  rcases eq_bot_or_eq_top T with hbot | htop
  · left
    apply le_bot_iff.mp
    rintro x ⟨hxN,⟨p,hp⟩⟩
    have hpK : p.toAdd ∈ T := by
      change sectorPauli s u h p ∈ N
      exact hp ▸ hxN
    rw [hbot] at hpK
    have hp1 : p = 1 := congrArg Multiplicative.ofAdd (show p.toAdd = 0 from hpK)
    rw [← hp,hp1,map_one]
    exact Subgroup.one_mem _
  · right
    rintro x ⟨p,rfl⟩
    have hpK : p.toAdd ∈ T := by rw [htop]; trivial
    exact hpK

/-- Any graph isomorphism identifies the two intrinsic Pauli subgroups and
gives their actual label equivalence. -/
theorem exists_graph_label_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (t : System (Label d) κ) (v : Γ →* MatUnit κ)
    (ht : ∀ p, labelProjective t p ∈ sectorImage v)
    [(pauliImage s u h).Normal] [(pauliImage t v ht).Normal]
    (hd : 0 < d) (hsN : NormalContains (pauliImage s u h))
    (htN : NormalContains (pauliImage t v ht)) (e : sectorImage u ≃* sectorImage v) :
    ∃ a : Label d ≃* Label d, ∀ p, e (sectorPauli s u h p) = sectorPauli t v ht (a p) := by
  have hp := normalContains_map_eq _ _ (pauliImage_ne_bot s u h hd) (pauliImage_ne_bot t v ht hd)
    hsN htN e
  let a₁ := MonoidHom.ofInjective (sectorPauli_injective s u h)
  let a₂ := MonoidHom.ofInjective (sectorPauli_injective t v ht)
  let m := (e.subgroupMap (pauliImage s u h)).trans (MulEquiv.subgroupCongr hp)
  refine ⟨a₁.trans (m.trans a₂.symm),fun p => ?_⟩
  have he := congrArg Subtype.val (a₂.apply_symm_apply (m (a₁ p)))
  exact he.symm

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
