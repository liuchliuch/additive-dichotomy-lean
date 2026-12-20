import AdditiveDichotomyRebuild.NativeParitySubdirectPauli

/-! A sector graph carries the actual Pauli label actions into one another. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace
open Function

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {ι κ Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [Group Γ]

private def labelAdditive (a : Label d ≃* Label d) : HyperbolicSpace d ≃+ HyperbolicSpace d where
  toFun x := (a (Multiplicative.ofAdd x)).toAdd
  invFun x := (a.symm (Multiplicative.ofAdd x)).toAdd
  left_inv x := congrArg Multiplicative.toAdd (a.symm_apply_apply (Multiplicative.ofAdd x))
  right_inv x := congrArg Multiplicative.toAdd (a.apply_symm_apply (Multiplicative.ofAdd x))
  map_add' x y := congrArg Multiplicative.toAdd (map_mul a (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))

def labelLinear (a : Label d ≃* Label d) : HyperbolicLinear d :=
  (labelAdditive a).toLinearEquiv (fun c x => ZMod.map_smul (labelAdditive a) c x)

@[simp] theorem labelLinear_apply (a : Label d ≃* Label d) (x : HyperbolicSpace d) :
    labelLinear a x = (a (Multiplicative.ofAdd x)).toAdd := rfl

variable {Q R : Subgroup (HyperbolicLinear d)}
variable (s : System (Label d) ι) (t : System (Label d) κ)
variable (u : Γ →* MatUnit ι) (v : Γ →* MatUnit κ)
variable (hs : ∀ p, labelProjective s p ∈ sectorImage u)
variable (ht : ∀ p, labelProjective t p ∈ sectorImage v)
variable (q : Γ →* Q) (r : Γ →* R)
variable (hu : ∀ g, RealizesAction s (u g) (labelAut (q g : HyperbolicLinear d)))
variable (hv : ∀ g, RealizesAction t (v g) (labelAut (r g : HyperbolicLinear d)))

include hu hv in
theorem graph_equivariant_on_labels (e : sectorImage u ≃* sectorImage v)
    (he : ∀ g, e (sectorProjection u g) = sectorProjection v g)
    (a : Label d ≃* Label d)
    (ha : ∀ p, e (sectorPauli s u hs p) = sectorPauli t v ht (a p)) :
    ∀ g x, labelLinear a ((q g : HyperbolicLinear d) x) = (r g : HyperbolicLinear d) (labelLinear a x) := by
  intro g x
  let p : Label d := Multiplicative.ofAdd x
  have h₁ := congrArg e (sectorPauli_conjugation s u hs q hu g p)
  simp only [map_mul, map_inv, he, ha] at h₁
  have h₂ := sectorPauli_conjugation t v ht r hv g (a p)
  have ha' := (sectorPauli_injective t v ht) (h₁.symm.trans h₂)
  exact congrArg Multiplicative.toAdd ha'

/-- Compatibility of the actual linear actions gives an equivalence of
their actual quotient images, commuting with both quotient projections. -/
theorem exists_quotient_equiv_of_label_conjugacy (a : HyperbolicLinear d)
    (hq : Surjective q) (hr : Surjective r)
    (ha : ∀ g x, a ((q g : HyperbolicLinear d) x) = (r g : HyperbolicLinear d) (a x)) :
    ∃ f : Q ≃* R, (∀ g, f (q g) = r g) ∧
      ∀ (g : Q) x, a (g.val x) = (f g).val (a x) := by
  let F := MulAut.conj a
  have hF (g : Γ) : F (q g : HyperbolicLinear d) = (r g : HyperbolicLinear d) := by
    apply LinearEquiv.ext
    intro x
    change a ((q g : HyperbolicLinear d) (a.symm x)) = (r g : HyperbolicLinear d) x
    simpa only [LinearEquiv.apply_symm_apply] using ha g (a.symm x)
  have hmap : Q.map F.toMonoidHom = R := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨g,hg⟩ := hq ⟨y,hy⟩
      have heq : (q g : HyperbolicLinear d) = y := congrArg Subtype.val hg
      rw [← heq]
      change F (q g : HyperbolicLinear d) ∈ R
      rw [hF]
      exact (r g).property
    · intro hx
      obtain ⟨g,hg⟩ := hr ⟨x,hx⟩
      refine ⟨(q g).val,(q g).property,?_⟩
      exact (hF g).trans (congrArg Subtype.val hg)
  let f := (F.subgroupMap Q).trans (MulEquiv.subgroupCongr hmap)
  have hf (g : Γ) : f (q g) = r g := Subtype.ext (hF g)
  refine ⟨f,hf,?_⟩
  intro g x
  obtain ⟨y,rfl⟩ := hq g
  rw [hf]
  exact ha y x

/-- Relabel an actual system without changing any represented matrices. -/
def reindexPauliSystem (a : Label d ≃* Label d) : System (Label d) ι where
  representative p := s.representative (a p)
  unitary p := s.unitary (a p)
  pairing :=
    { toFun := fun p => (s.pairing (a p)).comp a.toMonoidHom
      map_one' := MonoidHom.ext fun p => by simp
      map_mul' p p' := MonoidHom.ext fun r => by simp }
  pairing_injective := by
    intro p r he
    apply a.injective
    apply s.pairing_injective
    apply MonoidHom.ext
    intro g
    obtain ⟨x,rfl⟩ := a.surjective g
    exact congrArg (fun f : Label d →* ℂˣ => f x) he
  conjugation g p := s.conjugation (a g) (a p)
  cardinality := s.cardinality

@[simp] theorem labelProjective_reindexPauliSystem (a : Label d ≃* Label d) (p : Label d) :
    labelProjective (reindexPauliSystem s a) p = labelProjective s (a p) := rfl

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
