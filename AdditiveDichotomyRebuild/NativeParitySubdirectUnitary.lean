import AdditiveDichotomyRebuild.NativeParitySubdirectSeparation
import AdditiveDichotomyRebuild.NativeParitySymplecticPairing
import AdditiveDichotomyRebuild.NativeParitySymplecticGraph
import AdditiveDichotomyRebuild.NativeParityPrimeCoreRecognition

/-! The full binary symplectic sector falls under the same native Goursat
reduction. A graph forces equality of the two actual Pauli pairings and
gives a proper affine orbit on their off-diagonal operator lines. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open GateSemantics NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativePauliNormalizerTrace
open NativeParitySymplecticRefinements Representation QuadraticMap Function

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ} {Γ : Type*} [Group Γ]
variable (s t : System (Label (k+1)) (Bits (k+1))) (u v : Γ →* MatUnit (Bits (k+1)))
variable (hs : ∀ p, labelProjective s p ∈ sectorImage u)
variable (ht : ∀ p, labelProjective t p ∈ sectorImage v)
variable [Subgroup.Normal (pauliImage s u hs)] [Subgroup.Normal (pauliImage t v ht)]
variable {Q R : Subgroup (HyperbolicLinear (k+1))} (q : Γ →* Q) (r : Γ →* R)
variable (hu : ∀ g, RealizesAction s (u g) (labelAut (q g : HyperbolicLinear (k+1))))
variable (hv : ∀ g, RealizesAction t (v g) (labelAut (r g : HyperbolicLinear (k+1))))

private theorem pulled_back_binaryValue_eq_polar
    (hfull : Q = hyperbolicSymplectic (k+1)) (hr : Surjective r)
    (a : Label (k+1) ≃* Label (k+1)) (f : Q ≃* R)
    (hf : ∀ (g : Q) x, labelLinear a (g.val x) = (f g).val (labelLinear a x))
    (hv : ∀ g, RealizesAction t (v g) (labelAut (r g : HyperbolicLinear (k+1)))) :
    ∀ p w : Label (k+1), binaryValue t (a p) (a w) =
      polar (hyperbolicForm (k+1)) p.toAdd w.toAdd := by
  let : Fact (∀ p : Label (k+1), p*p=1) := ⟨fun p =>
    congrArg Multiplicative.ofAdd (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩
  let e₀ : HyperbolicSpace (k+1) ≃+ Additive (Label (k+1)) :=
    (labelLinear a).toAddEquiv
  let E : HyperbolicSpace (k+1) ≃ₗ[ZMod 2] Additive (Label (k+1)) :=
    e₀.toLinearEquiv (fun c x => ZMod.map_smul e₀ c x)
  let C : LinearMap.BilinForm (ZMod 2) (HyperbolicSpace (k+1)) :=
    LinearMap.compl₁₂ (form t) E.toLinearMap E.toLinearMap
  have hC (x y : HyperbolicSpace (k+1)) :
      C x y = binaryValue t (a (Multiplicative.ofAdd x)) (a (Multiplicative.ofAdd y)) := rfl
  have hNd : C.Nondegenerate := by
    have htNd := form_nondegenerate t
    constructor
    · intro x hx
      apply E.injective
      rw [map_zero]
      apply htNd.1
      intro y
      obtain ⟨y,rfl⟩ := E.surjective y
      exact hx y
    · intro y hy
      apply E.injective
      rw [map_zero]
      apply htNd.2
      intro x
      obtain ⟨x,rfl⟩ := E.surjective x
      exact hy x
  have hInv (g : Q) (x y : HyperbolicSpace (k+1)) : C (g.val x) (g.val y) = C x y := by
    obtain ⟨z,hz⟩ := hr (f g)
    have hpres := NativeParityPrimeCore.pairing_preserved_of_realizesAction t (v z) _ (hv z)
      (a (Multiplicative.ofAdd x)) (a (Multiplicative.ofAdd y))
    have hx : labelAut (r z).val (a (Multiplicative.ofAdd x)) =
        a (Multiplicative.ofAdd (g.val x)) := by
      change Multiplicative.ofAdd ((r z).val (labelLinear a x)) =
        Multiplicative.ofAdd (labelLinear a (g.val x))
      rw [hz,hf]
    have hy : labelAut (r z).val (a (Multiplicative.ofAdd y)) =
        a (Multiplicative.ofAdd (g.val y)) := by
      change Multiplicative.ofAdd ((r z).val (labelLinear a y)) =
        Multiplicative.ofAdd (labelLinear a (g.val y))
      rw [hz,hf]
    rw [hx,hy] at hpres
    rw [hC,hC]
    simp only [binaryValue,hpres]
  have he := invariant_binary_pairing_eq_polar C hNd (fun g x y => hInv
    ⟨g.val, hfull.symm ▸ g.property⟩ x y)
  intro p w
  have h := congrArg (fun D : LinearMap.BilinForm (ZMod 2) (HyperbolicSpace (k+1)) =>
    D p.toAdd w.toAdd) he
  simpa only [hC, polarBilin_apply_apply, ofAdd_toAdd] using h

include hu hv in
/-- The actual unitary sector images contain the independent product of
their characteristic Pauli subgroups once the left quotient is the full
symplectic group in standard Pauli coordinates. -/
theorem unitary_independent_paulis
    (hk : 3 ≤ k) (hq : Surjective q) (hr : Surjective r)
    (hiq : IsIrreducible (labelRepresentation Q)) (hir : IsIrreducible (labelRepresentation R))
    (hc₁ : HasSimpleCore (sectorImage u ⧸ (pauliImage s u hs)))
    (hc₂ : HasSimpleCore (sectorImage v ⧸ (pauliImage t v ht)))
    (hfull : Q = hyperbolicSymplectic (k+1))
    (hirr : IsIrreducible (offDiagonal u v)) :
    Subgroup.prod (pauliImage s u hs) (pauliImage t v ht) ≤ jointProjectiveImage u v := by
  rcases independent_or_equivariant_graph s t u v hs ht q r hu hv hq hr hiq hir hc₁ hc₂ with
    h | ⟨e,a,f,he,ha,hf⟩
  · exact h
  · let t' := reindexPauliSystem t a
    have ht' : ∀ p, labelProjective t' p ∈ sectorImage v := fun p => ht (a p)
    have hp : ∀ p, e (sectorPauli s u hs p) = sectorPauli t' v ht' p := fun p => ha p
    have hleft := pulled_back_binaryValue_eq_polar s u q hfull hq
      (MulEquiv.refl _) (MulEquiv.refl _) (fun _ _ => rfl) hu
    have hright := pulled_back_binaryValue_eq_polar t v r hfull hr a f hf hv
    have hpair : s.pairing = t'.pairing := by
      let : Fact (∀ p : Label (k+1), p*p=1) := ⟨fun p =>
        congrArg Multiplicative.ofAdd (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩
      apply MonoidHom.ext
      intro p
      apply MonoidHom.ext
      intro w
      apply Units.ext
      change (s.pairing p w : ℂ) = (t.pairing (a p) (a w) : ℂ)
      have hl : binaryValue s p w = polar (hyperbolicForm (k+1)) p.toAdd w.toAdd :=
        hleft p w
      rw [← sign_binaryValue s p w, ← sign_binaryValue t (a p) (a w), hl, hright]
    have hO : hyperbolicOrthogonal (k+1) ≤ Q :=
      hfull.symm ▸ hyperbolicOrthogonal_le_symplectic (k+1)
    have hpol (g : Q) (x y : HyperbolicSpace (k+1)) :
        polar (hyperbolicForm (k+1)) (g.val x) (g.val y) = polar (hyperbolicForm (k+1)) x y :=
      (show g.val ∈ hyperbolicSymplectic (k+1) from hfull ▸ g.property) x y
    exact (symplectic_paired_systems_graph_not_irreducible s t' u v hpair hs ht' e he hp
      (by omega) hO hpol q hq hu hirr).elim

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
