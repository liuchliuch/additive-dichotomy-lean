import AdditiveDichotomyRebuild.Reconstruction.NormalRestrictionProjection
import AdditiveDichotomyRebuild.Reconstruction.IntertwinerTransport

/-! Conjugation transports the space of `H`-intertwiners from a simple
constituent into the ambient representation, where `H` is normal in `G`. For an
irreducible finite-dimensional representation of `G`, these spaces have the
same dimension for all simple constituents of the restriction. -/
namespace AdditiveDichotomyRebuild.IntertwinerTransport
variable {K J U W V Z : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

/-- Change source and target by the same surjective reindexing of equations. -/
noncomputable def simultaneousTransport
    (a : J → Module.End K U) (b : J → Module.End K V)
    (c : J → Module.End K W) (d : J → Module.End K Z)
    (σ : J → J) (hσ : Function.Surjective σ)
    (e : U ≃ₗ[K] W) (E : V ≃ₗ[K] Z)
    (he : ∀ j x, e (a (σ j) x) = c j (e x))
    (hE : ∀ j x, E (b (σ j) x) = d j (E x)) :
    homSpace a b ≃ₗ[K] homSpace c d where
  toFun f := ⟨(E.toLinearMap.comp f.val).comp e.symm.toLinearMap, by
    intro j x
    change E (f.val (e.symm (c j x))) = d j (E (f.val (e.symm x)))
    have hx : e.symm (c j x) = a (σ j) (e.symm x) := by
      apply e.injective
      simpa using (he j (e.symm x)).symm
    rw [hx, f.property, hE]⟩
  invFun f := ⟨(E.symm.toLinearMap.comp f.val).comp e.toLinearMap, by
    intro j x
    obtain ⟨i, rfl⟩ := hσ j
    change E.symm (f.val (e (a (σ i) x))) = b (σ i) (E.symm (f.val (e x)))
    apply E.injective
    simp only [LinearEquiv.apply_symm_apply]
    rw [he, f.property, hE]
    simp⟩
  left_inv f := by apply Subtype.ext; ext x; simp
  right_inv f := by apply Subtype.ext; ext x; simp
  map_add' f q := by apply Subtype.ext; ext x; simp
  map_smul' r f := by apply Subtype.ext; ext x; simp
end AdditiveDichotomyRebuild.IntertwinerTransport

namespace AdditiveDichotomyRebuild.NormalMultiplicityTransport
open NormalInvariantTransport IsotypicConstituentBridge IsotypicConjugation
open IntertwinerTransport
variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
variable (hn : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)

def ambientAction (h : H) : Module.End K V := (ρ h.val).toLinearMap

def subgroupConjugation (g : G) (h : H) : H :=
  ⟨g⁻¹ * h.val * g, by simpa using hn g⁻¹ h.val h.property⟩

theorem subgroupConjugation_surjective (g : G) :
    Function.Surjective (subgroupConjugation H hn g) := by
  intro h
  refine ⟨⟨g * h.val * g⁻¹, hn g h.val h.property⟩, ?_⟩
  apply Subtype.ext
  simp [subgroupConjugation, mul_assoc]

/-- f is sent to rho(g) ∘ f ∘ rho(g)^(-1) on the translated carrier. -/
noncomputable def conjugateHom (P : Constituent ρ H) (g : G) :
    homSpace (restrictedEnd ρ H P) (ambientAction ρ H) ≃ₗ[K]
      homSpace (restrictedEnd ρ H (translated ρ H hn P g)) (ambientAction ρ H) :=
  simultaneousTransport _ _ _ _ (subgroupConjugation H hn g)
    (subgroupConjugation_surjective H hn g)
    (carrierTransport ρ P.val g) (ρ g)
    (fun h x => (transport_covariance ρ H hn P g h x).symm)
    (by
      intro h x
      change ρ g (ρ (g⁻¹ * h.val * g) x) = ρ h.val (ρ g x)
      have hh : g * (g⁻¹ * h.val * g) = h.val * g := by simp [mul_assoc]
      simpa using congrArg (fun t : G => ρ t x) hh)

/-- The dimension of the space of H-intertwiners from the simple
constituent to the ambient representation. -/
noncomputable def homMultiplicity (P : Constituent ρ H) : ℕ :=
  Module.finrank K (homSpace (restrictedEnd ρ H P) (ambientAction ρ H))

theorem homMultiplicity_conjugate (P : Constituent ρ H) (g : G) :
    homMultiplicity ρ H P = homMultiplicity ρ H (translated ρ H hn P g) :=
  (conjugateHom ρ H hn P g).finrank_eq

include hn in
/-- Equal intrinsic Hom dimensions for all actual simple constituents.
Coverage is obtained from the constructed finite orbit direct chain. -/
theorem homMultiplicity_eq [FiniteDimensional K V]
    (hirr : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule K V))
    (P Q : Constituent ρ H) : homMultiplicity ρ H P = homMultiplicity ρ H Q := by
  obtain ⟨gs, hc⟩ := exists_finite_orbit_direct_chain_from_bot
    ρ H hn hirr P.val P.property
  obtain ⟨g, hg, e, he⟩ := every_constituent_iso_orbit_factor
    ρ H hn P.val Q.val P.property Q.property gs hc
  calc
    homMultiplicity ρ H P = homMultiplicity ρ H (translated ρ H hn P g) :=
      homMultiplicity_conjugate ρ H hn P g
    _ = homMultiplicity ρ H Q :=
      (transport (restrictedEnd ρ H Q)
        (restrictedEnd ρ H (translated ρ H hn P g)) (ambientAction ρ H) e he).finrank_eq
end AdditiveDichotomyRebuild.NormalMultiplicityTransport
