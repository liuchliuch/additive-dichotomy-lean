import AdditiveDichotomyRebuild.Reconstruction.IsotypicConstituentBridge

/-! Translation by an element of the ambient group preserves isomorphism of
simple modules for a normal subgroup. Conjugating an equivariant equivalence
gives an equivariant equivalence between the translated subspaces. -/
namespace AdditiveDichotomyRebuild.IsotypicConjugation
open NormalInvariantTransport IsotypicConstituentBridge
variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]
variable (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
variable (hn : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)

/-- Carrier transport is not asserted to commute with the unchanged H-action. -/
def carrierTransport (P : Submodule K V) (g : G) :
    P ≃ₗ[K] translate ρ g P where
  toFun x := ⟨ρ g x, ⟨x, x.property, rfl⟩⟩
  invFun y := ⟨ρ g⁻¹ y, by
    rcases y.property with ⟨x, hx, he⟩
    rw [← he]
    simpa using hx⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp
  map_smul' c x := by apply Subtype.ext; simp

abbrev translated (P : Constituent ρ H) (g : G) : Constituent ρ H :=
  ⟨translate ρ g P.val, simple_translate ρ H hn P.val P.property g⟩

/-- The subgroup element must be conjugated on the original carrier. -/
theorem transport_covariance (P : Constituent ρ H) (g : G) (h : H)
    (x : P.val) :
    restrictedEnd ρ H (translated ρ H hn P g) h (carrierTransport ρ P.val g x) =
      carrierTransport ρ P.val g
        (restrictedEnd ρ H P
          ⟨g⁻¹ * h.val * g, by simpa using hn g⁻¹ h.val h.property⟩ x) := by
  apply Subtype.ext
  change ρ h.val (ρ g x.val) = ρ g (ρ (g⁻¹ * h.val * g) x.val)
  have he : h.val * g = g * (g⁻¹ * h.val * g) := by simp [mul_assoc]
  simpa using congrArg (fun t : G => ρ t x.val) he

/-- The transported map is literally rho(g) e rho(g)^(-1). -/
def conjugateIntertwiner (P Q : Constituent ρ H) (g : G)
    (e : P.val ≃ₗ[K] Q.val) :
    (translated ρ H hn P g).val ≃ₗ[K] (translated ρ H hn Q g).val :=
  ((carrierTransport ρ P.val g).symm.trans e).trans (carrierTransport ρ Q.val g)

theorem conjugateIntertwiner_equivariant (P Q : Constituent ρ H) (g : G)
    (e : P.val ≃ₗ[K] Q.val)
    (he : ∀ h : H, ∀ x, e (restrictedEnd ρ H P h x) =
      restrictedEnd ρ H Q h (e x)) :
    ∀ h : H, ∀ x,
      conjugateIntertwiner ρ H hn P Q g e
        (restrictedEnd ρ H (translated ρ H hn P g) h x) =
      restrictedEnd ρ H (translated ρ H hn Q g) h
        (conjugateIntertwiner ρ H hn P Q g e x) := by
  intro h x
  obtain ⟨y, rfl⟩ := (carrierTransport ρ P.val g).surjective x
  rw [transport_covariance]
  simp only [conjugateIntertwiner, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rw [he, transport_covariance]

/-- Thus equal actual classes remain equal under ambient conjugation. -/
theorem conjugation_preserves_iso (P Q : Constituent ρ H) (g : G)
    (he : ∃ e : P.val ≃ₗ[K] Q.val, ∀ h : H, ∀ x,
      e (restrictedEnd ρ H P h x) = restrictedEnd ρ H Q h (e x)) :
    ∃ e : (translated ρ H hn P g).val ≃ₗ[K] (translated ρ H hn Q g).val,
      ∀ h : H, ∀ x,
        e (restrictedEnd ρ H (translated ρ H hn P g) h x) =
          restrictedEnd ρ H (translated ρ H hn Q g) h (e x) := by
  rcases he with ⟨e, he⟩
  exact ⟨conjugateIntertwiner ρ H hn P Q g e,
    conjugateIntertwiner_equivariant ρ H hn P Q g e he⟩
end AdditiveDichotomyRebuild.IsotypicConjugation
