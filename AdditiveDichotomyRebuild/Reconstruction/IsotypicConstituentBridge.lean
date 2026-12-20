import AdditiveDichotomyRebuild.Reconstruction.IsotypicActualClasses
import AdditiveDichotomyRebuild.Reconstruction.NormalSimpleTransport

/-! The restriction of the ambient action to each simple `H`-invariant subspace
defines its constituent class. For a given family of these subspaces, the
product of their carriers can be grouped by equivariant isomorphism class. -/
namespace AdditiveDichotomyRebuild.IsotypicConstituentBridge
open NormalInvariantTransport IsotypicActualClasses IsotypicFiberGrouping
variable {K G V I : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]
variable (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)

abbrev Constituent := {P : Submodule K V // IsSimpleInvariant ρ H P}

/-- Restrict the original action to an actual invariant carrier. -/
def restrictedEnd (P : Constituent ρ H) (h : H) : Module.End K P.val where
  toFun x := ⟨ρ h.val x.val, P.property.1 h.val h.property x.val x.property⟩
  map_add' x y := by apply Subtype.ext; exact map_add (ρ h.val) x.val y.val
  map_smul' c x := by apply Subtype.ext; exact map_smul (ρ h.val) c x.val

@[simp] theorem restrictedEnd_apply (P : Constituent ρ H) (h : H) (x : P.val) :
    (restrictedEnd ρ H P h x : V) = ρ h.val x.val := rfl

theorem restrictedEnd_one (P : Constituent ρ H) :
    restrictedEnd ρ H P 1 = LinearMap.id := by
  ext x
  simp [restrictedEnd]

theorem restrictedEnd_mul (P : Constituent ρ H) (h k : H) :
    restrictedEnd ρ H P (h * k) =
      (restrictedEnd ρ H P h).comp (restrictedEnd ρ H P k) := by
  ext x
  simp [restrictedEnd]

variable (P : I → Constituent ρ H)
abbrev Carrier (i : I) : Type _ := (P i).val

noncomputable def constituentClass (i : I) :=
  label (Carrier ρ H P) (fun j => restrictedEnd ρ H (P j)) i

/-- Class equality means actual equivariant linear isomorphism, not an
externally supplied numerical or classification certificate. -/
theorem constituentClass_eq_iff (i j : I) :
    constituentClass ρ H P i = constituentClass ρ H P j ↔
      ∃ e : (P i).val ≃ₗ[K] (P j).val,
        ∀ h : H, ∀ x, e (restrictedEnd ρ H (P i) h x) =
          restrictedEnd ρ H (P j) h (e x) :=
  label_eq_iff (Carrier ρ H P) (fun j => restrictedEnd ρ H (P j)) i j

noncomputable def groupedCarriers :=
  regroup (Carrier ρ H P) (fun j => restrictedEnd ρ H (P j))

end AdditiveDichotomyRebuild.IsotypicConstituentBridge
