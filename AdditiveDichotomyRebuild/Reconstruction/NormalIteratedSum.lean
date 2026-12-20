import AdditiveDichotomyRebuild.Reconstruction.NormalBinarySum

/-!
# Iterated direct sums along an orbit chain

For an `OrbitDirectChain`, successive binary sum equivalences identify the
final subspace with the product of the initial subspace and the nested product
of the translated factors.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

/-- Zero-length product is the actual zero vector space. -/
def OrbitFactors (ρ : G →* (V ≃ₗ[K] V)) (P : Submodule K V) : List G → Type _
  | [] => (⊥ : Submodule K V)
  | g :: gs => (translate ρ g P) × OrbitFactors ρ P gs

instance orbitFactorsAdd (ρ : G →* (V ≃ₗ[K] V)) (P : Submodule K V) :
    (gs : List G) → AddCommGroup (OrbitFactors ρ P gs)
  | [] => inferInstanceAs (AddCommGroup (⊥ : Submodule K V))
  | _ :: gs => by
    letI := orbitFactorsAdd ρ P gs
    exact inferInstanceAs (AddCommGroup (_ × OrbitFactors ρ P gs))

instance orbitFactorsModule (ρ : G →* (V ≃ₗ[K] V)) (P : Submodule K V) :
    (gs : List G) → Module K (OrbitFactors ρ P gs)
  | [] => inferInstanceAs (Module K (⊥ : Submodule K V))
  | _ :: gs => by
    letI := orbitFactorsModule ρ P gs
    exact inferInstanceAs (Module K (_ × OrbitFactors ρ P gs))

noncomputable def prodBottomEquiv (Q : Submodule K V) :
    (Q × (⊥ : Submodule K V)) ≃ₗ[K] Q where
  toFun := Prod.fst
  invFun q := (q, 0)
  left_inv x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (show (x.2 : V) = 0 from x.2.property).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem orbitDirectChain_external_equiv
    (ρ : G →* (V ≃ₗ[K] V)) (P Q R : Submodule K V) (gs : List G)
    (hc : OrbitDirectChain ρ P Q gs R) :
    Nonempty ((Q × OrbitFactors ρ P gs) ≃ₗ[K] R) := by
  induction hc with
  | nil Q => exact ⟨prodBottomEquiv Q⟩
  | @cons Q R g gs hdis hrest ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(LinearEquiv.prodAssoc K Q (translate ρ g P)
      (OrbitFactors ρ P gs)).symm.trans
        ((LinearEquiv.prodCongr (binarySumEquiv Q (translate ρ g P) hdis)
          (LinearEquiv.refl K (OrbitFactors ρ P gs))).trans e)⟩

end AdditiveDichotomyRebuild.NormalInvariantTransport
