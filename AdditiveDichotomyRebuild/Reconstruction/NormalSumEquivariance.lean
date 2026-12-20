import AdditiveDichotomyRebuild.Reconstruction.NormalIteratedSum

/-!
# Equivariance of summation over orbit factors

For a normal subgroup `H`, each translate of an `H`-invariant subspace
carries the restricted action of `H`. Summation intertwines the coordinatewise
action on these factors with the ambient action, also when the sum includes
an initial invariant subspace.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

def restrictedAction (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (Q : Submodule K V) (hQ : IsInvariant ρ H Q) (h : H) : Q →ₗ[K] Q where
  toFun x := ⟨ρ h.val x.val, hQ h.val h.property x.val x.property⟩
  map_add' x y := by apply Subtype.ext; exact (ρ h.val).map_add _ _
  map_smul' a x := by apply Subtype.ext; exact (ρ h.val).map_smul _ _

def orbitFactorSum (ρ : G →* (V ≃ₗ[K] V)) (P : Submodule K V) :
    (gs : List G) → OrbitFactors ρ P gs → V
  | [], x => x.val
  | _ :: gs, x => x.1.val + orbitFactorSum ρ P gs x.2

def orbitFactorAction (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (P : Submodule K V) (hP : IsInvariant ρ H P) (h : H) :
    (gs : List G) → OrbitFactors ρ P gs → OrbitFactors ρ P gs
  | [], x => ⟨ρ h.val x.val, by
      have hx : x.val = 0 := x.property
      simp [hx]⟩
  | g :: gs, x =>
      (restrictedAction ρ H (translate ρ g P)
        (invariant_translate ρ H hnormal P hP g) h x.1,
       orbitFactorAction ρ H hnormal P hP h gs x.2)

theorem orbitFactorSum_equivariant
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (P : Submodule K V) (hP : IsInvariant ρ H P) (h : H)
    (gs : List G) (x : OrbitFactors ρ P gs) :
    orbitFactorSum ρ P gs (orbitFactorAction ρ H hnormal P hP h gs x) =
      ρ h.val (orbitFactorSum ρ P gs x) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [orbitFactorAction, orbitFactorSum, restrictedAction]
    rw [ih, map_add]
    rfl

theorem initialAndOrbitSum_equivariant
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (P Q : Submodule K V) (hP : IsInvariant ρ H P)
    (hQ : IsInvariant ρ H Q) (h : H) (gs : List G)
    (q : Q) (x : OrbitFactors ρ P gs) :
    ((restrictedAction ρ H Q hQ h q : Q) : V) +
        orbitFactorSum ρ P gs (orbitFactorAction ρ H hnormal P hP h gs x) =
      ρ h.val ((q : V) + orbitFactorSum ρ P gs x) := by
  rw [orbitFactorSum_equivariant]
  exact ((ρ h.val).map_add _ _).symm

end AdditiveDichotomyRebuild.NormalInvariantTransport
