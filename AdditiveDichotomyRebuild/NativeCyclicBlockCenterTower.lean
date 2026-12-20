import AdditiveDichotomyRebuild.NativeCyclicWeilTwists
import AdditiveDichotomyRebuild.NativePauliTwoBlockPhysicalPlacement

/-! Literal placement of a perfect width core into every derived term of
the actual doubled physical width group. The cubic center's scalar phase
is fixed by the checked perfect-lift normalization. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics ProjectiveTower NativeFlowPlacementFamily
open NativePauliTwoBlockPhysicalPlacement NativeCanonicalWeilOrbits
open NativeCanonicalWeilTypes NativeExtraspecialOperatorBasis
open NativeExtraspecialPauliFrameProjective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem placementUnitHom_mem_doubled_widthGroup {G : GateLibrary} {k : ℕ}
    (p : Placement k (k+k)) {u : AmbientGroup k} (hu : u ∈ widthGroup G k) :
    placementUnitHom p u ∈ widthGroup G (k+k) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (leftPlacement k) p
    (leftPlacement k).injective p.injective
  have hp : relabelPlacement σ (leftPlacement k) = p := Function.Embedding.ext hσ
  rw [← hp, placementUnitHom_relabel]
  have hs := physicalPermutation_mem_widthGroup G σ
  have hb := placementUnitHom_left_mem_widthGroup hu
  exact (widthGroup G (k+k)).mul_mem ((widthGroup G (k+k)).mul_mem hs hb)
    ((widthGroup G (k+k)).inv_mem hs)

def doubledWidthPlacementHom (G : GateLibrary) {k : ℕ} (p : Placement k (k+k)) :
    widthGroup G k →* widthGroup G (k+k) :=
  ((placementUnitHom p).comp (widthGroup G k).subtype).codRestrict (widthGroup G (k+k))
    (fun u => placementUnitHom_mem_doubled_widthGroup p u.property)

theorem perfect_image_mem_derivedSeries {H J : Type*} [Group H] [Group J]
    [Group.IsPerfect H] (f : H →* J) (m : ℕ) (g : H) :
    f g ∈ derivedSeries J m := by
  apply map_derivedSeries_le_derivedSeries f m
  exact Subgroup.mem_map_of_mem f (by simp)

theorem placed_perfect_core_mem_derivedSeries {K : Type*} [Group K] [Group.IsPerfect K]
    (G : GateLibrary) {k : ℕ} (p : Placement k (k+k))
    (ρ : K →* AmbientGroup k) (hρ : ∀ g, ρ g ∈ widthGroup G k) (m : ℕ) (g : K) :
    doubledWidthPlacementHom G p ⟨ρ g,hρ g⟩ ∈ derivedSeries (widthGroup G (k+k)) m := by
  exact perfect_image_mem_derivedSeries
    ((doubledWidthPlacementHom G p).comp (ρ.codRestrict (widthGroup G k) hρ)) m g

/-- An actual local cubic center belongs to every ambient derived term.
Its physical matrix is the ordinary placed tensor power of the unary
generator. The hypothesis is the projective center identification. -/
theorem placed_collective_center_mem_derivedSeries
    {K : Type} [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 4)
    (G : GateLibrary) {k : ℕ} (hk : 4 ≤ k) (p : Placement k (k+k))
    (ρ : StandardSU K k →* AmbientGroup k) (hρ : ∀ g, ρ g ∈ widthGroup G k)
    (z : StandardSU K k) (hz : z^3 = 1) (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D)
    (hD₃ : D^3 = 1) (hDdet : D.det = 1)
    (hP : project (ρ z) = project (collectiveUnit D k hU)) (m : ℕ) :
    ∃ w : widthGroup G (k+k), w ∈ derivedSeries (widthGroup G (k+k)) m ∧
      (w.val : QubitMatrix (k+k)) = place p (tensorPower D k) := by
  let _ := standardSU_isPerfect hK hk
  have he := lift_cubic_central_eq_collective hK hk ρ z hz D hU hD₃ hDdet hP
  refine ⟨doubledWidthPlacementHom G p ⟨ρ z,hρ z⟩,
    placed_perfect_core_mem_derivedSeries G p ρ hρ m z, ?_⟩
  change (placementUnitHom p (ρ z) : QubitMatrix (k+k)) = _
  rw [he, placementUnitHom_val]
  rfl

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
