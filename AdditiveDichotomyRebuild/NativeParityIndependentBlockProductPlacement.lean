import AdditiveDichotomyRebuild.NativePauliTwoBlockPhysicalPlacement
import AdditiveDichotomyRebuild.NativeParityProperSupport
import AdditiveDichotomyRebuild.NativeParityBlockToUnary

/-! Faithful embeddings of the actual projective width group into the
projective action on one parity sector of the two-block system. -/
namespace AdditiveDichotomyRebuild.NativeParityIndependentBlockProduct

open GateSemantics ProjectiveTower NumberConservingTower
open NativePauliEvenToUnary NativePauliTwoBlockPhysicalPlacement
open NativeFlowPlacementFamily NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open TensorFrameReflection TensorMonomialReflection OneSitePauliAlgebra
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (G : GateLibrary) {k n : ℕ}

/-- Projectivization of a unit of the physical width group, with its
original projective image as codomain. -/
def widthRay (k : ℕ) : widthGroup G k →* projectiveWidthGroup G k :=
  ((projectivize k).comp (widthGroup G k).subtype).codRestrict _
    (fun u => projectivize_mem_widthGroup u.property)

theorem widthRay_surjective (k : ℕ) : Function.Surjective (widthRay G k) := by
  rintro ⟨_,u,hu,rfl⟩
  exact ⟨⟨u,hu⟩,rfl⟩

private theorem widthRay_eq_one_iff (u : widthGroup G k) : widthRay G k u = 1 ↔
    ∃ c : ℂˣ, (u.val : QubitMatrix k) = (c : ℂ) • (1 : QubitMatrix k) := by
  rw [← Subtype.val_inj]
  exact projectivize_eq_one_iff u.val

variable (p : Placement k n)
    (hp : ∀ u : widthGroup G k, placementUnitHom p u.val ∈ widthGroup G n)
    (e : Bit)
    (hParity : ∀ u : widthGroup G n, PreservesPhysicalParity (u.val : QubitMatrix n))

def placedWidth : widthGroup G k →* widthGroup G n :=
  ((placementUnitHom p).comp (widthGroup G k).subtype).codRestrict _ hp

def placedSectorWidth : widthGroup G k →* parityProjectiveWidthGroup G n e hParity :=
  ((project.comp (parityWidthRepresentation G n e hParity)).rangeRestrict).comp
    (placedWidth G p hp)

private theorem restrict_scalar (e : Bit) (c : ℂ) :
    tensorZParityRestriction e (c • (1 : QubitMatrix n)) = c • 1 := by
  classical
  ext y x
  simp [tensorZParityRestriction, Matrix.one_apply, Subtype.val_inj]

private theorem placedSectorWidth_eq_one_of_scalar (u : widthGroup G k)
    (c : ℂˣ) (hc : (u.val : QubitMatrix k) = (c : ℂ) • (1 : QubitMatrix k)) :
    placedSectorWidth G p hp e hParity u = 1 := by
  apply Subtype.ext
  change project (parityWidthRepresentation G n e hParity (placedWidth G p hp u)) = 1
  have he : parityWidthRepresentation G n e hParity (placedWidth G p hp u) = scalarHom c := by
    apply Units.ext
    change tensorZParityRestriction e (place p (u.val : QubitMatrix k)) = (c : ℂ) • 1
    rw [hc,NativeDeterminantNormalization.place_smul,place_one,restrict_scalar]
  rw [he]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨c,rfl⟩

private theorem placedSectorWidth_scalar_kernel :
    (widthRay G k).ker ≤ (placedSectorWidth G p hp e hParity).ker := by
  intro u hu
  obtain ⟨c,hc⟩ := (widthRay_eq_one_iff G u).mp (MonoidHom.mem_ker.mp hu)
  exact MonoidHom.mem_ker.mpr (placedSectorWidth_eq_one_of_scalar G p hp e hParity u c hc)

/-- The original placed action on the specified parity sector descends
through the original scalar quotient. -/
def placedSectorRay : projectiveWidthGroup G k →* parityProjectiveWidthGroup G n e hParity :=
  let f := widthRay G k
  let q := QuotientGroup.quotientKerEquivOfSurjective (widthRay G k) (widthRay_surjective G k)
  (QuotientGroup.lift f.ker (placedSectorWidth G p hp e hParity)
    (placedSectorWidth_scalar_kernel G p hp e hParity)).comp
    q.symm.toMonoidHom

@[simp] theorem placedSectorRay_widthRay (u : widthGroup G k) :
    placedSectorRay G p hp e hParity (widthRay G k u) = placedSectorWidth G p hp e hParity u := by
  let q := QuotientGroup.quotientKerEquivOfSurjective (widthRay G k) (widthRay_surjective G k)
  have he : q (QuotientGroup.mk' (widthRay G k).ker u) = widthRay G k u := rfl
  change QuotientGroup.lift (widthRay G k).ker (placedSectorWidth G p hp e hParity)
    (placedSectorWidth_scalar_kernel G p hp e hParity)
    (q.symm (widthRay G k u)) = _
  rw [← he,q.symm_apply_apply] <;> rfl

/-- A proper physical placement remains faithful after restriction to
either original total parity sector and quotienting scalar matrices. -/
theorem placedSectorRay_injective {i : Fin n} (hi : i ∉ Set.range p) :
    Function.Injective (placedSectorRay G p hp e hParity) := by
  let : Nonempty (parityLabels n e) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
    exact parityLabels_nonempty
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  obtain ⟨u,rfl⟩ := widthRay_surjective G k a
  rw [placedSectorRay_widthRay] at ha
  have hae := congrArg Subtype.val ha
  change project (parityWidthRepresentation G n e hParity (placedWidth G p hp u)) = 1 at hae
  rw [← map_one project] at hae
  obtain ⟨c,hc⟩ := (project_eq_iff _ _).mp hae
  let U := place p (u.val : QubitMatrix k)
  let W : QubitMatrix n := (c : ℂ) • 1
  have hUW : tensorZParityRestriction e U = tensorZParityRestriction e W := by
    rw [restrict_scalar]
    have he := congrArg (fun t : MatUnit (parityLabels n e) => (t : Mat (parityLabels n e))) hc
    exact he.trans (by simp)
  have hU : U ∈ localSpace (Set.range p) :=
    (localSpace_range_placement p).symm ▸ ⟨(u.val : QubitMatrix k),rfl⟩
  have hWplaced : W = place p ((c : ℂ) • (1 : QubitMatrix k)) := by
    rw [NativeDeterminantNormalization.place_smul,place_one]
  have hW : W ∈ localSpace (Set.range p) := by
    rw [localSpace_range_placement,hWplaced]
    exact ⟨_,rfl⟩
  have hWp : PreservesPhysicalParity W := by
    intro y x h
    have hne : y ≠ x := fun he => h (congrArg (fun t => weight t % 2) he)
    simp [W,hne]
  let S := Finset.univ.map p
  have hS : (S : Set (Fin n)) = Set.range p := by ext j; simp [S]
  have hiS : i ∉ S := fun he => hi (hS ▸ he)
  have hUeq : U = W := parityRestriction_injective_on_localSpace S hiS e
    (hS.symm ▸ hU) (hS.symm ▸ hW) (hParity (placedWidth G p hp u)) hWp hUW
  apply (widthRay_eq_one_iff G u).mpr
  exact ⟨c,NativeInversePlacement.place_injective p (hUeq.trans hWplaced)⟩

variable (hTotal : ∀ u : widthGroup G (k+k), PreservesPhysicalParity (u.val : QubitMatrix (k+k)))

def leftSectorRay (e : Bit) : projectiveWidthGroup G k →* parityProjectiveWidthGroup G (k+k) e hTotal :=
  placedSectorRay G (leftPlacement k) (fun u => placementUnitHom_left_mem_widthGroup u.property) e hTotal

def rightSectorRay (e : Bit) : projectiveWidthGroup G k →* parityProjectiveWidthGroup G (k+k) e hTotal :=
  placedSectorRay G (rightPlacement k) (fun u => placementUnitHom_right_mem_widthGroup u.property) e hTotal

private theorem left_ne_right (i j : Fin k) : leftIndex (m := k) i ≠ rightIndex (n := k) j := by
  intro h
  have he := congrArg splitIndex h
  rw [splitIndex_leftIndex,splitIndex_rightIndex] at he
  cases he

theorem leftSectorRay_injective (hk : 0 < k) (e : Bit) :
    Function.Injective (leftSectorRay G hTotal e) :=
  placedSectorRay_injective G (leftPlacement k) _ e hTotal
    (i := rightIndex (⟨0,hk⟩ : Fin k)) (fun ⟨i,hi⟩ => left_ne_right i _ hi)

theorem rightSectorRay_injective (hk : 0 < k) (e : Bit) :
    Function.Injective (rightSectorRay G hTotal e) :=
  placedSectorRay_injective G (rightPlacement k) _ e hTotal
    (i := leftIndex (⟨0,hk⟩ : Fin k)) (fun ⟨i,hi⟩ => left_ne_right _ i hi.symm)

/-- The two projectivized actions still commute after actual sector
restriction, because both are restrictions of the original placements. -/
theorem leftSectorRay_rightSectorRay_commute (e : Bit) (u v : projectiveWidthGroup G k) :
    Commute (leftSectorRay G hTotal e u) (rightSectorRay G hTotal e v) := by
  obtain ⟨U,rfl⟩ := widthRay_surjective G k u
  obtain ⟨V,rfl⟩ := widthRay_surjective G k v
  simp only [leftSectorRay,rightSectorRay,placedSectorRay_widthRay]
  apply Commute.map (f := (project.comp (parityWidthRepresentation G (k+k) e hTotal)).rangeRestrict)
  show Commute (placedWidth G (leftPlacement k) _ U) (placedWidth G (rightPlacement k) _ V)
  apply Subtype.ext
  exact (placementUnitHom_left_right_commute U.val V.val).eq

end
end AdditiveDichotomyRebuild.NativeParityIndependentBlockProduct
