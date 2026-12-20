import AdditiveDichotomyRebuild.NativeBulkCoordinates
import AdditiveDichotomyRebuild.NativeIrreducibleCoordinateTransport
import AdditiveDichotomyRebuild.NativeInvariantCoordinateMatrices

/-!
# Canonical native bulk and actual irreducible slices in chosen coordinates

Every coordinate basis is selected on the actual invariant subspace. Matrix
unitarity and irreducibility are transported from the original width action.
-/
namespace AdditiveDichotomyRebuild.NativeIrreducibleSliceCoordinates

open GateSemantics ProjectiveTower CanonicalNativeBulk NativeBulkCoordinates
open NativeIrreducibleCoordinateTransport
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

local instance euclideanInner (ι : Type*) [Fintype ι] :
    InnerProductSpace ℂ (EuclideanSpace ℂ ι) := PiLp.innerProductSpace (fun _ : ι => ℂ)

abbrev BulkIndex (G : GateLibrary) (κ : ℝ) (n : ℕ) :=
  Fin (Module.finrank ℂ (bulk G κ n))

/-- The actual original width-group action restricted to the canonical bulk,
expressed in its internally chosen orthonormal basis. -/
def nativeBulkRepresentation (G : GateLibrary) (κ : ℝ) (n : ℕ) :
    widthGroup G n →* Matrix.unitaryGroup (BulkIndex G κ n) ℂ :=
  coordinateRepresentation (bulkSubrepresentation G κ n).toRepresentation
    (subrepresentation_unitary (physicalRepresentation G n)
      (physicalRepresentation_isUnitary G n) (bulkSubrepresentation G κ n))
    (bulkBasis G κ n)

abbrev SliceIndex {G : GateLibrary} {n : ℕ}
    (P : Subrepresentation (physicalRepresentation G n)) :=
  Fin (Module.finrank ℂ P.toSubmodule)

def sliceBasis {G : GateLibrary} {n : ℕ}
    (P : Subrepresentation (physicalRepresentation G n)) :
    OrthonormalBasis (SliceIndex P) ℂ P.toSubmodule :=
  stdOrthonormalBasis ℂ P.toSubmodule

/-- A genuine physical invariant subspace supplies the unitary matrix action. -/
def nativeSliceRepresentation {G : GateLibrary} {n : ℕ}
    (P : Subrepresentation (physicalRepresentation G n)) :
    widthGroup G n →* Matrix.unitaryGroup (SliceIndex P) ℂ :=
  coordinateRepresentation P.toRepresentation
    (subrepresentation_unitary (physicalRepresentation G n)
      (physicalRepresentation_isUnitary G n) P) (sliceBasis P)

theorem nativeSliceRepresentation_irreducible {G : GateLibrary} {n : ℕ}
    (P : Subrepresentation (physicalRepresentation G n))
    [Representation.IsIrreducible P.toRepresentation] :
    Representation.IsIrreducible
      (MultiplicityBellForms.representation (nativeSliceRepresentation P)) :=
  coordinateRepresentation_irreducible P.toRepresentation
    (subrepresentation_unitary (physicalRepresentation G n)
      (physicalRepresentation_isUnitary G n) P) (sliceBasis P)

theorem physicalRepresentation_matrix (G : GateLibrary) (n : ℕ)
    (u : widthGroup G n) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Bits n) ℂ).toBasis
      (EuclideanSpace.basisFun (Bits n) ℂ).toBasis (physicalRepresentation G n u) =
      (NativeBellCharacterBridge.widthUnitaryRepresentation G n u).val := by
  change Matrix.toEuclideanLin.symm (Matrix.toEuclideanLin _) = _
  exact Matrix.toEuclideanLin.symm_apply_apply _

open NativeInvariantCoordinateMatrices NativeBellCharacterBridge
open NativeBellMultiplicityAdapter MultiplicitySliceCompression DesignCommutantGenerators
open ResidualNativeSourceSpan Filter
open scoped Topology

/-- The canonical-bulk matrix intertwines the actual width action. -/
theorem bulkMatrix_intertwines (G : GateLibrary) (κ : ℝ) (n : ℕ)
    (u : widthGroup G n) :
    (widthUnitaryRepresentation G n u).val * bulkMatrix G κ n =
      bulkMatrix G κ n * (nativeBulkRepresentation G κ n u).val := by
  have h := subspaceMatrix_intertwines (physicalRepresentation G n)
    (physicalRepresentation_isUnitary G n) (bulkSubrepresentation G κ n)
    (bulkBasis G κ n) u
  rw [physicalRepresentation_matrix] at h
  exact h

/-- The actual inclusion of a physical invariant subspace into the canonical
bulk, with both orthonormal bases chosen internally. -/
def nativeSliceInclusion (G : GateLibrary) (κ : ℝ) (n : ℕ)
    (P : Subrepresentation (physicalRepresentation G n))
    (hP : P ≤ bulkSubrepresentation G κ n) : Matrix (BulkIndex G κ n) (SliceIndex P) ℂ :=
  nestedMatrix (physicalRepresentation G n) P (bulkSubrepresentation G κ n)
    hP (sliceBasis P) (bulkBasis G κ n)

theorem nativeSliceInclusion_isometry (G : GateLibrary) (κ : ℝ) (n : ℕ)
    (P : Subrepresentation (physicalRepresentation G n))
    (hP : P ≤ bulkSubrepresentation G κ n) :
    (nativeSliceInclusion G κ n P hP).conjTranspose * nativeSliceInclusion G κ n P hP = 1 :=
  nestedMatrix_isometry (physicalRepresentation G n) P (bulkSubrepresentation G κ n)
    hP (sliceBasis P) (bulkBasis G κ n)

theorem nativeSliceInclusion_intertwines (G : GateLibrary) (κ : ℝ) (n : ℕ)
    (P : Subrepresentation (physicalRepresentation G n))
    (hP : P ≤ bulkSubrepresentation G κ n) (u : widthGroup G n) :
    (nativeBulkRepresentation G κ n u).val * nativeSliceInclusion G κ n P hP =
      nativeSliceInclusion G κ n P hP * (nativeSliceRepresentation P u).val :=
  nestedMatrix_intertwines (physicalRepresentation G n) (physicalRepresentation_isUnitary G n)
    P (bulkSubrepresentation G κ n) hP (sliceBasis P) (bulkBasis G κ n) u

/-- The rectangular slice inclusion is literally the physical inclusion of P. -/
theorem bulkMatrix_mul_nativeSliceInclusion (G : GateLibrary) (κ : ℝ) (n : ℕ)
    (P : Subrepresentation (physicalRepresentation G n))
    (hP : P ≤ bulkSubrepresentation G κ n) :
    bulkMatrix G κ n * nativeSliceInclusion G κ n P hP =
      subspaceMatrix P.toSubmodule (sliceBasis P) :=
  subspaceMatrix_mul_nestedMatrix (physicalRepresentation G n) P
    (bulkSubrepresentation G κ n) hP (sliceBasis P) (bulkBasis G κ n)

/-- The native Bell tensor on the actual irreducible physical slice. -/
def nativeSliceBell (G : GateLibrary) (κ : ℝ) (n : ℕ)
    (P : Subrepresentation (physicalRepresentation G n))
    (hP : P ≤ bulkSubrepresentation G κ n) (C : NativeBellForm G) :
    Matrix (SliceIndex P) (SliceIndex P) ℂ :=
  compressedBell (nativeSliceInclusion G κ n P hP) (bulkBellVector (bulkMatrix G κ n) C)

/-- The size of the internally chosen irreducible coordinate register obeys
exactly the intrinsic bulk cutoff; the slice's nonzero carrier follows from
its actual representation irreducibility. -/
theorem nativeSlice_dimension_lower_bound (G : GateLibrary) (κ : ℝ) (n : ℕ)
    (P : Subrepresentation (physicalRepresentation G n))
    (hP : P ≤ bulkSubrepresentation G κ n)
    [Representation.IsIrreducible P.toRepresentation] :
    Real.exp (κ * n) < (Fintype.card (SliceIndex P) : ℝ) := by
  letI : IsSimpleModule (MonoidAlgebra ℂ (widthGroup G n)) P.toRepresentation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule P.toRepresentation).mp inferInstance
  letI : Nontrivial P.toSubmodule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (widthGroup G n)) P.toRepresentation.asModule
  have hne : P.toSubmodule ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp inferInstance
  have hdim := bulk_dimension_lower_bound G κ n P.toSubmodule hP hne
    (fun g x hx => P.apply_mem_toSubmodule g hx)
  simpa only [SliceIndex, Fintype.card_fin] using hdim

/-- Every actual irreducible subrepresentation inside the canonical native
bulk satisfies the original unitary-or-form commutant dichotomy. The caller
supplies only the actual subrepresentation; its matrix representation, bulk
coordinates, slice coordinates, isometries, projections and intertwining
certificates are all constructed above. -/
theorem canonical_actual_irreducible_dichotomy
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : TensorSquareReduction.HasExactUnaryCharacters G)
    (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n in atTop, ∀ (P : Subrepresentation (physicalRepresentation G n))
      (hP : P ≤ bulkSubrepresentation G κ n)
      [Representation.IsIrreducible P.toRepresentation],
      ∃ ξ : widthGroup G n →* ℂˣ,
        pairCommutant (fun u => (nativeSliceRepresentation P u).val) = unitarySpan ∨
          ∃ C : NativeBellForm G, nativeSliceBell G κ n P hP C ≠ 0 ∧
            nativeSliceBell G κ n P hP C ∈
              MultiplicityBellForms.tensorSpace (nativeSliceRepresentation P) ξ ∧
            IsUnit (nativeSliceBell G κ n P hP C) ∧
            ((nativeSliceBell G κ n P hP C).transpose = nativeSliceBell G κ n P hP C ∨
              (nativeSliceBell G κ n P hP C).transpose = -nativeSliceBell G κ n P hP C) ∧
            (Matrix.toLin' (contraction (vec (nativeSliceBell G κ n P hP C)))).range =
              Submodule.span ℂ {vec (nativeSliceBell G κ n P hP C)} ∧
            pairCommutant (fun u => (nativeSliceRepresentation P u).val) =
              formSpan (vec (nativeSliceBell G κ n P hP C)) := by
  filter_upwards [canonical_native_multiplicity_dichotomy G hf hp hm hexact κ hκ] with n hn
  intro P hP hIrred
  letI := nativeSliceRepresentation_irreducible P
  exact hn (BulkIndex G κ n) (SliceIndex P) (nativeBulkRepresentation G κ n)
    (nativeSliceRepresentation P) (bulkMatrix G κ n) (bulkMatrix_isometry G κ n)
    (bulkMatrix_intertwines G κ n) (bulkMatrix_projection G κ n)
    (nativeSliceInclusion G κ n P hP) (nativeSliceInclusion_isometry G κ n P hP)
    (nativeSliceInclusion_intertwines G κ n P hP)

end
end AdditiveDichotomyRebuild.NativeIrreducibleSliceCoordinates
