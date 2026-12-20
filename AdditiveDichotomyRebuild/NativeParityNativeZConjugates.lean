import AdditiveDichotomyRebuild.NativeParityPhysicalOverlap
import AdditiveDichotomyRebuild.NativeParityPhysicalTranslation
import AdditiveDichotomyRebuild.ComputationalAxisDephasing
import AdditiveDichotomyRebuild.NativeParityExtraspecialUnary

/-! The single-wire operators and their actual conjugates by native gates
form one bounded-support family of represented sector rays. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis GlobalCommonDiagonal
open ComputationalAxisControl TensorFrameReflection
open OneSiteOverlapRigidity OneSiteCoefficientExtraction

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem place_unaryZ {k n : ℕ} (p : Placement k n) (j : Fin k) :
    place p (zPauli j) = zPauli (p j) := by
  rw [← siteOperator_pauliZ j,← siteOperator_pauliZ (p j),
    siteOperator_eq_place,siteOperator_eq_place,← place_trans]
  rfl

variable (G : GateLibrary)

abbrev NativeZIndex := Option (Σ a : Fin G.size, Fin (G.arity a))

def nativeZWidth : NativeZIndex G → ℕ
  | none => 1
  | some ⟨a,_⟩ => G.arity a

def nativeZMatrix : (t : NativeZIndex G) → QubitMatrix (nativeZWidth G t)
  | none => zPauli (0 : Fin 1)
  | some ⟨a,j⟩ => G.matrix a * zPauli j * (G.matrix a).conjTranspose

private theorem nativeZMatrix_hermitian (t : NativeZIndex G) : TailHermitian (nativeZMatrix G t) := by
  cases t with
  | none => exact zPauli_hermitian _
  | some t =>
    rcases t with ⟨a,j⟩
    simp only [TailHermitian,nativeZMatrix,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      zPauli_hermitian]
    exact (mul_assoc _ _ _).symm

private theorem unaryZ_unitary {k : ℕ} (j : Fin k) : IsUnitary (zPauli j) := by
  constructor <;> rw [zPauli_hermitian,zPauli_mul_self]

private theorem nativeZMatrix_unitary (t : NativeZIndex G) : IsUnitary (nativeZMatrix G t) := by
  cases t with
  | none => exact unaryZ_unitary _
  | some t =>
    rcases t with ⟨a,j⟩
    exact ((G.unitary a).mul (unaryZ_unitary j)).mul (conjTranspose_isUnitary (G.unitary a))

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P] {d : ℕ} {e : Bit}
variable (s : System P (parityLabels (d+1) e))
variable (hParity : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
variable (hA : representedPauli s ≤ parityProjectiveWidthGroup G (d+1) e hParity)
variable (hC : ((representedPauli s).subgroupOf (parityProjectiveWidthGroup G (d+1) e hParity)).Characteristic)
variable (hz : ∀ j : Fin (d+1), project (sectorZUnit e j) ∈ representedPauli s)

include hA hC hz in
theorem nativeZMatrix_sectorPauli (t : NativeZIndex G) (p : Placement (nativeZWidth G t) (d+1)) :
    PreservesPhysicalParity (place p (nativeZMatrix G t)) ∧
      ∃ U : MatUnit (parityLabels (d+1) e),
        (U : Mat (parityLabels (d+1) e)) = tensorZParityRestriction e (place p (nativeZMatrix G t)) ∧
          project U ∈ representedPauli s := by
  cases t with
  | none =>
    simp only [nativeZMatrix,place_unaryZ]
    exact ⟨unaryZ_preserves_parity _, sectorZUnit e (p (0 : Fin 1)), sectorZUnit_val e (p (0 : Fin 1)), hz (p (0 : Fin 1))⟩
  | some t =>
    obtain ⟨a,j⟩ := t
    let g₀ : GateApplication G (d+1) := ⟨a,p⟩
    let g : widthGroup G (d+1) := ⟨nativeGateUnit g₀,nativeGateUnit_mem_widthGroup g₀⟩
    let u := parityWidthRepresentation G (d+1) e hParity g
    have he : place p (nativeZMatrix G (some ⟨a,j⟩)) =
        g.val.val * zPauli (p j) * (g⁻¹).val.val := by
      simp only [nativeZMatrix,place_mul,place_unaryZ,← place_conjTranspose]
      rfl
    rw [he]
    have hPz := unaryZ_preserves_parity (p j)
    let v := sectorZUnit e (p j)
    refine ⟨((hParity g).mul hPz).mul (hParity g⁻¹),u*v*u⁻¹,?_,?_⟩
    · simp only [Units.val_mul]
      change tensorZParityRestriction e g.val.val * (v : Mat (parityLabels (d+1) e)) *
        tensorZParityRestriction e (g⁻¹).val.val = _
      rw [sectorZUnit_val,parityRestriction_mul ((hParity g).mul hPz),parityRestriction_mul (hParity g)]
    · have hu : project u ∈ parityProjectiveWidthGroup G (d+1) e hParity := ⟨g,rfl⟩
      have hn := normalizer_le_of_characteristic hA hC ((parityProjectiveWidthGroup G (d+1) e hParity).le_normalizer hu)
      rw [map_mul,map_mul,map_inv]
      exact (Subgroup.mem_normalizer_iff.mp hn _).mp (hz (p j))

variable [Fact (∀ p : P, p*p=1)]

include hA hC hz in
/-- One actual common frame for all original unary Z conjugates and the
original unary Z itself, from data on one literal parity sector. -/
theorem common_frame_of_nativeZ_sectorPaulis
    (hwidth : ∀ t u : NativeZIndex G, nativeZWidth G t + nativeZWidth G u < d+1) :
    HasCommonDiagonalFrame (nativeZWidth G) (nativeZMatrix G) ∨
      HasCommonSignedPauliTensorFrame (nativeZWidth G) (nativeZMatrix G) :=
  common_frame_of_sectorPauli_family s (nativeZWidth G) (nativeZMatrix G) hwidth
    (nativeZMatrix_hermitian G) (nativeZMatrix_unitary G) (nativeZMatrix_sectorPauli G s hParity hA hC hz)

section Extraspecial

open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySymplecticRefinements
open NativeExtraspecialPauliFrameBilinear QuadraticMap

local instance : Fact (∀ p : Label d, p*p=1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd
    (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

/-- The complementary-block extraspecial input on one original width
reconstructs one common physical frame for Z and all its native conjugates. -/
theorem common_frame_of_extraspecial_blocks {k r : ℕ}
    (t : System (Label d) (parityLabels (d+1) e))
    (htA : representedPauli t ≤ parityProjectiveWidthGroup G (d+1) e hParity)
    (htC : ((representedPauli t).subgroupOf (parityProjectiveWidthGroup G (d+1) e hParity)).Characteristic)
    (hirr : LabelIrreducible t (parityProjectiveWidthGroup G (d+1) e hParity) htA htC)
    (hlarge : 3 < d+1) (harity : ∀ a : Fin G.size, G.arity a + 1 < d+1)
    (hk : 0 < k) (hproper : k < d+1) (hr : 0 < r) (hsmall : 2*d < r+3)
    (hblock : ∀ S : Finset (Fin (d+1)), S.card = k →
      ExtraspecialBlockWitness (r := r) (parityProjectiveWidthGroup G (d+1) e hParity) S)
    (hwidth : ∀ t u : NativeZIndex G, nativeZWidth G t + nativeZWidth G u < d+1) :
    HasCommonDiagonalFrame (nativeZWidth G) (nativeZMatrix G) ∨
      HasCommonSignedPauliTensorFrame (nativeZWidth G) (nativeZMatrix G) :=
  common_frame_of_nativeZ_sectorPaulis G t hParity htA htC
    (unary_mem_of_extraspecial_block_witnesses G t hParity htA htC hirr hlarge harity
      hk hproper hr hsmall hblock) hwidth

end Extraspecial

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
