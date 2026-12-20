import AdditiveDichotomyRebuild.GateSemantics
import AdditiveDichotomyRebuild.OneSitePauliAlgebra
import Mathlib.InformationTheory.Hamming

/-!
# Literal computational slices and transverse matrix support

Every slice retains an ordered subset of physical qubits and fixes every
other qubit to the same complete computational input and output string.
No normalization or ancillary-state oracle is used.
-/
namespace AdditiveDichotomyRebuild.ComputationalSlicing

open GateSemantics
open scoped BigOperators
noncomputable section

/-- Hermiticity is kept as a separate hypothesis. This is the full
antidiagonal support characterization of the transverse tensor space. -/
def IsTransverse {n : ℕ} (A : QubitMatrix n) : Prop :=
  ∀ y x, (∃ i : Fin n, y i = x i) → A y x = 0

/-- Actual one-qubit computational compression at a specified physical port. -/
def unarySlice {n : ℕ} (A : QubitMatrix n) (i : Fin n) (z : Bits n) :
    Matrix Bit Bit ℂ :=
  fun b c => A (Function.update z i b) (Function.update z i c)

/-- The retained wire order is the canonical finite-set enumeration. -/
def slicePlacement {n : ℕ} (s : Finset (Fin n)) : Placement s.card n :=
  ⟨fun i => ((s.equivFin).symm i).val,
    fun i j h => (s.equivFin).symm.injective (Subtype.ext h)⟩

/-- Fill every unretained wire from a complete computational endpoint. -/
def sliceState {n : ℕ} (s : Finset (Fin n)) (z : Bits n) (x : Bits s.card) : Bits n :=
  fun i => if hi : i ∈ s then x (s.equivFin ⟨i, hi⟩) else z i

@[simp] theorem sliceState_at_placement {n : ℕ} (s : Finset (Fin n))
    (z : Bits n) (x : Bits s.card) (i : Fin s.card) :
    sliceState s z x (slicePlacement s i) = x i := by
  change sliceState s z x ((s.equivFin).symm i).val = x i
  simp [sliceState]

theorem sliceState_off {n : ℕ} (s : Finset (Fin n)) (z : Bits n)
    (x : Bits s.card) (i : Fin n) (hi : i ∉ s) :
    sliceState s z x i = z i := by simp [sliceState, hi]

/-- A principal submatrix, with all auxiliary endpoints explicitly fixed. -/
def computationalSlice {n : ℕ} (A : QubitMatrix n) (s : Finset (Fin n))
    (z : Bits n) : QubitMatrix s.card :=
  A.submatrix (sliceState s z) (sliceState s z)

theorem sliceState_injective {n : ℕ} (s : Finset (Fin n)) (z : Bits n) :
    Function.Injective (sliceState s z) := by
  intro x y h
  funext i
  have hi := congrFun h (slicePlacement s i)
  simpa only [sliceState_at_placement] using hi

theorem computationalSlice_hermitian {n : ℕ} {A : QubitMatrix n}
    (hA : A.conjTranspose = A) (s : Finset (Fin n)) (z : Bits n) :
    (computationalSlice A s z).conjTranspose = computationalSlice A s z := by
  simp only [computationalSlice, Matrix.conjTranspose_submatrix, hA]

theorem unarySlice_hermitian {n : ℕ} {A : QubitMatrix n}
    (hA : A.conjTranspose = A) (i : Fin n) (z : Bits n) :
    (unarySlice A i z).conjTranspose = unarySlice A i z := by
  change (A.submatrix (Function.update z i) (Function.update z i)).conjTranspose = _
  rw [Matrix.conjTranspose_submatrix, hA]
  rfl

theorem computationalSlice_scalar {n : ℕ} (c : ℂ) (s : Finset (Fin n))
    (z : Bits n) : computationalSlice (c • (1 : QubitMatrix n)) s z = c • 1 := by
  ext y x
  simp [computationalSlice, Matrix.one_apply, Matrix.submatrix_apply,
    (sliceState_injective s z).eq_iff]

@[simp] theorem computationalSlice_sub {n : ℕ} (A B : QubitMatrix n)
    (s : Finset (Fin n)) (z : Bits n) :
    computationalSlice (A - B) s z = computationalSlice A s z - computationalSlice B s z := rfl

end
end AdditiveDichotomyRebuild.ComputationalSlicing
