import AdditiveDichotomyRebuild.ComputationalSlicing
import AdditiveDichotomyRebuild.WeakCompressionBounds

/-!
# Computational slices are literal complete-endpoint adjoint compressions

The coordinate map below is a permutation of qubits into retained and pinned
registers, not a unitary change of ancillary state. Both endpoint strings are
identical and specify every pinned wire. This connects the finite slicing
conclusion to the existing weak-compression calculus.
-/
namespace AdditiveDichotomyRebuild.ComputationalSlicing
open GateSemantics
noncomputable section

/-- Join the ordered retained bits and every ordered complementary bit. -/
def joinSlice {n : ℕ} (s : Finset (Fin n))
    (u : Bits s.card × Bits sᶜ.card) : Bits n :=
  fun i => if hi : i ∈ s then u.1 (s.equivFin ⟨i, hi⟩)
    else u.2 ((sᶜ).equivFin ⟨i, by simpa using hi⟩)

@[simp] theorem joinSlice_retained {n : ℕ} (s : Finset (Fin n))
    (u : Bits s.card × Bits sᶜ.card) (i : Fin s.card) :
    joinSlice s u (slicePlacement s i) = u.1 i := by
  change joinSlice s u ((s.equivFin).symm i).val = u.1 i
  simp [joinSlice]

@[simp] theorem joinSlice_pinned {n : ℕ} (s : Finset (Fin n))
    (u : Bits s.card × Bits sᶜ.card) (i : Fin sᶜ.card) :
    joinSlice s u (slicePlacement sᶜ i) = u.2 i := by
  have hi : ((sᶜ).equivFin.symm i).val ∉ s :=
    Finset.mem_compl.mp ((sᶜ).equivFin.symm i).property
  change joinSlice s u ((sᶜ).equivFin.symm i).val = u.2 i
  simp [joinSlice, hi]

/-- A genuine bijective basis relabeling separates the selected physical
sites from their whole computational complement. -/
def sliceCoordinates {n : ℕ} (s : Finset (Fin n)) :
    Bits n ≃ Bits s.card × Bits sᶜ.card where
  toFun x := (fun i => x (slicePlacement s i), fun i => x (slicePlacement sᶜ i))
  invFun := joinSlice s
  left_inv x := by
    funext i
    by_cases hi : i ∈ s
    · have he : slicePlacement s (s.equivFin ⟨i, hi⟩) = i := by
        change ((s.equivFin).symm (s.equivFin ⟨i, hi⟩)).val = i
        simp
      simp [joinSlice, hi, he]
    · have hi' : i ∈ sᶜ := by simpa using hi
      have he : slicePlacement sᶜ ((sᶜ).equivFin ⟨i, hi'⟩) = i := by
        change ((sᶜ).equivFin.symm ((sᶜ).equivFin ⟨i, hi'⟩)).val = i
        simp
      simp [joinSlice, hi, he]
  right_inv u := by
    apply Prod.ext <;> funext i
    · exact joinSlice_retained s u i
    · exact joinSlice_pinned s u i

/-- Every pinned wire is explicitly part of this complete bit string. -/
def pinnedEndpoint {n : ℕ} (s : Finset (Fin n)) (z : Bits n) : Bits sᶜ.card :=
  fun i => z (slicePlacement sᶜ i)

theorem joinSlice_pinnedEndpoint {n : ℕ} (s : Finset (Fin n)) (z : Bits n)
    (x : Bits s.card) : joinSlice s (x, pinnedEndpoint s z) = sliceState s z x := by
  funext i
  by_cases hi : i ∈ s
  · simp [joinSlice, sliceState, hi]
  · have hi' : i ∈ sᶜ := by simpa using hi
    have he : slicePlacement sᶜ ((sᶜ).equivFin ⟨i, hi'⟩) = i := by
      change ((sᶜ).equivFin.symm ((sᶜ).equivFin ⟨i, hi'⟩)).val = i
      simp
    simp [joinSlice, sliceState, hi, pinnedEndpoint, he]

/-- The original matrix after only the actual qubit coordinate split. -/
def splitSliceMatrix {n : ℕ} (s : Finset (Fin n)) (A : QubitMatrix n) :
    Matrix (Bits s.card × Bits sᶜ.card) (Bits s.card × Bits sᶜ.card) ℂ :=
  A.submatrix (sliceCoordinates s).symm (sliceCoordinates s).symm

theorem computationalSlice_eq_complete_block {n : ℕ} (A : QubitMatrix n)
    (s : Finset (Fin n)) (z : Bits n) :
    computationalSlice A s z = WeakCompressionBounds.computationalBlock
      (splitSliceMatrix s A) (pinnedEndpoint s z) := by
  ext y x
  change A (sliceState s z y) (sliceState s z x) =
    A (joinSlice s (y, pinnedEndpoint s z)) (joinSlice s (x, pinnedEndpoint s z))
  rw [joinSlice_pinnedEndpoint, joinSlice_pinnedEndpoint]

/-- Exact equality with the previously established Hilbert-space adjoint
compression. It carries no success-probability division or postselection. -/
theorem computationalSlice_eq_adjoint_compression {n : ℕ} (A : QubitMatrix n)
    (s : Finset (Fin n)) (z : Bits n) :
    WeakCompressionBounds.compression
      (WeakCompressionBounds.computationalEmbedding (D := Bits s.card) (pinnedEndpoint s z))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (splitSliceMatrix s A)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (computationalSlice A s z) := by
  rw [WeakCompressionBounds.compression_eq_computationalBlock,
    ← computationalSlice_eq_complete_block]

/-- The unary update construction is the same actual singleton-site slice. -/
theorem sliceState_singleton {n : ℕ} (i : Fin n) (z : Bits n) (b : Bit) :
    sliceState {i} z (fun _ => b) = Function.update z i b := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [sliceState]
  · simp [sliceState, hj, Function.update_of_ne hj]

theorem unarySlice_eq_singletonSlice {n : ℕ} (A : QubitMatrix n)
    (i : Fin n) (z : Bits n) :
    unarySlice A i z = (computationalSlice A {i} z).submatrix
      (fun b => fun _ => b) (fun b => fun _ => b) := by
  ext b c
  change A (Function.update z i b) (Function.update z i c) =
    A (sliceState {i} z (fun _ => b)) (sliceState {i} z (fun _ => c))
  rw [sliceState_singleton, sliceState_singleton]

end
end AdditiveDichotomyRebuild.ComputationalSlicing
