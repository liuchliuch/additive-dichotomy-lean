import AdditiveDichotomyRebuild.NativeCleanCompression
import AdditiveDichotomyRebuild.NativeCleanBlockPlacement
import AdditiveDichotomyRebuild.ComputationalSlicingCompression
import AdditiveDichotomyRebuild.HomogeneousPowerActivationRecipe

/-!
# Ordered computational compression by actual wire permutations

Every ordered placement extends to a genuine permutation of the physical
wires. Its whole complement becomes a contiguous auxiliary register with
one complete computational endpoint. Matrix equalities retain every entry
and its original complex phase.
-/
namespace AdditiveDichotomyRebuild.NativeOrderedCompressionCoordinates

open GateSemantics ComputationalSlicing HomogeneousPowerActivation
open NativeFreshAncillaComposition

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- An injection of the retained wires proves the required width inequality. -/
theorem placement_width_le {k n : ℕ} (p : Placement k n) : k ≤ n := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective p p.injective

/-- The complement has exactly n-k wires, including the empty-register cases. -/
theorem placement_width_eq {k n : ℕ} (p : Placement k n) : k + (n - k) = n :=
  Nat.add_sub_of_le (placement_width_le p)

/-- The ordered initial k wires, expressed on the original n-wire register. -/
def frontPorts {k n : ℕ} (p : Placement k n) : Placement k n :=
  (Fin.castAddEmb (n - k)).trans (finCongr (placement_width_eq p)).toEmbedding

/-- A true n-wire permutation carrying the given ordered placement to the
first k wires. The construction comes from the two actual injections. -/
def wirePermutation {k n : ℕ} (p : Placement k n) : Equiv.Perm (Fin n) :=
  Classical.choose (Equiv.Perm.exists_extending_pair p (frontPorts p) p.injective
    (frontPorts p).injective)

theorem wirePermutation_ports {k n : ℕ} (p : Placement k n) (i : Fin k) :
    wirePermutation p (p i) = frontPorts p i :=
  Classical.choose_spec (Equiv.Perm.exists_extending_pair p (frontPorts p) p.injective
    (frontPorts p).injective) i

/-- The same permutation with the physical width written as data plus complement. -/
def coordinateWires {k n : ℕ} (p : Placement k n) : Fin n ≃ Fin (k + (n - k)) :=
  (wirePermutation p).trans (finCongr (placement_width_eq p).symm)

@[simp] theorem coordinateWires_ports {k n : ℕ} (p : Placement k n) (i : Fin k) :
    coordinateWires p (p i) = Fin.castAdd (n - k) i := by
  simp only [coordinateWires, Equiv.trans_apply, wirePermutation_ports]
  apply Fin.ext
  rfl

@[simp] theorem coordinateWires_symm_data {k n : ℕ} (p : Placement k n) (i : Fin k) :
    (coordinateWires p).symm (Fin.castAdd (n - k) i) = p i := by
  apply (coordinateWires p).injective
  rw [(coordinateWires p).apply_symm_apply, coordinateWires_ports]

/-- Every discarded physical wire is recorded, in its actual complementary order. -/
def completeEndpoint {k n : ℕ} (p : Placement k n) (z : Bits n) : Bits (n - k) :=
  fun j => z ((coordinateWires p).symm (Fin.natAdd k j))

/-- Relabeling an appended data/endpoint string fills exactly the original
ordered placement, with every unretained bit inherited from z. -/
theorem restrict_coordinateWires_append {k n : ℕ} (p : Placement k n)
    (z : Bits n) (x : Bits k) :
    restrict (coordinateWires p).toEmbedding (Fin.append x (completeEndpoint p z)) =
      fillPlacement p z x := by
  apply eq_of_restrict_eq_of_agreeOff (p := p)
  · rw [restrict_fillPlacement]
    funext i
    simp only [restrict, Equiv.toEmbedding_apply, coordinateWires_ports, Fin.append_left]
  · intro w hw
    have hz := fillPlacement_agreeOff p z x w hw
    rw [hz]
    let e := coordinateWires p
    have h : ∀ t : Fin (k + (n - k)), t = e w →
        Fin.append x (completeEndpoint p z) t = z w := by
      intro t
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · intro hi
        have he : w = p i := e.injective (hi.symm.trans (coordinateWires_ports p i).symm)
        exact (hw ⟨i, he.symm⟩).elim
      · intro hj
        simp only [Fin.append_right, completeEndpoint]
        rw [hj, e.symm_apply_apply]
    exact h (e w) rfl

/-- A literal full-width matrix placement along the constructed permutation. -/
def regroupedMatrix {k n : ℕ} (p : Placement k n) (A : QubitMatrix n) :
    QubitMatrix (k + (n - k)) :=
  place (coordinateWires p).toEmbedding A

/-- Ordered compression is a contiguous complete computational block of
the matrix after the constructed wire permutation. -/
theorem orderedCompression_eq_computationalBlock {k n : ℕ} (p : Placement k n)
    (z : Bits n) (A : QubitMatrix n) :
    orderedCompression p z A = WeakCompressionBounds.computationalBlock
      (splitMatrix (regroupedMatrix p A)) (completeEndpoint p z) := by
  ext y x
  change A (fillPlacement p z y) (fillPlacement p z x) =
    place (coordinateWires p).toEmbedding A
      (Fin.append y (completeEndpoint p z)) (Fin.append x (completeEndpoint p z))
  rw [place_equiv_apply, restrict_coordinateWires_append, restrict_coordinateWires_append]

/-- Both auxiliary endpoints are the same complete computational string;
there is no sum over outputs and no success-amplitude normalization. -/
theorem orderedCompression_eq_endpointMatrix {k n : ℕ} (p : Placement k n)
    (z : Bits n) (A : QubitMatrix n) :
    orderedCompression p z A =
      NativeFreshAncillaComposition.endpointMatrix (splitMatrix (regroupedMatrix p A))
        (completeEndpoint p z) (completeEndpoint p z) :=
  orderedCompression_eq_computationalBlock p z A

/-- The exact corresponding equality in the Hilbert-space compression calculus. -/
theorem orderedCompression_eq_adjoint_compression {k n : ℕ} (p : Placement k n)
    (z : Bits n) (A : QubitMatrix n) :
    WeakCompressionBounds.compression
      (WeakCompressionBounds.computationalEmbedding (D := Bits k) (completeEndpoint p z))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (splitMatrix (regroupedMatrix p A))) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (orderedCompression p z A) := by
  rw [WeakCompressionBounds.compression_eq_computationalBlock,
    orderedCompression_eq_computationalBlock]

/-- Canonical finite-set slicing fills the same physical wires as its
actual ordered placement. -/
theorem fill_slicePlacement_eq_sliceState {n : ℕ} (s : Finset (Fin n))
    (z : Bits n) (x : Bits s.card) :
    fillPlacement (slicePlacement s) z x = sliceState s z x := by
  have hr : restrict (slicePlacement s) (sliceState s z x) = x := by
    funext i
    exact sliceState_at_placement s z x i
  have ho : AgreeOff (slicePlacement s) (sliceState s z x) z := by
    intro w hw
    have hw' : w ∉ s := by
      intro hs
      apply hw
      refine ⟨s.equivFin ⟨w, hs⟩, ?_⟩
      simp [slicePlacement]
    exact sliceState_off s z x w hw'
  simpa only [hr] using fillPlacement_restrict (slicePlacement s) z (sliceState s z x) ho

/-- Finite-set and ordered compression are the same actual matrix operation. -/
theorem computationalSlice_eq_orderedCompression {n : ℕ} (A : QubitMatrix n)
    (s : Finset (Fin n)) (z : Bits n) :
    computationalSlice A s z = orderedCompression (slicePlacement s) z A := by
  ext y x
  change A (sliceState s z y) (sliceState s z x) =
    A (fillPlacement (slicePlacement s) z y) (fillPlacement (slicePlacement s) z x)
  rw [fill_slicePlacement_eq_sliceState, fill_slicePlacement_eq_sliceState]

end
end AdditiveDichotomyRebuild.NativeOrderedCompressionCoordinates
