import AdditiveDichotomyRebuild.NativeCompactFlowWitnessLie
import AdditiveDichotomyRebuild.NativeCleanBlockPlacement
import AdditiveDichotomyRebuild.FiniteScalarKernel

/-! Exact transport of the actual scalar-saturated native matrix closure.
Only original native applications are transported; no physical permutation
is added as a group generator. -/
namespace AdditiveDichotomyRebuild.NativeFlowPlacementFamily

open GateSemantics ProjectiveTower NativeCompactFlowWitness
open NativeCleanBlockPlacement NativeInversePlacement NativeFreshAncillaComposition
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

def placementUnitHom {k n : ℕ} (p : Placement k n) : AmbientGroup k →* AmbientGroup n :=
  Units.map (placementStarAlgHom p).toMonoidHom

@[simp] theorem placementUnitHom_val {k n : ℕ} (p : Placement k n) (u : AmbientGroup k) :
    (placementUnitHom p u : QubitMatrix n) = place p (u : QubitMatrix k) := rfl

@[simp] theorem placementUnitHom_nativeGateUnit {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (a : GateApplication G k) :
    placementUnitHom p (nativeGateUnit a) = nativeGateUnit (transportApplication p a) := by
  apply Units.ext
  exact (transportApplication_matrix p a).symm

theorem placementUnitHom_mem_nativeWidthGroup {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) {u : AmbientGroup k} (hu : u ∈ nativeWidthGroup G k) :
    placementUnitHom p u ∈ nativeWidthGroup G n := by
  have hle : nativeWidthGroup G k ≤ (nativeWidthGroup G n).comap (placementUnitHom p) := by
    apply (Subgroup.closure_le _).mpr
    rintro v ⟨a, rfl⟩
    change placementUnitHom p (nativeGateUnit a) ∈ nativeWidthGroup G n
    rw [placementUnitHom_nativeGateUnit]
    exact nativeGateUnit_mem_nativeWidthGroup _
  exact hle hu

theorem placementUnitHom_mem_scalar {k n : ℕ} (p : Placement k n)
    {u : AmbientGroup k} (hu : u ∈ scalarSubgroup k) :
    placementUnitHom p u ∈ scalarSubgroup n := by
  obtain ⟨z, hz⟩ := (mem_scalarSubgroup_iff u).mp hu
  apply (mem_scalarSubgroup_iff _).mpr
  exact ⟨z, by rw [placementUnitHom_val, hz, place_smul, place_one]⟩

theorem placementUnitHom_mem_scalarSaturated {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) {u : AmbientGroup k} (hu : u ∈ scalarSaturatedNativeGroup G k) :
    placementUnitHom p u ∈ scalarSaturatedNativeGroup G n := by
  have hle : scalarSaturatedNativeGroup G k ≤
      (scalarSaturatedNativeGroup G n).comap (placementUnitHom p) := by
    apply sup_le
    · intro v hv
      exact (show scalarSubgroup n ≤ scalarSaturatedNativeGroup G n from le_sup_left)
        (placementUnitHom_mem_scalar p hv)
    · intro v hv
      exact (show nativeWidthGroup G n ≤ scalarSaturatedNativeGroup G n from le_sup_right)
        (placementUnitHom_mem_nativeWidthGroup p hv)
  exact hle hu

theorem place_continuous {k n : ℕ} (p : Placement k n) : Continuous (place p) :=
  (placementStarAlgHom p).toAlgHom.toLinearMap.continuous_of_finiteDimensional

theorem place_mem_matrixMonoid {G : GateLibrary} {k n : ℕ} (p : Placement k n)
    {U : QubitMatrix k} (hU : U ∈ scalarSaturatedNativeMatrixMonoid G k) :
    place p U ∈ scalarSaturatedNativeMatrixMonoid G n := by
  have hsub : (scalarSaturatedNativeMatrixMonoid G k : Set (QubitMatrix k)) ⊆
      (place p) ⁻¹' (scalarSaturatedNativeMatrixMonoid G n : Set (QubitMatrix n)) := by
    apply closure_minimal
    · rintro V ⟨u, hu, rfl⟩
      apply ((scalarSaturatedNativeGroup G n).toSubmonoid.map
        (Units.coeHom (QubitMatrix n))).le_topologicalClosure
      exact ⟨placementUnitHom p u, placementUnitHom_mem_scalarSaturated p hu, rfl⟩
    · exact (scalarSaturatedNativeMatrixMonoid_closed G n).preimage (place_continuous p)
  exact hsub hU

theorem native_matrix_mem_matrixMonoid {G : GateLibrary} {n : ℕ}
    {u : AmbientGroup n} (hu : u ∈ nativeWidthGroup G n) :
    (u : QubitMatrix n) ∈ scalarSaturatedNativeMatrixMonoid G n := by
  apply ((scalarSaturatedNativeGroup G n).toSubmonoid.map
    (Units.coeHom (QubitMatrix n))).le_topologicalClosure
  exact ⟨u, (show nativeWidthGroup G n ≤ scalarSaturatedNativeGroup G n from le_sup_right) hu,
    rfl⟩

theorem native_conjugate_mem_matrixMonoid {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) {U : QubitMatrix n}
    (hU : U ∈ scalarSaturatedNativeMatrixMonoid G n) :
    a.matrix * U * a.matrix.conjTranspose ∈ scalarSaturatedNativeMatrixMonoid G n := by
  have ha := native_matrix_mem_matrixMonoid (nativeGateUnit_mem_nativeWidthGroup a)
  have hai := native_matrix_mem_matrixMonoid
    ((nativeWidthGroup G n).inv_mem (nativeGateUnit_mem_nativeWidthGroup a))
  rw [matrixUnit_inv_eq_conjTranspose (nativeGateUnit a) a.isUnitary] at hai
  exact (scalarSaturatedNativeMatrixMonoid G n).mul_mem
    ((scalarSaturatedNativeMatrixMonoid G n).mul_mem ha hU) hai

set_option synthInstance.maxHeartbeats 100000 in
theorem place_exp {k n : ℕ} (p : Placement k n) (X : QubitMatrix k) :
    place p (NormedSpace.exp X) = NormedSpace.exp (place p X) := by
  let : NormedAlgebra ℚ (QubitMatrix k) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (QubitMatrix n) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (placementStarAlgHom p) (place_continuous p) X

theorem place_real_smul {k n : ℕ} (p : Placement k n) (t : ℝ) (X : QubitMatrix k) :
    place p (t • X) = t • place p X :=
  (placementStarAlgHom p).toAlgHom.map_smul_of_tower t X

theorem trace_place {k n : ℕ} (p : Placement k n) (A : QubitMatrix k) :
    Matrix.trace (place p A) = (2 ^ (n - k) : ℂ) * Matrix.trace A := by
  classical
  rw [FiniteScalarKernel.place_eq_blockDiagonal_submatrix]
  have he : Matrix.trace ((Matrix.blockDiagonal
      (fun _ : FiniteScalarKernel.UnusedBits p => A)).submatrix
        (FiniteScalarKernel.placementSplitEquiv p) (FiniteScalarKernel.placementSplitEquiv p)) =
      Matrix.trace (Matrix.blockDiagonal (fun _ : FiniteScalarKernel.UnusedBits p => A)) := by
    exact Equiv.sum_comp (FiniteScalarKernel.placementSplitEquiv p)
      (fun x => (Matrix.blockDiagonal (fun _ : FiniteScalarKernel.UnusedBits p => A)) x x)
  rw [he, Matrix.trace_blockDiagonal]
  simp only [Finset.sum_const, Finset.card_univ, FiniteScalarKernel.card_unusedBits,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

set_option synthInstance.maxHeartbeats 100000 in
theorem exp_native_conjugate {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (X : QubitMatrix n) (t : ℝ) :
    NormedSpace.exp (t • (a.matrix * X * a.matrix.conjTranspose)) =
      a.matrix * NormedSpace.exp (t • X) * a.matrix.conjTranspose := by
  let : NormedAlgebra ℚ (QubitMatrix n) := .restrictScalars ℚ ℂ _
  simpa only [Units.val_inv_eq_inv_val, nativeGateUnit_val,
    matrixUnit_inv_eq_conjTranspose (nativeGateUnit a) a.isUnitary,
    mul_smul_comm, smul_mul_assoc] using NormedSpace.exp_units_conj (nativeGateUnit a) (t • X)

end
end AdditiveDichotomyRebuild.NativeFlowPlacementFamily
