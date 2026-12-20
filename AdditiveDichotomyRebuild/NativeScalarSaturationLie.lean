import AdditiveDichotomyRebuild.NativeCompactFlowWitnessLie
import AdditiveDichotomyRebuild.ClosedMatrixIdentityComponentNative
import AdditiveDichotomyRebuild.SkewHermitianLieDecomposition

/-! Scalar saturation is removed from actual native commutator directions.
All scalar factors refer to ambient complex scalar matrices. -/
namespace AdditiveDichotomyRebuild.NativeScalarSaturationLie
open GateSemantics ProjectiveTower ProjectiveFiniteExtension NativeCompactFlowWitness
open NativeCompactWordNet ClosedMatrixIdentityComponent ClosedMatrixFlowLie
open NativeLocalMatrixLog Filter Set Topology
open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
local instance (n : ℕ) : NormedAlgebra ℚ (QubitMatrix n) := .restrictScalars ℚ ℂ _

theorem scalar_normalizes_native (G : GateLibrary) (n : ℕ) :
    Normalizes (nativeWidthGroup G n) (scalarSubgroup n) := by
  rintro u ⟨z, rfl⟩ v hv
  change scalarUnit n z * v * (scalarUnit n z)⁻¹ ∈ nativeWidthGroup G n
  rw [scalarUnit_commute, mul_assoc, mul_inv_cancel, mul_one]
  exact hv

/-- The unclosed scalar-saturated group has literal scalar/native factors. -/
theorem scalar_native_factor {G : GateLibrary} {n : ℕ} {u : AmbientGroup n}
    (hu : u ∈ scalarSaturatedNativeGroup G n) :
    ∃ z : ℂ, ∃ v : AmbientGroup n, v ∈ nativeWidthGroup G n ∧
      (u : QubitMatrix n) = z • (v : QubitMatrix n) := by
  change u ∈ scalarSubgroup n ⊔ nativeWidthGroup G n at hu
  rw [sup_comm, ← normalizedProductSubgroup_eq_sup _ _ (scalar_normalizes_native G n)] at hu
  obtain ⟨v, hv, s, hs, he⟩ := hu
  obtain ⟨z, rfl⟩ := hs
  refine ⟨z, v, hv, ?_⟩
  rw [← he]
  simp [scalarUnitHom, scalarUnit]

theorem nativeMatrixMonoid_compact (G : GateLibrary) (n : ℕ) :
    IsCompact (nativeMatrixMonoid G n : Set (QubitMatrix n)) := by
  rw [nativeMatrixMonoid_carrier]
  exact nativeClosure_isCompact G n

/-- Bounded ambient scalar multiples of the original native closure form a
compact set; this provides the radial bound needed before taking closure. -/
theorem bounded_scalar_native_compact (G : GateLibrary) (n : ℕ) (R : ℝ) :
    IsCompact ((fun p : ℂ × QubitMatrix n => p.1 • p.2) ''
      (Metric.closedBall (0 : ℂ) R ×ˢ (nativeMatrixMonoid G n : Set (QubitMatrix n)))) :=
  ((isCompact_closedBall (0 : ℂ) R).prod (nativeMatrixMonoid_compact G n)).image
    (by fun_prop)

/-- Any unitary matrix in the all-scalar saturated closure is a unit phase
multiple of a matrix in the actual original native closure. Radial scalars
are excluded internally by the exact unitary norm. -/
theorem unitary_saturated_factor {G : GateLibrary} {n : ℕ} {U : QubitMatrix n}
    (hU : U ∈ scalarSaturatedNativeMatrixMonoid G n) (hunit : U ∈ unitary (QubitMatrix n)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ V ∈ nativeMatrixMonoid G n, U = z • V := by
  let S : Set (QubitMatrix n) :=
    ((scalarSaturatedNativeGroup G n).toSubmonoid.map (Units.coeHom (QubitMatrix n)) :
      Set (QubitMatrix n))
  let B : Set (QubitMatrix n) := {A | ‖A‖ < 2}
  have hB : IsOpen B := isOpen_lt continuous_norm continuous_const
  have hUB : U ∈ B := by dsimp [B]; rw [CStarRing.norm_of_mem_unitary hunit]; norm_num
  have hclosure : U ∈ closure (S ∩ B) := hB.closure_inter ⟨hU, hUB⟩
  let C := (fun p : ℂ × QubitMatrix n => p.1 • p.2) ''
    (Metric.closedBall (0 : ℂ) 2 ×ˢ (nativeMatrixMonoid G n : Set (QubitMatrix n)))
  have hC : IsClosed C := (bounded_scalar_native_compact G n 2).isClosed
  have hsub : S ∩ B ⊆ C := by
    rintro A ⟨⟨u, hu, rfl⟩, hnorm⟩
    obtain ⟨z, v, hv, he⟩ := scalar_native_factor hu
    have hvH : (v : QubitMatrix n) ∈ nativeMatrixMonoid G n :=
      ((nativeWidthGroup G n).toSubmonoid.map (Units.coeHom (QubitMatrix n))).le_topologicalClosure
        ⟨v, hv, rfl⟩
    have hvnorm : ‖(v : QubitMatrix n)‖ = 1 :=
      CStarRing.norm_of_mem_unitary (nativeMatrixMonoid_unitary G n hvH)
    refine ⟨(z, (v : QubitMatrix n)), ⟨?_, hvH⟩, he.symm⟩
    change ‖(u : QubitMatrix n)‖ < 2 at hnorm
    rw [he, norm_smul, hvnorm, mul_one] at hnorm
    simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm.le
  obtain ⟨⟨z,V⟩, ⟨_, hV⟩, he⟩ := closure_minimal hsub hC hclosure
  refine ⟨z, ?_, V, hV, he.symm⟩
  have hn := congrArg norm he
  simpa only [norm_smul, CStarRing.norm_of_mem_unitary (nativeMatrixMonoid_unitary G n hV),
    CStarRing.norm_of_mem_unitary hunit, mul_one] using hn

/-- Exact phase cancellation for an actual matrix group commutator. -/
theorem phase_commutator {n : ℕ} (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (U V : QubitMatrix n) :
    (z • U) * (w • V) * (z • U).conjTranspose * (w • V).conjTranspose =
      U * V * U.conjTranspose * V.conjTranspose := by
  have hz' : z * star z = 1 := by
    change z * (starRingEnd ℂ) z = 1
    rw [RCLike.mul_conj, hz]
    norm_num
  have hw' : w * star w = 1 := by
    change w * (starRingEnd ℂ) w = 1
    rw [RCLike.mul_conj, hw]
    norm_num
  simp only [Matrix.conjTranspose_smul, smul_mul_smul]
  have he : z * w * star z * star w = 1 := by calc
    _ = (z * star z) * (w * star w) := by ring
    _ = 1 := by rw [hz', hw']; norm_num
  rw [he, one_smul]

theorem saturated_commutator_mem_native {G : GateLibrary} {n : ℕ}
    {U V : QubitMatrix n} (hU : U ∈ scalarSaturatedNativeMatrixMonoid G n)
    (hV : V ∈ scalarSaturatedNativeMatrixMonoid G n)
    (hu : U ∈ unitary (QubitMatrix n)) (hv : V ∈ unitary (QubitMatrix n)) :
    U * V * U.conjTranspose * V.conjTranspose ∈ nativeMatrixMonoid G n := by
  obtain ⟨z, hz, A, hA, rfl⟩ := unitary_saturated_factor hU hu
  obtain ⟨w, hw, B, hB, rfl⟩ := unitary_saturated_factor hV hv
  rw [phase_commutator z w hz hw]
  exact (nativeMatrixMonoid G n).mul_mem
    ((nativeMatrixMonoid G n).mul_mem ((nativeMatrixMonoid G n).mul_mem hA hB)
      (nativeMatrixMonoid_star G n A hA)) (nativeMatrixMonoid_star G n B hB)

end
end AdditiveDichotomyRebuild.NativeScalarSaturationLie
