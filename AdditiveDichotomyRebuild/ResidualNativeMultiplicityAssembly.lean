import AdditiveDichotomyRebuild.ResidualNativeBulkAssembly
import AdditiveDichotomyRebuild.NativeBellMultiplicityAdapter

/-!
# From residual native rays to the actual bulk-coordinate commutant

The analytic theorem produces operators supported on both sides by the
physical bulk projection. This module transports that exact space through
an actual isometric bulk inclusion. Extension by zero is justified by the
existing supported-span theorem; no assertion about the full physical
commutant is substituted for the supported commutant.

The resulting spanning family consists of the actual regular native rays.
The downstream ResidualNativeSourceSpan module identifies these rays
with the explicit H-pair and native Bell source families and proves
their scalar compression on actual irreducible slices.
-/
namespace AdditiveDichotomyRebuild.ResidualNativeMultiplicityAssembly

open GateSemantics ProjectiveTower ReplicaTensorEquations
open NativePolynomialJacobianBridge NativeTwoReplicaBulkExclusion
open ResidualNativeBulkAssembly NativeBellMultiplicityAdapter
open NativeBellCharacterBridge MultiplicitySliceCompression DesignCommutantGenerators
open BulkPhysicalOverlap BulkMatrixDensity BulkDensitySpectrum
open BulkTensorGeometry hiding Bits
open ActualUnaryBulkExclusion RankOneSchmidtNeighborhood Filter
open scoped Matrix Kronecker Topology Matrix.Norms.Elementwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- An actual local matrix raised to its homogeneous power, expressed in
whole-replica coordinates. The scalar of the chosen representative is kept. -/
def physicalNativePower (n : ℕ)
    (z : EuclideanSpace ℂ (Bits 2 × Bits 2)) :
    Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ :=
  nativeTwoMatrixEquiv n (homogeneous ((matrixEuclideanEquiv 2).symm z) n)

/-- Both projection factors survive the change from site-major to
whole-replica coordinates. -/
theorem map_nativeCompressedRaySpan_to_powers {ι : Type*} (n : ℕ)
    (P : QubitMatrix n) (z : ι → EuclideanSpace ℂ (Bits 2 × Bits 2)) :
    (nativeCompressedRaySpan n P z).map (nativeTwoMatrixEquiv n).toLinearMap =
      Submodule.span ℂ (Set.range fun i =>
        pairInclusion P * physicalNativePower n (z i) * pairInclusion P) := by
  rw [nativeCompressedRaySpan, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℂ)
  apply congrArg Set.range
  funext i
  change nativeTwoMatrixEquiv n (replicated 2 P *
    homogeneous (legMatrix (Equiv.refl _) (z i)) n * replicated 2 P) = _
  rw [nativeTwoMatrixEquiv_mul, nativeTwoMatrixEquiv_mul,
    nativeTwoMatrixEquiv_replicated]
  rfl

/-- The native supported span suffices for the complete commutant on the
bulk coordinates. The physical embedding is a literal isometry that
intertwines the original width-group representation. -/
theorem native_bulk_pairCommutant_le_of_native_ray_span
    {ι v : Type*} [Fintype v] [DecidableEq v]
    (G : GateLibrary) (n : ℕ)
    (ρ : widthGroup G n →* Matrix.unitaryGroup v ℂ)
    (K : Matrix (Bits n) v ℂ) (hiso : K.conjTranspose * K = 1)
    (hK : ∀ u, (widthUnitaryRepresentation G n u).val * K = K * (ρ u).val)
    (z : ι → EuclideanSpace ℂ (Bits 2 × Bits 2))
    (hspan : nativeCompressedCommutant G n (K * K.conjTranspose) =
      nativeCompressedRaySpan n (K * K.conjTranspose) z) :
    pairCommutant (fun u => (ρ u).val) ≤
      Submodule.span ℂ (Set.range fun i =>
        compress (pairInclusion K) (physicalNativePower n (z i))) := by
  apply pairCommutant_le_of_supported_span (widthUnitaryRepresentation G n) ρ K hiso hK
    (fun i => physicalNativePower n (z i))
  intro X hcomm hleft hright
  let Y := (nativeTwoMatrixEquiv n).symm X
  have hY : Y ∈ nativeCompressedCommutant G n (K * K.conjTranspose) := by
    change nativeTwoMatrixEquiv n Y ∈
      ActualTwoReplicaBulkExclusion.compressedTwoMatrixCommutant
        (nativeWidthRepresentation G n) (K * K.conjTranspose)
    rw [show nativeTwoMatrixEquiv n Y = X from (nativeTwoMatrixEquiv n).apply_symm_apply X]
    exact ⟨hcomm, hleft, hright⟩
  rw [hspan] at hY
  have hmap := Submodule.mem_map_of_mem (f := (nativeTwoMatrixEquiv n).toLinearMap) hY
  rw [map_nativeCompressedRaySpan_to_powers] at hmap
  simpa only [LinearEquiv.coe_toLinearMap, Y, LinearEquiv.apply_symm_apply] using hmap

/-- Under the manuscript's residual library assumptions and the actual
bulk-growth hypothesis, every sufficiently large bulk-coordinate
commutant is spanned by the compressed regular native powers. Finiteness,
zero cover, projective Jacobians, and both physical support conditions
are discharged by the existing native geometry and support transport. -/
theorem residual_native_bulk_coordinate_span
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (B : ∀ n, Submodule ℂ (EuclideanSpace ℂ (Bits n)))
    (hBinv : ∀ n, Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) (B n))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (Bits n))),
      S ≤ B n → S ≠ ⊥ →
      Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop, ∀ (v : Type) [Fintype v] [DecidableEq v]
      (ρ : widthGroup G n →* Matrix.unitaryGroup v ℂ)
      (K : Matrix (Bits n) v ℂ),
      K.conjTranspose * K = 1 →
      (∀ u, (widthUnitaryRepresentation G n u).val * K = K * (ρ u).val) →
      K * K.conjTranspose = orthogonalProjectionMatrix (B n) →
      pairCommutant (fun u => (ρ u).val) ≤
        Submodule.span ℂ (Set.range fun i : RegularRay G =>
          compress (pairInclusion K) (physicalNativePower n (normalizedRegularVector i))) := by
  filter_upwards [residual_native_twoReplica_bulk_span G hf hp hm B hBinv κ hκ hbulk]
    with n hn
  intro v _ _ ρ K hiso hK hP
  apply native_bulk_pairCommutant_le_of_native_ray_span G n ρ K hiso hK
    (normalizedRegularVector (G := G))
  simpa only [hP] using hn

end
end AdditiveDichotomyRebuild.ResidualNativeMultiplicityAssembly
