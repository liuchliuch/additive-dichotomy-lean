import AdditiveDichotomyRebuild.SourceCompressedRayOrthogonality
import AdditiveDichotomyRebuild.NativePolynomialCommutantBridge

/-! Literal compressed-ray orthogonality on the actual native matrix commutant.
This composes the checked coefficient bridge with finite-matrix compression;
no native kernel theorem or source definition is duplicated or replaced. -/
namespace AdditiveDichotomyRebuild.NativeCompressedRayOrthogonality

open scoped BigOperators Matrix InnerProduct
open GateSemantics ReplicaTensorEquations TensorMonomialReflection TensorFrameReflection
open NativePolynomialCommutantBridge CoherentExcitationDecay
open BulkTensorGeometry CompressedRayOrthogonality SourceCompressedRayOrthogonality

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*}

/-- The actual native matrix, regrouped to replica-major coordinates. -/
def replicaMatrix (n t : ℕ) (X : SiteMatrix n t) :
    Matrix (ReplicaBits n t) (ReplicaBits n t) ℂ :=
  reindex (siteReplicaEquiv n t).symm (siteReplicaEquiv n t).symm X

/-- The commutant coefficient map gives exactly that regrouped matrix. -/
theorem sourcePhysicalMatrix_commutantSector (G : GateLibrary) (n t : ℕ)
    (X : SiteMatrix n t) (hX : CommutesWithReplicatedWidthGroup G n t X) :
    sourcePhysicalMatrix n t (commutantSector G n t X hX).val = replicaMatrix n t X := rfl

/-- Regrouping actual native replication gives the literal matrix tensor power. -/
theorem replicaMatrix_replicated (n t : ℕ) (P : QubitMatrix n) :
    replicaMatrix n t (replicated t P) = matrixPower t P := rfl

theorem replicaMatrix_mul (n t : ℕ) (X Y : SiteMatrix n t) :
    replicaMatrix n t (X * Y) = replicaMatrix n t X * replicaMatrix n t Y :=
  reindex_mul _ _ _ _ _

/-- Native two-sided projection support implies the actual physical support. -/
theorem commutantSector_replica_support (G : GateLibrary) (n t : ℕ)
    (X : SiteMatrix n t) (hX : CommutesWithReplicatedWidthGroup G n t X)
    (P : QubitMatrix n) (hl : replicated t P * X = X) (hr : X * replicated t P = X) :
    matrixPower t P * sourcePhysicalMatrix n t (commutantSector G n t X hX).val =
        sourcePhysicalMatrix n t (commutantSector G n t X hX).val ∧
    sourcePhysicalMatrix n t (commutantSector G n t X hX).val * matrixPower t P =
        sourcePhysicalMatrix n t (commutantSector G n t X hX).val := by
  rw [sourcePhysicalMatrix_commutantSector]
  constructor
  · simpa only [replicaMatrix_mul, replicaMatrix_replicated] using
      congrArg (replicaMatrix n t) hl
  · simpa only [replicaMatrix_mul, replicaMatrix_replicated] using
      congrArg (replicaMatrix n t) hr

/-- The actual native supported commutant has the coherent orthogonality
required by native localization when it is orthogonal to compressed rays. -/
theorem native_coherent_orthogonal (G : GateLibrary) (n t : ℕ)
    (X : SiteMatrix n t) (hX : CommutesWithReplicatedWidthGroup G n t X)
    (P : QubitMatrix n) (hPh : Pᴴ = P)
    (hl : replicated t P * X = X) (hr : X * replicated t P = X)
    (z : ι → EuclideanSpace ℂ (GateSemantics.Bits t × GateSemantics.Bits t))
    (horth : (commutantSector G n t X hX).val ∈ (sourceCompressedRaySpan n t P z)ᗮ)
    (i : ι) : inner ℂ (coherentTensor n (z i)) (commutantSector G n t X hX).val = 0 := by
  obtain ⟨hl', hr'⟩ := commutantSector_replica_support G n t X hX P hl hr
  exact source_coherent_orthogonal_of_mem_orthogonal n t P z _ hPh hl' hr' horth i

/-- The same conclusion for any actual solution span containing the
compressed-ray span; this is the eventual-submodule-equality interface. -/
theorem native_coherent_orthogonal_of_span_le (G : GateLibrary) (n t : ℕ)
    (X : SiteMatrix n t) (hX : CommutesWithReplicatedWidthGroup G n t X)
    (P : QubitMatrix n) (hPh : Pᴴ = P)
    (hl : replicated t P * X = X) (hr : X * replicated t P = X)
    (z : ι → EuclideanSpace ℂ (GateSemantics.Bits t × GateSemantics.Bits t))
    (S : Submodule ℂ (TensorHilbert n (GateSemantics.Bits t × GateSemantics.Bits t)))
    (hS : sourceCompressedRaySpan n t P z ≤ S)
    (horth : (commutantSector G n t X hX).val ∈ Sᗮ) (i : ι) :
    inner ℂ (coherentTensor n (z i)) (commutantSector G n t X hX).val = 0 := by
  obtain ⟨hl', hr'⟩ := commutantSector_replica_support G n t X hX P hl hr
  exact source_coherent_orthogonal_of_span_le n t P z S hS _ hPh hl' hr' horth i

end
end AdditiveDichotomyRebuild.NativeCompressedRayOrthogonality
