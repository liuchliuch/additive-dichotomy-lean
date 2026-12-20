import AdditiveDichotomyRebuild.CompressedRayOrthogonality

/-!
# Source-shaped compressed coherent rays for arbitrary replica number

These are literal finite-coordinate identities for every `t` and `n`.
They do not assert an arbitrary-replica bulk-dimension estimate or identify
a native group commutant. The final adapters reuse the checked unary and
two-replica physical matrices without postulating coordinate equalities.
-/
namespace AdditiveDichotomyRebuild.SourceCompressedRayOrthogonality

open scoped BigOperators Matrix Kronecker InnerProduct
open BulkTensorGeometry BulkPhysicalOverlap BulkUnaryOverlap
open CoherentExcitationDecay TensorCoordinateRelabeling CompressedRayOrthogonality

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {ι r c : Type*} [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c]

/-- Exact transposition of site and replica indices. -/
def siteReplicaCoordinates (n t : ℕ) : (Fin n → Bits t) ≃ (Fin t → Bits n) where
  toFun y := fun a i => y i a
  invFun y := fun i a => y a i
  left_inv _ := rfl
  right_inv _ := rfl

/-- Both matrix legs are regrouped, preserving every coefficient. -/
def replicaWordEquiv (n t : ℕ) :
    (Fin n → SiteAlphabet t) ≃ (Fin t → Bits n) × (Fin t → Bits n) where
  toFun w := (fun a i => (w i).1 a, fun a i => (w i).2 a)
  invFun w := fun i => (fun a => w.1 a i, fun a => w.2 a i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Actual source-shaped replica-major matrix, at all replica numbers. -/
def sourcePhysicalMatrix (n t : ℕ) (x : TensorHilbert n (SiteAlphabet t)) :
    Matrix (Fin t → Bits n) (Fin t → Bits n) ℂ := legMatrix (replicaWordEquiv n t) x

theorem sourcePhysicalMatrix_inner (n t : ℕ) (x y : TensorHilbert n (SiteAlphabet t)) :
    hsInner (sourcePhysicalMatrix n t x) (sourcePhysicalMatrix n t y) = inner ℂ x y :=
  legMatrix_inner (replicaWordEquiv n t) x y

theorem sourcePhysicalMatrix_norm_sq (n t : ℕ) (x : TensorHilbert n (SiteAlphabet t)) :
    (∑ j, ∑ i, ‖sourcePhysicalMatrix n t x i j‖ ^ 2) = ‖x‖ ^ 2 :=
  legMatrix_norm_sq (replicaWordEquiv n t) x

/-- The exact `A^⊗n` identity in source coordinates. -/
theorem sourcePhysicalMatrix_coherent (n t : ℕ) (z : EuclideanSpace ℂ (SiteAlphabet t)) :
    sourcePhysicalMatrix n t (coherentTensor n z) = fun y x =>
      matrixPower n (legMatrix (Equiv.refl _) z)
        ((siteReplicaCoordinates n t).symm y) ((siteReplicaCoordinates n t).symm x) := rfl

/-- Conjugate transpose commutes with the literal matrix tensor power. -/
theorem matrixPower_conjTranspose (t : ℕ) (P : Matrix r c ℂ) :
    (matrixPower t P)ᴴ = matrixPower t Pᴴ := by
  ext y x
  simp only [matrixPower, Matrix.conjTranspose_apply, star_prod]

theorem matrixPower_selfAdjoint (t : ℕ) (P : Matrix r r ℂ) (hPh : Pᴴ = P) :
    (matrixPower t P)ᴴ = matrixPower t P := by rw [matrixPower_conjTranspose, hPh]

/-- Literal source compression by the actual `P^⊗t`. -/
def sourceCompression (n t : ℕ) (P : Matrix (Bits n) (Bits n) ℂ) :
    TensorHilbert n (SiteAlphabet t) →ₗ[ℂ] TensorHilbert n (SiteAlphabet t) :=
  compressLinearMap (replicaWordEquiv n t) (matrixPower t P)

theorem sourcePhysicalMatrix_compression (n t : ℕ) (P : Matrix (Bits n) (Bits n) ℂ)
    (x : TensorHilbert n (SiteAlphabet t)) :
    sourcePhysicalMatrix n t (sourceCompression n t P x) =
      matrixPower t P * sourcePhysicalMatrix n t x * matrixPower t P :=
  legMatrix_compressTensor _ _ _

/-- Exact compressed coherent-ray span at arbitrary `t`, on the original
`Bits t × Bits t` alphabet rather than an abstract surrogate space. -/
def sourceCompressedRaySpan (n t : ℕ) (P : Matrix (Bits n) (Bits n) ℂ)
    (z : ι → EuclideanSpace ℂ (SiteAlphabet t)) :
    Submodule ℂ (TensorHilbert n (SiteAlphabet t)) :=
  compressedSpan (replicaWordEquiv n t) (matrixPower t P) (fun i => coherentTensor n (z i))

/-- Actual supported compressed-span orthogonality implies original coherent
orthogonality for every width and every replica number. -/
theorem source_coherent_orthogonal_of_mem_orthogonal (n t : ℕ)
    (P : Matrix (Bits n) (Bits n) ℂ) (z : ι → EuclideanSpace ℂ (SiteAlphabet t))
    (x : TensorHilbert n (SiteAlphabet t)) (hPh : Pᴴ = P)
    (hl : matrixPower t P * sourcePhysicalMatrix n t x = sourcePhysicalMatrix n t x)
    (hr : sourcePhysicalMatrix n t x * matrixPower t P = sourcePhysicalMatrix n t x)
    (horth : x ∈ (sourceCompressedRaySpan n t P z)ᗮ) (i : ι) :
    inner ℂ (coherentTensor n (z i)) x = 0 :=
  inner_eq_zero_of_compressedSpan_orthogonal _ _ _ x (matrixPower_selfAdjoint t P hPh)
    hl hr horth i

theorem source_coherent_orthogonal_of_span_le (n t : ℕ)
    (P : Matrix (Bits n) (Bits n) ℂ) (z : ι → EuclideanSpace ℂ (SiteAlphabet t))
    (S : Submodule ℂ (TensorHilbert n (SiteAlphabet t)))
    (hS : sourceCompressedRaySpan n t P z ≤ S) (x : TensorHilbert n (SiteAlphabet t))
    (hPh : Pᴴ = P)
    (hl : matrixPower t P * sourcePhysicalMatrix n t x = sourcePhysicalMatrix n t x)
    (hr : sourcePhysicalMatrix n t x * matrixPower t P = sourcePhysicalMatrix n t x)
    (horth : x ∈ Sᗮ) (i : ι) : inner ℂ (coherentTensor n (z i)) x = 0 :=
  inner_eq_zero_of_compressedSpan_le _ _ _ S hS x (matrixPower_selfAdjoint t P hPh)
    hl hr horth i

/-! ## Exact compatibility with the checked physical `t = 1, 2` interfaces -/

theorem sourceUnary_matrix_coordinates (n : ℕ) (x : TensorHilbert n (SiteAlphabet 1))
    (y z : Bits n) :
    unaryPhysicalMatrix n (tensorReindex n sourceUnarySiteEquiv x) y z =
      sourcePhysicalMatrix n 1 x (fun _ => y) (fun _ => z) := rfl

theorem sourceTwo_matrix_coordinates (n : ℕ) (x : TensorHilbert n (SiteAlphabet 2))
    (y z : Bits n × Bits n) :
    physicalMatrix n (tensorReindex n sourceTwoSiteEquiv x) y z =
      sourcePhysicalMatrix n 2 x ![y.1, y.2] ![z.1, z.2] := by
  change x (fun i => (![y.1 i, y.2 i], ![z.1 i, z.2 i])) =
    x (fun i => (fun a => ![y.1, y.2] a i, fun a => ![z.1, z.2] a i))
  apply congrArg x.ofLp
  funext i
  apply Prod.ext <;> funext a <;> fin_cases a <;> rfl

/-- Source-alphabet unary coherent orthogonality follows through the checked
isometry, not through an assumed equality of inner products. -/
theorem sourceUnary_coherent_orthogonal (n : ℕ) (P : Matrix (Bits n) (Bits n) ℂ)
    (z : ι → EuclideanSpace ℂ (SiteAlphabet 1)) (x : TensorHilbert n (SiteAlphabet 1))
    (hPh : Pᴴ = P)
    (hl : P * unaryPhysicalMatrix n (tensorReindex n sourceUnarySiteEquiv x) =
      unaryPhysicalMatrix n (tensorReindex n sourceUnarySiteEquiv x))
    (hr : unaryPhysicalMatrix n (tensorReindex n sourceUnarySiteEquiv x) * P =
      unaryPhysicalMatrix n (tensorReindex n sourceUnarySiteEquiv x))
    (horth : tensorReindex n sourceUnarySiteEquiv x ∈
      (unaryCompressedRaySpan n P (fun i => coordinateReindex sourceUnarySiteEquiv (z i)))ᗮ)
    (i : ι) : inner ℂ (coherentTensor n (z i)) x = 0 := by
  have h := unary_coherent_orthogonal_of_mem_orthogonal n P
    (fun i => coordinateReindex sourceUnarySiteEquiv (z i))
    (tensorReindex n sourceUnarySiteEquiv x) hPh hl hr horth i
  rw [← tensorReindex_coherent, LinearIsometryEquiv.inner_map_map] at h
  exact h

theorem sourceTwo_coherent_orthogonal (n : ℕ) (P : Matrix (Bits n) (Bits n) ℂ)
    (z : ι → EuclideanSpace ℂ (SiteAlphabet 2)) (x : TensorHilbert n (SiteAlphabet 2))
    (hPh : Pᴴ = P)
    (hl : (P ⊗ₖ P) * physicalMatrix n (tensorReindex n sourceTwoSiteEquiv x) =
      physicalMatrix n (tensorReindex n sourceTwoSiteEquiv x))
    (hr : physicalMatrix n (tensorReindex n sourceTwoSiteEquiv x) * (P ⊗ₖ P) =
      physicalMatrix n (tensorReindex n sourceTwoSiteEquiv x))
    (horth : tensorReindex n sourceTwoSiteEquiv x ∈
      (twoReplicaCompressedRaySpan n P (fun i => coordinateReindex sourceTwoSiteEquiv (z i)))ᗮ)
    (i : ι) : inner ℂ (coherentTensor n (z i)) x = 0 := by
  have h := twoReplica_coherent_orthogonal_of_mem_orthogonal n P
    (fun i => coordinateReindex sourceTwoSiteEquiv (z i))
    (tensorReindex n sourceTwoSiteEquiv x) hPh hl hr horth i
  rw [← tensorReindex_coherent, LinearIsometryEquiv.inner_map_map] at h
  exact h

end
end AdditiveDichotomyRebuild.SourceCompressedRayOrthogonality
