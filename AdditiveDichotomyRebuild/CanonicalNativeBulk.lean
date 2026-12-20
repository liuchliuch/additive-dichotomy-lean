import AdditiveDichotomyRebuild.ResidualNativeSourceSpan
import AdditiveDichotomyRebuild.ExceptionalThresholdStability

/-!
# The canonical actual native bulk supplies the analytic growth hypotheses

The bulk is the orthogonal complement of the intrinsic exceptional
subrepresentation below the exponential cutoff. Its invariance and the
lower bound on every nonzero invariant subspace follow from the proved
semisimple unitary representation theory. They are not new hypotheses
on the source library.

The final span theorem uses this specific physical bulk. Its dimension
may be zero at individual widths; no assertion that it equals the whole
physical space, or that its dimension is already asymptotically 2^n, is made.
-/
namespace AdditiveDichotomyRebuild.CanonicalNativeBulk

open GateSemantics ProjectiveTower NativeTwoReplicaBulkExclusion
open NativeBellCharacterBridge NativeBellMultiplicityAdapter ResidualNativeSourceSpan
open MultiplicitySliceCompression DesignCommutantGenerators
open BulkMatrixDensity BulkDensitySpectrum ActualUnaryBulkExclusion
open Filter
open scoped Topology Matrix.Norms.Elementwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The original width group acts on the literal physical Euclidean space. -/
def physicalRepresentation (G : GateLibrary) (n : ℕ) :
    Representation ℂ (widthGroup G n) (EuclideanSpace ℂ (Bits n)) where
  toFun u := Matrix.toEuclideanLin (u.val : QubitMatrix n)
  map_one' := Matrix.toLpLin_one 2
  map_mul' u v := Matrix.toLpLin_mul_same _ _ _

theorem physicalRepresentation_isUnitary (G : GateLibrary) (n : ℕ) :
    CanonicalExceptionalSpace.IsUnitary (physicalRepresentation G n) := by
  intro u x y
  let A : QubitMatrix n := u.val
  have hu : GateSemantics.IsUnitary A := widthGroup_isUnitary u.property
  have hA : A.conjTranspose.toEuclideanLin.comp A.toEuclideanLin = LinearMap.id := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
      using congrArg (fun B : QubitMatrix n => B.toEuclideanLin) hu.1
  change inner ℂ (A.toEuclideanLin x) (A.toEuclideanLin y) = inner ℂ x y
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change inner ℂ x ((A.conjTranspose.toEuclideanLin.comp A.toEuclideanLin) y) = _
  rw [hA]
  rfl

/-- The intrinsic exceptional summands are removed at the literal floor
of exp(κ n), so the source cutoff has no rounding ambiguity. -/
def bulkSubrepresentation (G : GateLibrary) (κ : ℝ) (n : ℕ) :
    Subrepresentation (physicalRepresentation G n) :=
  CanonicalExceptionalSpace.orthogonal (physicalRepresentation G n)
    (physicalRepresentation_isUnitary G n)
    (CanonicalExceptionalSpace.exceptional (physicalRepresentation G n)
      (ExceptionalThresholdStability.threshold κ n))

def bulk (G : GateLibrary) (κ : ℝ) (n : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Bits n)) :=
  (bulkSubrepresentation G κ n).toSubmodule

theorem bulk_invariant (G : GateLibrary) (κ : ℝ) (n : ℕ) :
    Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap)
      (bulk G κ n) := by
  intro g x hx
  exact (bulkSubrepresentation G κ n).apply_mem_toSubmodule g hx

/-- Every nonzero invariant subspace of the actual canonical bulk has
strictly greater dimension than exp(κ n). This holds at every width. -/
theorem bulk_dimension_lower_bound (G : GateLibrary) (κ : ℝ) (n : ℕ)
    (S : Submodule ℂ (EuclideanSpace ℂ (Bits n)))
    (hS : S ≤ bulk G κ n) (hne : S ≠ ⊥)
    (hinv : Invariant
      (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) S) :
    Real.exp (κ * n) < (Module.finrank ℂ S : ℝ) := by
  let P : Subrepresentation (physicalRepresentation G n) :=
    { toSubmodule := S
      apply_mem_toSubmodule g x hx := hinv g x hx }
  have hP : P ≠ ⊥ := by
    intro h
    apply hne
    exact congrArg Subrepresentation.toSubmodule h
  have hdim := CanonicalExceptionalSpace.bulk_subrepresentation_finrank_gt
    (physicalRepresentation G n) (physicalRepresentation_isUnitary G n)
    (ExceptionalThresholdStability.threshold κ n) P hP hS
  exact Nat.lt_of_floor_lt hdim

/-- The second commutant on the canonical native bulk has the actual
H-pair/Bell source span. Invariance and exponential bulk growth are now
conclusions of the intrinsic bulk construction. -/
theorem canonical_native_bulk_source_span
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n in atTop, ∀ (v : Type) [Fintype v] [DecidableEq v]
      (ρ : widthGroup G n →* Matrix.unitaryGroup v ℂ)
      (K : Matrix (Bits n) v ℂ),
      K.conjTranspose * K = 1 →
      (∀ u, (widthUnitaryRepresentation G n u).val * K = K * (ρ u).val) →
      K * K.conjTranspose = orthogonalProjectionMatrix (bulk G κ n) →
      pairCommutant (fun u => (ρ u).val) ≤
        Submodule.span ℂ (Set.range (sourceGenerator (fun q => compress K (hPower G n q))
          (bulkBellVector (G := G) K))) :=
  residual_native_bulk_source_span G hf hp hm (bulk G κ) (bulk_invariant G κ) κ hκ
    (fun n S hS hne hinv => (bulk_dimension_lower_bound G κ n S hS hne hinv).le)

/-- The concrete canonical-bulk specialization of the full native
irreducible-slice dichotomy. No bulk-growth, source-span, scalar-compression,
or Bell-character premise is supplied by the caller. -/
theorem canonical_native_multiplicity_dichotomy
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : TensorSquareReduction.HasExactUnaryCharacters G)
    (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n in atTop, ∀ (v m : Type) [Fintype v] [DecidableEq v] [Fintype m] [DecidableEq m]
      (ρ : widthGroup G n →* Matrix.unitaryGroup v ℂ)
      (σ : widthGroup G n →* Matrix.unitaryGroup m ℂ)
      [Representation.IsIrreducible (MultiplicityBellForms.representation σ)]
      (K : Matrix (Bits n) v ℂ),
      K.conjTranspose * K = 1 →
      (∀ u, (widthUnitaryRepresentation G n u).val * K = K * (ρ u).val) →
      K * K.conjTranspose = orthogonalProjectionMatrix (bulk G κ n) →
      ∀ (J : Matrix v m ℂ), J.conjTranspose * J = 1 →
      (∀ u, (ρ u).val * J = J * (σ u).val) →
      ∃ ξ : widthGroup G n →* ℂˣ,
        pairCommutant (fun u => (σ u).val) = unitarySpan ∨
          ∃ C : NativeBellForm G, compressedBell J (bulkBellVector K C) ≠ 0 ∧
            compressedBell J (bulkBellVector K C) ∈ MultiplicityBellForms.tensorSpace σ ξ ∧
            IsUnit (compressedBell J (bulkBellVector K C)) ∧
            ((compressedBell J (bulkBellVector K C)).transpose = compressedBell J (bulkBellVector K C) ∨
              (compressedBell J (bulkBellVector K C)).transpose = -compressedBell J (bulkBellVector K C)) ∧
            (Matrix.toLin' (contraction (vec (compressedBell J (bulkBellVector K C))))).range =
              Submodule.span ℂ {vec (compressedBell J (bulkBellVector K C))} ∧
            pairCommutant (fun u => (σ u).val) =
              formSpan (vec (compressedBell J (bulkBellVector K C))) :=
  residual_native_multiplicity_dichotomy G hf hp hm hexact (bulk G κ)
    (bulk_invariant G κ) κ hκ
    (fun n S hS hne hinv => (bulk_dimension_lower_bound G κ n S hS hne hinv).le)

end
end AdditiveDichotomyRebuild.CanonicalNativeBulk
