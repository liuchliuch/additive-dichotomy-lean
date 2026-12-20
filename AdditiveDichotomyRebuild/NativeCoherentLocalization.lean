import AdditiveDichotomyRebuild.NativePolynomialCommutantBridge
import AdditiveDichotomyRebuild.CoherentLocalizationOriginal

/-!
# Coherent localization of the actual native replicated commutant

This instantiates the original-polynomial localization theorem with the
literal replicated native gate equations. Symmetry, homogeneous degrees,
and all bosonic kernel hypotheses are derived. Normalization is the actual
Hilbert–Schmidt sum of matrix entries. The stated zero-locus and projective
Jacobian hypotheses remain geometric inputs, not a proved classification.
-/
namespace AdditiveDichotomyRebuild.NativeCoherentLocalization
open GateSemantics ReplicaTensorEquations NativePolynomialCommutantBridge
open PolynomialAnnihilationBridge CoherentExcitationDecay
open CoherentSphereResolution ArbitraryVacuumExcitationDecay CoherentFiniteZeroCaps
open MeasureTheory Filter Metric Set
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι]

/-- Actual matrix normalization gives unit norm after the concrete Hilbert
coordinate identification, without assuming an isometry or norm conversion. -/
theorem commutantSector_unit (G : GateLibrary) (n t : ℕ) (X : SiteMatrix n t)
    (hX : CommutesWithReplicatedWidthGroup G n t X)
    (hunit : (∑ y, ∑ x, ‖X y x‖ ^ 2) = 1) :
    ‖(commutantSector G n t X hX).val‖ = 1 := by
  have hsq := commutantSector_norm_sq G n t X hX
  rw [hunit] at hsq
  nlinarith [norm_nonneg (commutantSector G n t X hX).val]

/-- Source-facing localization at arbitrary cofinal physical widths. The
polynomial kernels are consequences of the actual native group commutant. -/
theorem native_coherent_localization
    (G : GateLibrary) (t : ℕ)
    (z₀ : ι → EuclideanSpace ℂ (Bits t × Bits t)) (hz₀ : ∀ i, ‖z₀ i‖ = 1)
    (hzero : ∀ i e, MvPolynomial.eval (z₀ i).ofLp (tensorEquationPolynomial G t e) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective (tensorEquationPolynomial G t) (z₀ i))
    (Y : Set (ComplexSphere (Bits t × Bits t)))
    (hcover : ∀ z : ComplexSphere (Bits t × Bits t),
      (∀ e, MvPolynomial.eval z.val.ofLp (tensorEquationPolynomial G t e) = 0) →
        z ∈ Y ∨ ∃ i, z ∈ phaseRay (z₀ i))
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (X : ∀ k, SiteMatrix (w k) t)
    (hcomm : ∀ k, CommutesWithReplicatedWidthGroup G (w k) t (X k))
    (hunit : ∀ k, (∑ y, ∑ x, ‖X k y x‖ ^ 2) = 1)
    (horth : ∀ᶠ k in atTop, ∀ i, inner ℂ (coherentTensor (w k) (z₀ i))
      (commutantSector G (w k) t (X k) (hcomm k)).val = 0)
    (N : Set (ComplexSphere (Bits t × Bits t))) (hN : IsOpen N) (hYN : Y ⊆ N) :
    Tendsto (fun k => (coherentMeasure (w k)
      (commutantSector G (w k) t (X k) (hcomm k)).val).real N) atTop (𝓝 1) := by
  exact CoherentLocalizationOriginal.coherent_localization
    (default : Bits t × Bits t) (fun e : EquationIndex G t => G.arity e.1)
    (tensorEquationPolynomial G t) (tensorEquationPolynomial_isHomogeneous G t)
    z₀ hz₀ hzero hjac Y hcover w hw
    (fun k => commutantSector G (w k) t (X k) (hcomm k))
    (fun k => commutantSector_unit G (w k) t (X k) (hcomm k) (hunit k))
    (fun k => commutantSector_kernels G (w k) t (X k) (hcomm k)) horth N hN hYN

/-- In the no-residual case, such an actual normalized commutant sequence
orthogonal to every listed regular zero is impossible. -/
theorem native_no_sequence_when_all_zeros_regular
    (G : GateLibrary) (t : ℕ)
    (z₀ : ι → EuclideanSpace ℂ (Bits t × Bits t)) (hz₀ : ∀ i, ‖z₀ i‖ = 1)
    (hzero : ∀ i e, MvPolynomial.eval (z₀ i).ofLp (tensorEquationPolynomial G t e) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective (tensorEquationPolynomial G t) (z₀ i))
    (hcover : ∀ z : ComplexSphere (Bits t × Bits t),
      (∀ e, MvPolynomial.eval z.val.ofLp (tensorEquationPolynomial G t e) = 0) →
        ∃ i, z ∈ phaseRay (z₀ i))
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (X : ∀ k, SiteMatrix (w k) t)
    (hcomm : ∀ k, CommutesWithReplicatedWidthGroup G (w k) t (X k))
    (hunit : ∀ k, (∑ y, ∑ x, ‖X k y x‖ ^ 2) = 1)
    (horth : ∀ᶠ k in atTop, ∀ i, inner ℂ (coherentTensor (w k) (z₀ i))
      (commutantSector G (w k) t (X k) (hcomm k)).val = 0) : False := by
  exact CoherentLocalizationOriginal.no_sequence_when_all_zeros_regular
    (default : Bits t × Bits t) (fun e : EquationIndex G t => G.arity e.1)
    (tensorEquationPolynomial G t) (tensorEquationPolynomial_isHomogeneous G t)
    z₀ hz₀ hzero hjac hcover w hw
    (fun k => commutantSector G (w k) t (X k) (hcomm k))
    (fun k => commutantSector_unit G (w k) t (X k) (hcomm k) (hunit k))
    (fun k => commutantSector_kernels G (w k) t (X k) (hcomm k)) horth

end
end AdditiveDichotomyRebuild.NativeCoherentLocalization
