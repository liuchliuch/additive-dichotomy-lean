import AdditiveDichotomyRebuild.NativePolynomialKernelAdapter
import AdditiveDichotomyRebuild.TensorCoordinateRelabeling

/-!
# Local decay near a solution of the native tensor equations

Let `z₀` be a unit solution with injective projective Jacobian. For
unit tensors in the replicated commutant orthogonal to the coherent
power of `z₀`, the squared coherent overlap decays exponentially in
the width, uniformly on a fixed cap around `z₀`.
-/
namespace AdditiveDichotomyRebuild.NativeArbitraryVacuumDecay
open GateSemantics ProjectiveTower ReplicaTensorEquations SymmetricCommutantContractions
open NativePolynomialKernelAdapter CoherentExcitationDecay PolynomialAnnihilationBridge
open ArbitraryVacuumExcitationDecay TensorCoordinateRelabeling
open scoped BigOperators
noncomputable section

/-- Each literal native tensor equation is homogeneous of its gate arity. -/
theorem homogeneousEntryPolynomial_isHomogeneous (n t : ℕ) (y x : SiteBits n t) :
    (homogeneousEntryPolynomial n y x).IsHomogeneous n := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin n => (MvPolynomial.X (y i, x i) : EntryPolynomial t))
    (fun _ => 1) (fun i hi => MvPolynomial.isHomogeneous_X ℂ (y i, x i))
  simpa [homogeneousEntryPolynomial] using h

theorem tensorEquationPolynomial_isHomogeneous (G : GateLibrary) (t : ℕ)
    (e : EquationIndex G t) : (tensorEquationPolynomial G t e).IsHomogeneous (G.arity e.1) := by
  unfold tensorEquationPolynomial
  apply MvPolynomial.IsHomogeneous.sub
  · apply MvPolynomial.IsHomogeneous.sum
    intro z hz
    exact (homogeneousEntryPolynomial_isHomogeneous (G.arity e.1) t z e.2.2).C_mul _
  · apply MvPolynomial.IsHomogeneous.sum
    intro z hz
    simpa only [mul_comm] using
      (homogeneousEntryPolynomial_isHomogeneous (G.arity e.1) t e.2.1 z).C_mul
        (replicated t (G.matrix e.1) z e.2.2)

/-- Local decay on the symmetric matrix commutant assuming tangent
injectivity of the original derivative at the chosen one-site zero.
No normalized annihilator-kernel hypothesis is required. -/
theorem native_commutant_fixed_cap_decay (G : GateLibrary) (t : ℕ)
    (z₀ : EuclideanSpace ℂ (Bits t × Bits t)) (hz₀ : ‖z₀‖ = 1)
    (hzero : ∀ e : EquationIndex G t,
      MvPolynomial.eval z₀.ofLp (tensorEquationPolynomial G t e) = 0)
    (hjac : ProjectiveJacobianInjective (tensorEquationPolynomial G t) z₀) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (x : symmetricMatrices N t) (z : EuclideanSpace ℂ (Bits t × Bits t)),
        ‖(matrixSectorEquiv N t x).val‖ = 1 → ‖z‖ = 1 →
        CommutesWithReplicatedWidthGroup G N t x.val →
        inner ℂ (coherentTensor N z₀) (matrixSectorEquiv N t x).val = 0 →
        1 - ‖inner ℂ z₀ z‖ ^ 2 ≤ δ / 8 →
        ‖inner ℂ (coherentTensor N z) (matrixSectorEquiv N t x).val‖ ^ 2 ≤
          Real.exp (-c * N) := by
  obtain ⟨δ, c, hδ, hδ1, hc, N₀, hdecay⟩ := finite_alphabet_fixed_cap_decay
    (default : Bits t × Bits t) (fun e : EquationIndex G t => G.arity e.1)
    (tensorEquationPolynomial G t) (tensorEquationPolynomial_isHomogeneous G t)
    z₀ hz₀ hzero hjac
  refine ⟨δ, c, hδ, hδ1, hc, N₀, ?_⟩
  intro N hN x z hx hz hcomm horth hcap
  exact hdecay N hN (matrixSectorEquiv N t x) z hx hz
    (native_commutant_generic_kernels G N t x hcomm) horth hcap

end
end AdditiveDichotomyRebuild.NativeArbitraryVacuumDecay
