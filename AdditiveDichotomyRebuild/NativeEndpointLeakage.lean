import AdditiveDichotomyRebuild.EncodedInvariantFlow

/-!
# From one clean endpoint to the full native circuit output

The input is an unnormalized complete-endpoint approximation with error ε.
The conclusion is a full circuit-output vector bound sqrt(2 ε), including
all other auxiliary outputs. These two tolerances are not identified.
Requesting endpoint precision 1/(2 k²) gives full-output precision 1/k,
with a proved polynomial increase in native gate and auxiliary counts.
-/
namespace AdditiveDichotomyRebuild.NativeEndpointLeakage
open GateSemantics WeakCompressionBounds NativeFreshAncillaComposition
  NativeCleanLieRealization NativePolynomialCleanControl
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

section Geometry
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A nearly correct isometric projection controls the entire vector, with
square-root rather than linear loss. The norm condition follows from the
actual unitary circuit and the unitary comparison target below. -/
theorem isometry_output_error (J : E →ₗᵢ[ℂ] F) (x : F) (v : E) (ε : ℝ)
    (hε : 0 ≤ ε) (hx : ‖x‖ ≤ ‖v‖)
    (he : ‖J.toContinuousLinearMap.adjoint x - v‖ ≤ ε * ‖v‖) :
    ‖x - J v‖ ≤ Real.sqrt (2 * ε) * ‖v‖ := by
  have hi := re_inner_le_norm (𝕜 := ℂ) (v - J.toContinuousLinearMap.adjoint x) v
  rw [inner_sub_left, map_sub, ← norm_sq_eq_re_inner,
    ContinuousLinearMap.adjoint_inner_left] at hi
  change ‖v‖ ^ 2 - RCLike.re (inner ℂ x (J v)) ≤
    ‖v - J.toContinuousLinearMap.adjoint x‖ * ‖v‖ at hi
  have he' : ‖v - J.toContinuousLinearMap.adjoint x‖ ≤ ε * ‖v‖ := by
    rwa [norm_sub_rev]
  have hn : ‖x‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg v]
  have hprod := mul_le_mul_of_nonneg_right he' (norm_nonneg v)
  have hs : ‖x - J v‖ ^ 2 ≤ 2 * ε * ‖v‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), J.norm_map]
    nlinarith
  have hr : (Real.sqrt (2 * ε) * ‖v‖) ^ 2 = 2 * ε * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hp : 0 ≤ Real.sqrt (2 * ε) * ‖v‖ := by positivity
  nlinarith [norm_nonneg (x - J v)]
end Geometry

variable {G : GateLibrary} {n : ℕ}

/-- The evaluated original native circuit, in exact data/auxiliary coordinates. -/
def fullOperator (u : NativeBlock G n) : Operator (Bits n × Bits u.auxiliary) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (splitMatrix (evaluate u.circuit))

theorem fullOperator_unitary (u : NativeBlock G n) :
    fullOperator u ∈ unitary (Operator (Bits n × Bits u.auxiliary)) := by
  have h := (nativeUnitaryWord (n := n) (p := u.auxiliary) u.circuit).eval_mem_unitary
  rw [nativeUnitaryWord_eval] at h
  exact Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℂ)) h

theorem fullOperator_norm (u : NativeBlock G n) (v : Hilbert (Bits n × Bits u.auxiliary)) :
    ‖fullOperator u v‖ = ‖v‖ :=
  Unitary.norm_map (⟨fullOperator u, fullOperator_unitary u⟩ : unitary _) v

/-- The complete endpoint block is exactly the output slice of the full
native operator after the actual computational input is appended. -/
theorem endpoint_operator (u : NativeBlock G n) :
    u.operator = (computationalEmbedding u.output).toContinuousLinearMap.adjoint.comp
      ((fullOperator u).comp (computationalEmbedding u.input).toContinuousLinearMap) := by
  rw [← toCleanWord_block]
  change AdmissibleLieClosure.endpoint (nativeUnitaryWord u.circuit).eval u.input u.output = _
  rw [nativeUnitaryWord_eval]
  rfl

/-- This is a full unitary-circuit output estimate, not merely a bound on
the chosen auxiliary block. The same single global phase is retained. -/
theorem full_output_error (u : NativeBlock G n) (V : Operator (Bits n))
    (hV : V ∈ unitary (Operator (Bits n))) (ε : ℝ) (hε : 0 ≤ ε)
    (hu : u.Approximates V ε) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ v : Hilbert (Bits n),
      ‖fullOperator u (computationalEmbedding u.input v) -
        ζ • computationalEmbedding u.output (V v)‖ ≤ Real.sqrt (2 * ε) * ‖v‖ := by
  obtain ⟨ζ, hζ, he⟩ := hu
  refine ⟨ζ, hζ, ?_⟩
  intro v
  have hv : ‖ζ • V v‖ = ‖v‖ := by
    rw [norm_smul, hζ, one_mul]
    exact Unitary.norm_map (⟨V, hV⟩ : unitary _) v
  have hn : ‖fullOperator u (computationalEmbedding u.input v)‖ ≤ ‖ζ • V v‖ := by
    rw [fullOperator_norm, (computationalEmbedding u.input).norm_map, hv]
  have he' : ‖(computationalEmbedding u.output).toContinuousLinearMap.adjoint
      (fullOperator u (computationalEmbedding u.input v)) - ζ • V v‖ ≤ ε * ‖ζ • V v‖ := by
    rw [hv]
    have huop := congrArg (fun L : Operator (Bits n) => L v) (endpoint_operator u)
    change u.operator v = (computationalEmbedding u.output).toContinuousLinearMap.adjoint
      (fullOperator u (computationalEmbedding u.input v)) at huop
    rw [← huop]
    change ‖(u.operator - ζ • V) v‖ ≤ _
    exact ((u.operator - ζ • V).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg v))
  have h := isometry_output_error (computationalEmbedding u.output)
    (fullOperator u (computationalEmbedding u.input v)) (ζ • V v) ε hε hn he'
  simpa only [map_smul, hv] using h

/-- Actual skew flows are unitary on the entire physical data space. -/
theorem skew_flow_unitary (A : Operator (Bits n))
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (t : ℝ) :
    NormedSpace.exp (t • A) ∈ unitary (Operator (Bits n)) := by
  letI : NormedAlgebra ℚ (Operator (Bits n)) := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (real_smul_skewAdjoint A hA t)

/-- The squared endpoint precision is explicit; ε is not reused as a
full-output error. Both sides use integer inverse accuracy k > 0. -/
theorem sqrt_precision (k : ℕ) (hk : 0 < k) :
    Real.sqrt (2 * (1 / ((2 * k ^ 2 : ℕ) : ℝ))) = 1 / (k : ℝ) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have h : 2 * (1 / ((2 * k ^ 2 : ℕ) : ℝ)) = (1 / (k : ℝ)) ^ 2 := by
    push_cast
    field_simp
    <;> ring
  rw [h, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

/-- Mathematical clean families therefore also have polynomial full-output
accuracy. The degree doubles because the endpoint precision is 1/(2k²). -/
theorem polynomial_full_output_family (A : Operator (Bits n))
    (hA : PolynomialNativeCleanGenerator G A) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C d : ℕ, ∀ t : ℝ, |t| ≤ T → ∀ k : ℕ, 0 < k →
      ∃ (u : NativeBlock G n) (ζ : ℂ), ‖ζ‖ = 1 ∧
        (∀ v : Hilbert (Bits n),
          ‖fullOperator u (computationalEmbedding u.input v) -
            ζ • computationalEmbedding u.output (NormedSpace.exp (t • A) v)‖ ≤
              (1 / (k : ℝ)) * ‖v‖) ∧
        u.length ≤ C * k ^ d ∧ u.auxiliary ≤ C * k ^ d := by
  obtain ⟨C, d, hF⟩ := hA.2 T hT
  refine ⟨C * 2 ^ d, 2 * d, ?_⟩
  intro t ht k hk
  obtain ⟨u, hu, hl, ha⟩ := hF t ht (2 * k ^ 2) (by positivity)
  obtain ⟨ζ, hζ, he⟩ := full_output_error u _ (skew_flow_unitary A hA.1 t)
    (1 / ((2 * k ^ 2 : ℕ) : ℝ)) (by positivity) hu
  rw [sqrt_precision k hk] at he
  have hbudget : C * (2 * k ^ 2) ^ d = (C * 2 ^ d) * k ^ (2 * d) := by
    rw [mul_pow, ← pow_mul]
    ring
  exact ⟨u, ζ, hζ, he, hl.trans_eq hbudget, ha.trans_eq hbudget⟩

end
end AdditiveDichotomyRebuild.NativeEndpointLeakage
