import AdditiveDichotomyRebuild.NativeCleanCompression
import AdditiveDichotomyRebuild.NativePolynomialCleanControl

/-!
# Polynomial native clean generation under complete computational compression

The existing native word is split by an actual star-algebra equivalence,
compressed at the complete specified endpoint, and repeated on fresh wires.
The elementary clean family is the sole simulation hypothesis. All new words,
errors, repetitions, and polynomial gate/auxiliary bounds are constructed.
-/

namespace AdditiveDichotomyRebuild.NativePolynomialCleanCompression

open GateSemantics WeakCompressionBounds FreshCompressionRealization
  NativeFreshAncillaComposition NativePolynomialCleanControl AdmissibleLieClosureBudgets
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

/-- Literal contiguous bit regrouping at the Hilbert operator level. -/
def operatorSplitEquiv (n q : ℕ) :
    Operator (Bits (n + q)) ≃⋆ₐ[ℂ] Operator (Bits n × Bits q) :=
  ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm.trans
    (PositiveNativeCleanApproximation.splitStarAlgEquiv n q)).trans
      (Matrix.toEuclideanCLM (𝕜 := ℂ))

@[simp] theorem operatorSplitEquiv_toEuclideanCLM (n q : ℕ) (A : QubitMatrix (n + q)) :
    operatorSplitEquiv n q (Matrix.toEuclideanCLM (𝕜 := ℂ) A) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (splitMatrix A) := by
  simp only [operatorSplitEquiv, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply]
  rfl

@[simp] theorem operatorSplitEquiv_norm (n q : ℕ) (A : Operator (Bits (n + q))) :
    ‖operatorSplitEquiv n q A‖ = ‖A‖ := StarAlgEquiv.norm_map (operatorSplitEquiv n q) A

@[simp] theorem operatorSplitEquiv_real_smul (n q : ℕ) (t : ℝ)
    (A : Operator (Bits (n + q))) :
    operatorSplitEquiv n q (t • A) = t • operatorSplitEquiv n q A :=
  (operatorSplitEquiv n q).toAlgEquiv.toAlgHom.map_smul_of_tower t A

set_option synthInstance.maxHeartbeats 100000 in
@[simp] theorem operatorSplitEquiv_exp (n q : ℕ) (A : Operator (Bits (n + q))) :
    operatorSplitEquiv n q (NormedSpace.exp A) =
      NormedSpace.exp (operatorSplitEquiv n q A) := by
  letI : NormedAlgebra ℚ (Operator (Bits (n + q))) := .restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Operator (Bits n × Bits q)) := .restrictScalars ℚ ℂ _
  have hc : Continuous (operatorSplitEquiv n q) :=
    ((operatorSplitEquiv n q).toAlgEquiv.toLinearMap.mkContinuous 1 (by
      intro x
      change ‖operatorSplitEquiv n q x‖ ≤ 1 * ‖x‖
      rw [operatorSplitEquiv_norm, one_mul])).continuous
  exact NormedSpace.map_exp (operatorSplitEquiv n q) hc A

theorem operatorSplitEquiv_skewAdjoint (n q : ℕ) (A : Operator (Bits (n + q)))
    (hA : A ∈ skewAdjoint (Operator (Bits (n + q)))) :
    operatorSplitEquiv n q A ∈ skewAdjoint (Operator (Bits n × Bits q)) := by
  change star A = -A at hA
  change star (operatorSplitEquiv n q A) = -operatorSplitEquiv n q A
  rw [← map_star, hA, map_neg]

@[simp] theorem splitOperator_eq {G : GateLibrary} {n q : ℕ}
    (u : NativeBlock G (n + q)) :
    NativeBlock.splitOperator u = operatorSplitEquiv n q u.operator := by
  rw [NativeBlock.operator, operatorSplitEquiv_toEuclideanCLM]
  rfl

/-- The primitive word's complete clean error is exactly preserved by splitting. -/
theorem split_approximates {G : GateLibrary} {n q : ℕ}
    (u : NativeBlock G (n + q)) (A : Operator (Bits (n + q))) (t ε : ℝ)
    (hu : u.Approximates (NormedSpace.exp (t • A)) ε) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      ‖NativeBlock.splitOperator u - ζ •
        NormedSpace.exp (t • operatorSplitEquiv n q A)‖ ≤ ε := by
  obtain ⟨ζ, hζ, he⟩ := hu
  refine ⟨ζ, hζ, ?_⟩
  rw [splitOperator_eq, ← operatorSplitEquiv_real_smul, ← operatorSplitEquiv_exp,
    ← map_smul, ← map_sub, operatorSplitEquiv_norm]
  exact he

/-- A shared polynomial pays for every fresh compressed wire as well as
all simulator auxiliaries. The larger coefficient also bounds gate count. -/
theorem compression_resource_bound (c C d k q x : ℕ) (hc : 0 < c) (hk : 0 < k)
    (hx : x ≤ C * (4 * (c * k) * k) ^ d) :
    (c * k) * (q + x) ≤ (2 * c * (q + C) * (4 * c) ^ d) * k ^ (2 * d + 1) := by
  have hmb : 0 < 4 * (c * k) * k := by positivity
  have hm : 1 ≤ (4 * (c * k) * k) ^ d := one_le_pow₀ (show 1 ≤ 4 * (c * k) * k by omega)
  apply sum_resource_bound c (q + C) d k q x
  · calc
      q ≤ q + C := Nat.le_add_right _ _
      _ ≤ (q + C) * (4 * (c * k) * k) ^ d := Nat.le_mul_of_pos_right _ (by omega)
  · exact hx.trans (Nat.mul_le_mul_right _ (Nat.le_add_left C q))

/-- For r=ck and primitive inverse accuracy 4rk, both the native clean
implementation error and the quadratic compression error fit the target 1/k. -/
theorem compression_accuracy_budget (L t : ℝ) (r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hlarge : 6 * (k : ℝ) * t ^ 2 * L ^ 2 ≤ (r : ℝ)) :
    (r : ℝ) * (1 / (4 * r * k : ℕ)) + 2 * t ^ 2 * L ^ 2 / r ≤ 1 / (k : ℝ) := by
  have hi := sum_implementation_budget r k hr hk
  have hi' : (r : ℝ) * (1 / (4 * r * k : ℕ)) ≤ (1 / (k : ℝ)) / 2 := by
    have hnonneg : 0 ≤ (r : ℝ) * (1 / (4 * r * k : ℕ)) := by positivity
    nlinarith
  have ha := sum_analytic_budget (2 * t ^ 2 * L ^ 2) (by positivity) r k hr hk
    (by nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg L), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  linarith

/-- Full polynomial family assembly from the original native family. -/
theorem polynomial_native_compression {G : GateLibrary} {n q : ℕ}
    (a : Bits q) (A : Operator (Bits (n + q)))
    (hA : A ∈ skewAdjoint (Operator (Bits (n + q))))
    (T : ℝ) (hT : 0 ≤ T) (C d : ℕ)
    (simA : PolynomialNativeCleanFamily G A (max T 1) C d) :
    let c := sumCoefficient ‖A‖ T
    PolynomialNativeCleanFamily G
      (compression (computationalEmbedding a) (operatorSplitEquiv n q A))
      T (2 * c * (q + C) * (4 * c) ^ d) (2 * d + 1) := by
  let c := sumCoefficient ‖A‖ T
  change PolynomialNativeCleanFamily G
    (compression (computationalEmbedding a) (operatorSplitEquiv n q A))
    T (2 * c * (q + C) * (4 * c) ^ d) (2 * d + 1)
  intro t ht k hk
  let r := c * k
  let m := 4 * r * k
  obtain ⟨hr, hsmall, hlarge⟩ := sum_schedule_conditions ‖A‖ T t (norm_nonneg _) hT ht k hk
  have hr' : 0 < r := hr
  have hc : 0 < c := repetitions_pos _ _
  have hm : 0 < m := by dsimp [m]; positivity
  have htime := divided_time_bound T t hT ht r hr'
  obtain ⟨u, hu, hlu, hau⟩ := simA (t / r) htime m hm
  refine ⟨(NativeBlock.compress a u).repeatFresh r, ?_, ?_, ?_⟩
  · have hs : |t| * ‖operatorSplitEquiv n q A‖ ≤ (r : ℝ) := by
      simpa only [operatorSplitEquiv_norm] using hsmall
    have he := NativeBlock.repeated_compress_approx a u (operatorSplitEquiv n q A)
      (operatorSplitEquiv_skewAdjoint n q A hA) t r hr' hs (1 / (m : ℝ))
      (split_approximates u A (t / r) (1 / (m : ℝ)) hu)
    apply approximates_mono he
    simp only [operatorSplitEquiv_norm]
    exact compression_accuracy_budget ‖A‖ t r k hr' hk hlarge
  · rw [NativeBlock.repeatFresh_length, NativeBlock.compress_length]
    exact (Nat.mul_le_mul_left r (Nat.le_add_left u.length q)).trans
      (compression_resource_bound c C d k q u.length hc hk hlu)
  · rw [NativeBlock.repeatFresh_auxiliary, NativeBlock.compress_auxiliary]
    exact compression_resource_bound c C d k q u.auxiliary hc hk hau

/-- Actual complete computational compression preserves polynomial native
clean generation, including all fresh-wire overhead and the comparison phase. -/
theorem polynomialNativeCleanGenerator_compression {G : GateLibrary} {n q : ℕ}
    (a : Bits q) {A : Operator (Bits (n + q))}
    (hA : PolynomialNativeCleanGenerator G A) :
    PolynomialNativeCleanGenerator G
      (compression (computationalEmbedding a) (operatorSplitEquiv n q A)) := by
  refine ⟨compression_skewAdjoint _ _ (operatorSplitEquiv_skewAdjoint n q A hA.1), ?_⟩
  intro T hT
  obtain ⟨C, d, hF⟩ := hA.2 (max T 1) (by positivity)
  exact ⟨_, _, polynomial_native_compression a A hA.1 T hT C d hF⟩

end
end AdditiveDichotomyRebuild.NativePolynomialCleanCompression
