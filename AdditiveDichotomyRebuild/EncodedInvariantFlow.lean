import AdditiveDichotomyRebuild.EncodedInvariantCore

/-!
# Exact encoded flows and phase-aware complete-endpoint error

Computational-basis injection is an isometry. Invariant generator
intertwining is lifted through the convergent exponential series. Native
endpoint approximation consequently controls the entire six-rail data
output vector at the specified complete auxiliary endpoint, including its
out-of-code data components, with the same scalar phase and operator-norm
error. Other auxiliary outputs of the full circuit are not bounded here.
No postselection normalization occurs.
-/
namespace AdditiveDichotomyRebuild.EncodedInvariantFlow
open GateSemantics WeakCompressionBounds EncodedInvariantCore
  NativeFreshAncillaComposition NativePolynomialCleanControl
open scoped BigOperators
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Zero extension along the actual computational encoding. -/
def encodingLinear (e : I ↪ J) : Hilbert I →ₗ[ℂ] Hilbert J where
  toFun v := WithLp.toLp 2 (fun y => ∑ x, if e x = y then v.ofLp x else 0)
  map_add' v w := by
    apply WithLp.ofLp_injective
    funext y
    change (∑ x, if e x = y then v.ofLp x + w.ofLp x else 0) =
      (∑ x, if e x = y then v.ofLp x else 0) +
        ∑ x, if e x = y then w.ofLp x else 0
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    split_ifs <;> simp
  map_smul' c v := by
    apply WithLp.ofLp_injective
    funext y
    change (∑ x, if e x = y then c * v.ofLp x else 0) =
      c * ∑ x, if e x = y then v.ofLp x else 0
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    split_ifs <;> simp

@[simp] theorem encodingLinear_on (e : I ↪ J) (v : Hilbert I) (x : I) :
    (encodingLinear e v).ofLp (e x) = v.ofLp x := by
  simp [encodingLinear, e.injective.eq_iff]

@[simp] theorem encodingLinear_off (e : I ↪ J) (v : Hilbert I)
    (y : J) (hy : y ∉ Finset.univ.image e) : (encodingLinear e v).ofLp y = 0 := by
  have hne : ∀ x, e x ≠ y := by
    intro x hx
    exact hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
  simp [encodingLinear, hne]

theorem encodingLinear_norm (e : I ↪ J) (v : Hilbert I) :
    ‖encodingLinear e v‖ = ‖v‖ := by
  have hsq : ‖encodingLinear e v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc
      (∑ y, ‖(encodingLinear e v).ofLp y‖ ^ 2) =
          ∑ y ∈ Finset.univ.image e, ‖(encodingLinear e v).ofLp y‖ ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro y hy hout
        simp [encodingLinear_off e v y hout]
      _ = ∑ x, ‖(encodingLinear e v).ofLp (e x)‖ ^ 2 :=
        Finset.sum_image (fun x _ z _ h => e.injective h)
      _ = ∑ x, ‖v.ofLp x‖ ^ 2 := by simp
  nlinarith [norm_nonneg (encodingLinear e v), norm_nonneg v]

def encodingIsometry (e : I ↪ J) : Hilbert I →ₗᵢ[ℂ] Hilbert J where
  toLinearMap := encodingLinear e
  norm_map' := encodingLinear_norm e

theorem encodingIsometry_matrix (e : I ↪ J) (v : Hilbert I) :
    (encodingIsometry e v).ofLp = (encodingMatrix e).mulVec v.ofLp := by
  funext y
  simp [encodingIsometry, encodingLinear, Matrix.mulVec, dotProduct, encodingMatrix, ite_mul]

/-- The full matrix intertwining is exactly the Hilbert-space intertwining. -/
theorem represents_intertwines {e : I ↪ J} {P : Matrix J J ℂ} {A : Matrix I I ℂ}
    (h : Represents e P A) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) P).comp (encodingIsometry e).toContinuousLinearMap =
      (encodingIsometry e).toContinuousLinearMap.comp (Matrix.toEuclideanCLM (𝕜 := ℂ) A) := by
  apply ContinuousLinearMap.ext
  intro v
  apply WithLp.ofLp_injective
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) P (encodingIsometry e v)).ofLp =
    (encodingIsometry e (Matrix.toEuclideanCLM (𝕜 := ℂ) A v)).ofLp
  rw [Matrix.ofLp_toEuclideanCLM, encodingIsometry_matrix, encodingIsometry_matrix,
    Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

section Exponential
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Powers preserve an actual rectangular continuous intertwiner. -/
theorem comp_pow_intertwines (A : E →L[ℂ] E) (P : F →L[ℂ] F) (J : E →L[ℂ] F)
    (h : P.comp J = J.comp A) (m : ℕ) : (P ^ m).comp J = J.comp (A ^ m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [pow_succ', pow_succ']
      change P.comp ((P ^ m).comp J) = J.comp (A.comp (A ^ m))
      rw [ih, ← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc]

/-- Exponential intertwining follows from the actual convergent series. -/
theorem exp_intertwines (A : E →L[ℂ] E) (P : F →L[ℂ] F) (J : E →L[ℂ] F)
    (h : P.comp J = J.comp A) :
    (NormedSpace.exp P).comp J = J.comp (NormedSpace.exp A) := by
  let L := (ContinuousLinearMap.compL ℂ E F F).flip J
  let R := ContinuousLinearMap.compL ℂ E E F J
  have hL := L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) P)
  have hR := R.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) A)
  rw [← congrFun (NormedSpace.exp_eq_tsum ℂ) P] at hL
  rw [← congrFun (NormedSpace.exp_eq_tsum ℂ) A] at hR
  change L (NormedSpace.exp P) = R (NormedSpace.exp A)
  rw [hL, hR]
  apply tsum_congr
  intro m
  change (((m.factorial : ℂ)⁻¹ • P ^ m).comp J) =
    J.comp ((m.factorial : ℂ)⁻¹ • A ^ m)
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    comp_pow_intertwines A P J h]

end Exponential

theorem represented_flow {e : I ↪ J} {P : Matrix J J ℂ} {A : Matrix I I ℂ}
    (h : Represents e P A) (t : ℝ) :
    (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℂ) P)).comp
        (encodingIsometry e).toContinuousLinearMap =
      (encodingIsometry e).toContinuousLinearMap.comp
        (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℂ) A)) := by
  apply exp_intertwines
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, represents_intertwines h]

/-- At the specified complete auxiliary endpoint, the entire data-output
error has no dimension factor and retains this block's one common phase.
This includes out-of-code data but makes no claim about other auxiliary
outputs of the full circuit. -/
theorem encoded_endpoint_error {G : GateLibrary} {n : ℕ} (e : I ↪ Bits n)
    (u : NativeBlock G n) (P : QubitMatrix n) (A : Matrix I I ℂ)
    (h : Represents e P A) (t ε : ℝ)
    (hu : u.Approximates (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℂ) P)) ε) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ v : Hilbert I,
      ‖u.operator (encodingIsometry e v) -
        ζ • encodingIsometry e (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℂ) A) v)‖ ≤
          ε * ‖v‖ := by
  obtain ⟨ζ, hζ, he⟩ := hu
  refine ⟨ζ, hζ, ?_⟩
  intro v
  have hv := congrArg (fun X : Hilbert I →L[ℂ] Hilbert (Bits n) => X v) (represented_flow h t)
  change NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℂ) P) (encodingIsometry e v) =
    encodingIsometry e (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℂ) A) v) at hv
  rw [← hv]
  change ‖(u.operator - ζ • NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℂ) P))
    (encodingIsometry e v)‖ ≤ _
  exact ((u.operator - ζ • NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℂ) P)).le_opNorm _).trans
    (by rw [(encodingIsometry e).norm_map]; exact mul_le_mul_of_nonneg_right he (norm_nonneg v))

end
end AdditiveDichotomyRebuild.EncodedInvariantFlow
