import AdditiveDichotomyRebuild.BinaryAlgebraicUnaryUpdateCore
import AdditiveDichotomyRebuild.ProductStateCircuitPropagation

/-! Euclidean error propagation for the actual algebraic unary updates.
Every output wire reads an old input wire. Relabeling by an ordered port
permutation preserves the uniform error bound and introduces no arity factor. -/
namespace AdditiveDichotomyRebuild.ProductSimulationError

open GateSemantics BinaryUnaryFixedPrecisionUpdate BinaryAlgebraicUnaryUpdate
open ProductStateCircuitPropagation
noncomputable section
set_option maxHeartbeats 1000000

def UniformError {ι E : Type*} [SeminormedAddCommGroup E] (v u : ι → E) (ε : ℝ) : Prop :=
  ∀ i, ‖v i - u i‖ ≤ ε

theorem uniformError_reindex {ι κ E : Type*} [SeminormedAddCommGroup E]
    {v u : ι → E} {ε : ℝ} (h : UniformError v u ε) (p : κ → ι) :
    UniformError (v ∘ p) (u ∘ p) ε := fun j => h (p j)

theorem uniformError_permutation {ι E : Type*} [SeminormedAddCommGroup E]
    (v u : ι → E) (ε : ℝ) (p : Equiv.Perm ι) :
    UniformError (v ∘ p) (u ∘ p) ε ↔ UniformError v u ε := by
  constructor
  · intro h j
    simpa only [Function.comp_apply, p.apply_symm_apply] using h (p.symm j)
  · intro h
    exact uniformError_reindex h p

theorem norm_le_one_add_error {E : Type*} [SeminormedAddCommGroup E]
    (v u : E) {ε : ℝ} (hu : ‖u‖ ≤ 1) (he : ‖v - u‖ ≤ ε) : ‖v‖ ≤ 1 + ε := by
  have h := norm_add_le (v-u) u
  simp only [sub_add_cancel] at h
  linarith

/-- A general recurrence for simultaneous old-array updates. The source
map may vary at every time and wire; in particular native port permutations
and unchanged off-wires are covered without changing the bound. -/
theorem recurrence_error {ι E : Type*} [SeminormedAddCommGroup E]
    (u v : ℕ → ι → E) (source : ℕ → ι → ι) (δ : ℝ) (T : ℕ)
    (hδ : 0 ≤ δ) (hbudget : 12 * (T : ℝ) * δ ≤ 1)
    (hnorm : ∀ t ≤ T, ∀ j, ‖u t j‖ ≤ 1)
    (hstart : ∀ j, v 0 j = u 0 j)
    (hstep : ∀ t < T, ∀ j,
      ‖v (t+1) j - u (t+1) j‖ ≤
        ‖v t (source t j) - u t (source t j)‖ +
          (4 * δ) * (‖v t (source t j)‖ + 1)) :
    ∀ t ≤ T, ∀ j, ‖v t j - u t j‖ ≤ 12 * (t : ℝ) * δ ∧
      ‖v t j‖ ≤ 1 + 12 * (t : ℝ) * δ ∧ ‖v t j‖ ≤ 2 := by
  intro t ht
  induction t with
  | zero =>
      intro j
      simpa only [hstart j, sub_self, norm_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero] using
        (show (0 : ℝ) ≤ 0 ∧ ‖u 0 j‖ ≤ 1 ∧ ‖u 0 j‖ ≤ 2 from
          ⟨le_rfl, hnorm 0 (by omega) j, (hnorm 0 (by omega) j).trans (by norm_num)⟩)
  | succ t ih =>
      have iht := ih (by omega)
      intro j
      have hs := hstep t (by omega) j
      have hi := iht (source t j)
      have he : ‖v (t+1) j - u (t+1) j‖ ≤ 12 * ((t+1 : ℕ) : ℝ) * δ := by
        have hm := mul_le_mul_of_nonneg_left (show ‖v t (source t j)‖ + 1 ≤ 3 by linarith [hi.2.2])
          (show 0 ≤ 4 * δ by positivity)
        push_cast
        nlinarith [hi.1]
      have hn := norm_le_one_add_error (v (t+1) j) (u (t+1) j)
        (hnorm (t+1) ht j) he
      have hsmall : 12 * ((t+1 : ℕ) : ℝ) * δ ≤ 1 := by
        have ht' : ((t+1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
        nlinarith
      exact ⟨he, hn, by linarith⟩

def unaryHilbert (u : UnaryState) : EuclideanSpace ℂ Bit := WithLp.toLp 2 u

theorem unaryHilbert_norm (u : UnaryState) (hu : UnaryNormalized u) : ‖unaryHilbert u‖ = 1 := by
  have hs := EuclideanSpace.norm_sq_eq (unaryHilbert u)
  change ‖unaryHilbert u‖ ^ 2 = ∑ b : Bit, ‖u b‖ ^ 2 at hs
  rw [hu] at hs
  nlinarith [norm_nonneg (unaryHilbert u)]

theorem frame_action_norm (V : UnaryFrame) (u : EuclideanSpace ℂ Bit) :
    ‖Matrix.toEuclideanLin V.matrix u‖ = ‖u‖ := by
  have hs : ‖Matrix.toEuclideanLin V.matrix u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact LocalAdjointProductRigidity.unitary_mulVec_norm_sq V.unitary u.ofLp
  nlinarith [norm_nonneg (Matrix.toEuclideanLin V.matrix u), norm_nonneg u]

theorem frame_action_sub_norm (V : UnaryFrame) (u v : EuclideanSpace ℂ Bit) :
    ‖Matrix.toEuclideanLin V.matrix u - Matrix.toEuclideanLin V.matrix v‖ = ‖u-v‖ := by
  rw [← map_sub, frame_action_norm]

/-- The comparison bound for the literal finite-precision update of a
fixed algebraic unary frame, against an arbitrary exact input vector. -/
theorem updatedNumerators_comparison (V : UnaryFrame)
    (ha : ∀ b c, IsAlgebraic ℚ (V.matrix b c)) (m : ℕ)
    (v : VectorData) (u : EuclideanSpace ℂ Bit) :
    ‖vectorValue (updatedNumerators V ha m v) (m+2) - Matrix.toEuclideanLin V.matrix u‖ ≤
      ‖vectorValue v (m+2) - u‖ + (4 * delta m) * (‖vectorValue v (m+2)‖ + 1) := by
  have ht : ‖vectorValue (updatedNumerators V ha m v) (m+2) - Matrix.toEuclideanLin V.matrix u‖ ≤
      ‖vectorValue (updatedNumerators V ha m v) (m+2) -
        Matrix.toEuclideanLin V.matrix (vectorValue v (m+2))‖ +
      ‖Matrix.toEuclideanLin V.matrix (vectorValue v (m+2)) - Matrix.toEuclideanLin V.matrix u‖ := by
    simpa only [dist_eq_norm] using dist_triangle
      (vectorValue (updatedNumerators V ha m v) (m+2))
      (Matrix.toEuclideanLin V.matrix (vectorValue v (m+2))) (Matrix.toEuclideanLin V.matrix u)
  rw [frame_action_sub_norm] at ht
  have he := updatedNumerators_error_coarse V ha m v
  linarith

theorem selected_coordinate_error (u v : EuclideanSpace ℂ Bit) (b : Bit) {E : ℝ}
    (he : ‖v-u‖ ≤ E) : ‖v b-u b‖ ≤ E :=
  (PiLp.norm_apply_le (v-u) b).trans he

theorem selected_coordinate_norm (u : EuclideanSpace ℂ Bit) (b : Bit)
    (hu : ‖u‖ ≤ 1) : ‖u b‖ ≤ 1 := (PiLp.norm_apply_le u b).trans hu

end
end AdditiveDichotomyRebuild.ProductSimulationError
