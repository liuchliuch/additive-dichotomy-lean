import AdditiveDichotomyRebuild.PositiveNativeInverseSearchError
import AdditiveDichotomyRebuild.BinaryNativeFiniteWordNetMetric

/-! A hit in the finite numerical search certified against the original
gate, with termination supplied by the proved native inverse recurrence. -/
namespace AdditiveDichotomyRebuild.PositiveNativeInverseSearch
open GateSemantics ComputationalBitModel BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog
open NativeLocalMatrixLog NativeInversePlacement PositiveNativeInverseApproximation
open BinaryNativeFiniteWordNet (matrixL1Data_operatorNorm_le matrixL1Data_div_le_operatorNorm)
open BinaryNaturalPower (pack)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (G : GateLibrary) (g : Fin G.size)

def scoreValue (r q : ℕ) : ℝ :=
  (trialScore G g r q : ℝ) / (2:ℝ)^(trialPrecision (nativeDimension G g) r q + 2)

theorem accept_scoreValue (r q : Binary) (hr : 0 < r.length) :
    accept G g (pack r q) = true ↔ scoreValue G g r.length q.length ≤ 1 / (4*(r.length:ℝ)) := by
  rw [accept_query, scoreValue, div_le_div_iff₀ (by positivity) (by positivity)]
  let b := trialPrecision (nativeDimension G g) r.length q.length + 2
  let s := trialScore G g r.length q.length
  change 4*r.length*s ≤ 2^b ↔ (s:ℝ)*(4*(r.length:ℝ)) ≤ 1*(2:ℝ)^b
  rw [one_mul, mul_comm (s:ℝ)]
  constructor <;> intro h <;> exact_mod_cast h

theorem scoreDistance (r q : ℕ) (hr : 0 < r) :
    let U := target G g
    let τ := 1 / ((scale (nativeDimension G g) * r : ℕ):ℝ)
    ‖U^q - star U‖ ≤ scoreValue G g r q + τ ∧
    scoreValue G g r q ≤ 2*(nativeDimension G g:ℝ)^2 * (‖U^q - star U‖ + τ) := by
  let b := trialPrecision (nativeDimension G g) r q
  let A := gateData G g b
  let U := target G g
  let X := matrixValue (powerData A (b+2) q) (b+2)
  let Y := matrixValue (adjointData A) (b+2)
  let τ := 1 / ((scale (nativeDimension G g) * r : ℕ):ℝ)
  have he : ‖(X-Y) - (U^q-star U)‖ ≤ τ := trialPerturbation_le G g r q hr
  have hlo := matrixL1Data_operatorNorm_le (powerData A (b+2) q) (adjointData A) (b+2)
  have hhi := matrixL1Data_div_le_operatorNorm (powerData A (b+2) q) (adjointData A) (b+2)
  rw [operatorNorm_eq] at hlo hhi
  change ‖X-Y‖ ≤ scoreValue G g r q at hlo
  change scoreValue G g r q ≤ 2*(nativeDimension G g:ℝ)^2 * ‖X-Y‖ at hhi
  refine ⟨?_, hhi.trans ?_⟩
  · have h := norm_sub_le_norm_sub_add_norm_sub (U^q-star U) (X-Y) 0
    rw [sub_zero, sub_zero, norm_sub_rev (U^q-star U)] at h
    linarith
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := norm_sub_le_norm_sub_add_norm_sub (X-Y) (U^q-star U) 0
    simp only [sub_zero] at h
    linarith

theorem nativeDistance (q : ℕ) :
    ‖target G g ^ q - star (target G g)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits (G.arity g))
        ((G.matrix g) ^ q - (G.matrix g).conjTranspose)‖ := by
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  let e := indexEquiv (Bits (G.arity g))
  let U := G.matrix g
  change ‖(e U)^q - star (e U)‖ = ‖U^q - star U‖
  rw [← map_pow e U q, ← map_star e U, ← map_sub e]
  exact StarAlgEquiv.norm_map e _

theorem inverseClock_correct (clock : Binary) (hr : 0 < clock.length) :
    let q := (inverseClock G g clock).length
    0 < q ∧ q ≤ (boundClock G g clock).length ∧
      ∀ (n : ℕ) (p : Placement (G.arity g) n),
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
            (evaluate (List.replicate q (⟨g,p⟩ : GateApplication G n)) -
              (place p (G.matrix g)).conjTranspose)‖ ≤ 1 / (clock.length:ℝ) := by
  let r := clock.length
  let d := nativeDimension G g
  let s := scale d * r
  have hs : 0 < s := by dsimp [s, scale]; positivity
  have hsreal : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hrreal : (0:ℝ) < (r:ℝ) := by exact_mod_cast hr
  have hε : (0:ℝ) < 1 / (s:ℝ) := by positivity
  obtain ⟨q, hq, hqb, hqerror⟩ := exists_positive_power_inverse
    (G.matrix g) (Unitary.mem_iff.mpr (G.unitary g)) hε
  have hq_bound : q ≤ (boundClock G g clock).length := by
    rw [boundClock_length]
    exact hqb.le.trans (inverseLengthBound_reciprocal_le s hs)
  have hτ : 1 / (s:ℝ) ≤ 1 / (2*(r:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast [s, scale]
    nlinarith only [mul_nonneg (sq_nonneg (d:ℝ)) hrreal.le]
  have hscaled : 2*(d:ℝ)^2 * (1 / (s:ℝ) / 2 + 1 / (s:ℝ)) ≤ 1 / (4*(r:ℝ)) := by
    have hscale : (s:ℝ) = 32*((d:ℝ)^2+1)*(r:ℝ) := by push_cast [s, scale]; ring
    rw [hscale]
    field_simp
    nlinarith only [sq_nonneg (d:ℝ)]
  have hsearch : ∃ q : ℕ, 0 < q ∧ q ≤ (boundClock G g clock).length ∧
      accept G g (pack clock (List.replicate q true)) = true := by
    refine ⟨q,hq,hq_bound,?_⟩
    apply (accept_scoreValue G g _ _ hr).2
    rw [List.length_replicate]
    apply (scoreDistance G g r q hr).2.trans
    rw [nativeDistance]
    exact (mul_le_mul_of_nonneg_left (add_le_add hqerror.le (le_refl (1/(s:ℝ))))
      (show 0 ≤ 2*(d:ℝ)^2 by positivity)).trans hscaled
  obtain ⟨hqpos, hqupper, haccept⟩ :=
    BinaryUnaryBoundedSearch.output_correct (accept G g) clock (boundClock G g clock) hsearch
  refine ⟨hqpos, hqupper, ?_⟩
  intro n p
  let Q := (inverseClock G g clock).length
  have hscore : scoreValue G g r Q ≤ 1 / (4*(r:ℝ)) :=
    (accept_scoreValue G g clock (inverseClock G g clock) hr).1 haccept
  have hh := (scoreDistance G g r Q hr).1
  rw [nativeDistance] at hh
  rw [evaluate_replicate, GateApplication.matrix, norm_inverse_error_place]
  apply hh.trans
  apply (add_le_add hscore hτ).trans
  have h : 1 / (4 * (r:ℝ)) + 1 / (2 * (r:ℝ)) = (3/4) * (1/(r:ℝ)) := by ring
  rw [h]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

end
end AdditiveDichotomyRebuild.PositiveNativeInverseSearch
