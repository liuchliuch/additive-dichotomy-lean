import AdditiveDichotomyRebuild.GroupCommutatorBounds

/-! Actual product and commutator limits, derived from the quantitative series
bounds. No limiting product formula is taken as a hypothesis. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixFlowLie

noncomputable section
open Filter WeakCompressionBounds LieProductFormulaBounds GroupCommutatorBounds
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The exact Trotter word with `r` repetitions. -/
def sumWord (X Y : E →L[ℂ] E) (t : ℝ) (r : ℕ) : E →L[ℂ] E :=
  (NormedSpace.exp ((t / r) • X) * NormedSpace.exp ((t / r) • Y)) ^ r

/-- The exact signed commutator word with `r` repetitions. -/
def bracketWord (X Y : E →L[ℂ] E) (t : ℝ) (r : ℕ) : E →L[ℂ] E :=
  signedCommutatorStep X Y t r ^ r

theorem sumWord_tendsto (X Y : E →L[ℂ] E)
    (hX : X ∈ skewAdjoint (E →L[ℂ] E)) (hY : Y ∈ skewAdjoint (E →L[ℂ] E))
    (t : ℝ) : Tendsto (sumWord X Y t) atTop (𝓝 (NormedSpace.exp (t • (X + Y)))) := by
  have hn : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun r : ℕ => 3 * t ^ 2 * (‖X‖ + ‖Y‖) ^ 2 / r)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hd : Tendsto (fun r : ℕ => sumWord X Y t r - NormedSpace.exp (t • (X + Y)))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hn.eventually (eventually_ge_atTop (|t| * (‖X‖ + ‖Y‖)))] with r hr hlarge
    exact repeated_sum_flow_error X Y hX hY t r hr hlarge
  simpa only [sub_add_cancel, zero_add] using
    hd.add (tendsto_const_nhds (x := NormedSpace.exp (t • (X + Y))))

theorem bracketWord_tendsto (X Y : E →L[ℂ] E)
    (hX : X ∈ skewAdjoint (E →L[ℂ] E)) (hY : Y ∈ skewAdjoint (E →L[ℂ] E))
    (t : ℝ) : Tendsto (bracketWord X Y t) atTop
      (𝓝 (NormedSpace.exp (t • (X * Y - Y * X)))) := by
  have hn : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun r : ℕ =>
      14 * |t| * Real.sqrt |t| * (‖X‖ + ‖Y‖) ^ 3 / Real.sqrt r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hn)
  have hd : Tendsto (fun r : ℕ => bracketWord X Y t r -
      NormedSpace.exp (t • (X * Y - Y * X))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hn.eventually (eventually_ge_atTop (4 * |t| * (‖X‖ + ‖Y‖) ^ 2))] with r hr hlarge
    exact repeated_bracket_flow_error X Y hX hY t r hr hlarge
  simpa only [sub_add_cancel, zero_add] using
    hd.add (tendsto_const_nhds (x := NormedSpace.exp (t • (X * Y - Y * X))))

end
end AdditiveDichotomyRebuild.ClosedMatrixFlowLie
