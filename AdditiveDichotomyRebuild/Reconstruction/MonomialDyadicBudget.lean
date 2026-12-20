import AdditiveDichotomyRebuild.Reconstruction.MonomialDyadicDisk
import AdditiveDichotomyRebuild.Reconstruction.MonomialProbabilityPrecision

/-! For `n` factors in the closed unit disk, dyadic coordinate rounding followed
by rescaling bounds the error in the squared modulus of their product by
`8 * n / 2^b`. The denominator bound controls precision. The definition uses
the noncomputable floor of a real number. -/
namespace AdditiveDichotomyReconstruction.MonomialProductPrecision
noncomputable section

def dyadicPairs (b : ℕ) (zs : List ℂ) : List (ℂ × ℂ) :=
  zs.map (fun z => (z, dyadicDisk b z))

theorem dyadicPairs_inUnitDisk (b : ℕ) (zs : List ℂ)
    (hz : ∀ z ∈ zs, ‖z‖ ≤ 1) : InUnitDisk (dyadicPairs b zs) := by
  intro p hp
  obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hp
  exact ⟨hz z hzm, dyadicDisk_norm_le_one b z (hz z hzm)⟩

theorem dyadicPairs_budget (b : ℕ) (zs : List ℂ)
    (hz : ∀ z ∈ zs, ‖z‖ ≤ 1) :
    errorBudget (dyadicPairs b zs) ≤ (zs.length : ℝ) * (4 / dyadicDenom b) := by
  have h := errorBudget_le_length_mul (dyadicPairs b zs) (4 / dyadicDenom b) (by
    intro p hp
    obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hp
    exact dyadicDisk_norm_error b z (hz z hzm))
  simpa [dyadicPairs] using h

theorem dyadicPairs_probability_error (b : ℕ) (zs : List ℂ)
    (hz : ∀ z ∈ zs, ‖z‖ ≤ 1) :
    |‖productLeft (dyadicPairs b zs)‖ ^ 2 -
      ‖productRight (dyadicPairs b zs)‖ ^ 2| ≤
        8 * (zs.length : ℝ) / dyadicDenom b := by
  have h := probability_error (dyadicPairs b zs) (dyadicPairs_inUnitDisk b zs hz)
  have hb := dyadicPairs_budget b zs hz
  calc
    _ ≤ 2 * errorBudget (dyadicPairs b zs) := h
    _ ≤ 2 * ((zs.length : ℝ) * (4 / dyadicDenom b)) := by linarith
    _ = _ := by ring

/-- Includes empty lists. No gate-count division and no runtime claim. -/
theorem dyadicPairs_probability_error_le (b : ℕ) (zs : List ℂ)
    (hz : ∀ z ∈ zs, ‖z‖ ≤ 1) (ε : ℝ)
    (hb : 8 * (zs.length : ℝ) ≤ ε * dyadicDenom b) :
    |‖productLeft (dyadicPairs b zs)‖ ^ 2 -
      ‖productRight (dyadicPairs b zs)‖ ^ 2| ≤ ε := by
  exact (dyadicPairs_probability_error b zs hz).trans
    ((div_le_iff₀ (dyadicDenom_pos b)).2 hb)

end
end AdditiveDichotomyReconstruction.MonomialProductPrecision
