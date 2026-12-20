import AdditiveDichotomyRebuild.PerfectNativeWordApproximationStep
import AdditiveDichotomyRebuild.NativeRestrictedWordNet
import AdditiveDichotomyRebuild.CommutatorRefinementSchedule

/-! Polynomial inverse-accuracy approximation by actual signed native words
inside a closed unitary matrix subgroup with perfect actual flow Lie algebra.
The finite starting net, local chart, correction factors and refinement gain
are all supplied by the proved constructions, not by approximation oracles. -/
namespace AdditiveDichotomyRebuild.PerfectNativeWordApproximation
open GateSemantics PositiveWordSubstitution PositiveInvariantLieDecomposition
  ClosedMatrixFlowLie NativeRestrictedWordNet CommutatorRefinementSchedule
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LieRing.ofAssociativeRing
variable {G : GateLibrary} {n : ℕ}
local notation "Mat" => QubitMatrix n

/-- The actual recursive signed-word construction has a uniform dyadic error
schedule and the constant-factor word-length recurrence. -/
theorem exists_dyadic_word_approximation (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (hperfect : derived (matrixFlowLieSubalgebra H hclosed) = ⊤)
    (hdense : (H : Set Mat) ⊆ closure (restrictedValues G n H)) :
    ∃ (L F : ℕ) (ρ : ℝ), 0 < L ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ j : ℕ, ApproxOn G H (dyadicError ρ j) (L * F ^ j) := by
  obtain ⟨F, D, r, hD, hr, hstep⟩ := exists_refinement_data (G := G) H hclosed hunitary hstar hperfect
  obtain ⟨s, hs, hs1, hsmall⟩ := exists_initial_radius D hD
  let ρ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have hρr : ρ ≤ r := min_le_left _ _
  have hρs : ρ ≤ s := min_le_right _ _
  have hρ1 : ρ ≤ 1 := hρs.trans hs1
  have hsmallρ : D * Real.sqrt ρ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hρs) hD).trans hsmall
  obtain ⟨N, hnet⟩ := exists_uniform_restricted_word G n H hclosed hunitary hdense ρ hρ
  let L := N + 1
  have hbase : ApproxOn G H ρ L := by
    intro U hU
    obtain ⟨w, hwH, hwerr, hwlen⟩ := hnet U hU
    exact ⟨w, hwH, hwerr.le, hwlen.trans (Nat.le_succ N)⟩
  refine ⟨L, F, ρ, Nat.succ_pos N, hρ, hρ1, ?_⟩
  intro j
  induction j with
  | zero => simpa only [dyadicError_zero, pow_zero, mul_one] using hbase
  | succ j ih =>
    have hnonneg := dyadicError_nonneg hρ.le j
    have hleρ := dyadicError_le_initial hρ.le j
    have he := hstep (dyadicError ρ j) (L * F ^ j) hnonneg (hleρ.trans hρr) ih
    apply he.mono
    · rw [dyadicError_succ]
      exact correction_gain hD hnonneg hleρ hsmallρ
    · exact le_of_eq (by ring)

/-- Polynomial inverse-accuracy word approximation in the original signed
native syntax. Chosen words themselves lie in the given subgroup, so the
statement applies to a proper subgroup using only its restricted native-word
density. No encoded or bit-time compiler is claimed. -/
theorem exists_polynomial_signed_word_approximation (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (hperfect : derived (matrixFlowLieSubalgebra H hclosed) = ⊤)
    (hdense : (H : Set Mat) ⊆ closure (restrictedValues G n H)) :
    ∃ C d : ℕ, 0 < C ∧ ∀ U ∈ H, ∀ k : ℕ, ∃ w : SignedWord G n,
      evaluateSigned w ∈ H ∧ ‖evaluateSigned w - U‖ ≤ 1 / (k + 1 : ℝ) ∧
      w.length ≤ C * (k + 1) ^ d := by
  obtain ⟨L, F, ρ, hL, hρ, hρ1, happrox⟩ :=
    exists_dyadic_word_approximation (G := G) H hclosed hunitary hstar hperfect hdense
  refine ⟨L * 2 ^ F, F, Nat.mul_pos hL (by positivity), ?_⟩
  intro U hU k
  obtain ⟨w, hwH, hwerr, hwlen⟩ := happrox (refinementDepth k) U hU
  refine ⟨w, hwH, hwerr.trans (dyadicError_at_depth hρ.le hρ1 k), ?_⟩
  calc
    w.length ≤ L * F ^ refinementDepth k := hwlen
    _ ≤ L * (2 * (k + 1)) ^ F := Nat.mul_le_mul_left L (multiplicative_power_at_depth F k)
    _ = (L * 2 ^ F) * (k + 1) ^ F := by rw [mul_pow]; ring

/-- A simultaneous mathematical word family, with one fixed polynomial bound
for the entire subgroup and every requested inverse accuracy. -/
theorem exists_polynomial_signed_word_family (H : Submonoid Mat)
    (hclosed : IsClosed (H : Set Mat)) (hunitary : (H : Set Mat) ⊆ unitary Mat)
    (hstar : ∀ U ∈ H, Uᴴ ∈ H)
    (hperfect : derived (matrixFlowLieSubalgebra H hclosed) = ⊤)
    (hdense : (H : Set Mat) ⊆ closure (restrictedValues G n H)) :
    ∃ (C d : ℕ) (w : H → ℕ → SignedWord G n), 0 < C ∧
      ∀ (U : H) (k : ℕ), evaluateSigned (w U k) ∈ H ∧
        ‖evaluateSigned (w U k) - U.val‖ ≤ 1 / (k + 1 : ℝ) ∧
        (w U k).length ≤ C * (k + 1) ^ d := by
  obtain ⟨C, d, hC, hw⟩ :=
    exists_polynomial_signed_word_approximation (G := G) H hclosed hunitary hstar hperfect hdense
  choose w hwH hwerr hwlen using fun (U : H) k => hw U.val U.property k
  exact ⟨C, d, w, hC, fun U k => ⟨hwH U k, hwerr U k, hwlen U k⟩⟩

end
end AdditiveDichotomyRebuild.PerfectNativeWordApproximation
