import AdditiveDichotomyRebuild.NativeCompactWordNet

/-! Exact identification of the signed-word closure with the pure native
width subgroup's matrix closure. No physical permutation generators enter. -/
namespace AdditiveDichotomyRebuild.NativeCompactWordNet

open GateSemantics ProjectiveTower PositiveWordSubstitution ProjectiveNearIdentity
open NativeLocalMatrixLog Set
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem evaluateSigned_nativeWidthGroup {G : GateLibrary} {n : ℕ}
    (w : SignedWord G n) :
    ∃ u : AmbientGroup n, u ∈ nativeWidthGroup G n ∧
      evaluateSigned w = (u : QubitMatrix n) := by
  induction w with
  | nil => exact ⟨1, (nativeWidthGroup G n).one_mem, rfl⟩
  | cons a w ih =>
      obtain ⟨u,hu,he⟩ := ih
      rcases a with ⟨a,inv⟩
      cases inv
      · refine ⟨u * nativeGateUnit a,
          (nativeWidthGroup G n).mul_mem hu (nativeGateUnit_mem_nativeWidthGroup a), ?_⟩
        simp only [evaluateSigned, SignedApplication.matrix, Bool.false_eq_true,
          ↓reduceIte, he, Units.val_mul, nativeGateUnit_val]
      · refine ⟨u * (nativeGateUnit a)⁻¹,
          (nativeWidthGroup G n).mul_mem hu
            ((nativeWidthGroup G n).inv_mem (nativeGateUnit_mem_nativeWidthGroup a)), ?_⟩
        simp only [evaluateSigned, SignedApplication.matrix, ↓reduceIte,
          he, Units.val_mul, matrixUnit_inv_eq_conjTranspose (nativeGateUnit a) a.isUnitary,
          nativeGateUnit_val]

/-- The actual word matrices are exactly the pure-native subgroup matrices,
before either side is topologically closed. -/
theorem signed_word_range_eq_nativeWidthGroup_matrix_range (G : GateLibrary) (n : ℕ) :
    Set.range (evaluateSigned (G := G) (n := n)) =
      Set.range (fun u : nativeWidthGroup G n => (u.val : QubitMatrix n)) := by
  ext U
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨u,hu,he⟩ := evaluateSigned_nativeWidthGroup w
    exact ⟨⟨u,hu⟩,he.symm⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨w,hw⟩ := nativeWidthGroup_exists_signedWord u.property
    exact ⟨w,hw⟩

theorem nativeClosure_eq_nativeWidthGroup_matrix_closure (G : GateLibrary) (n : ℕ) :
    nativeClosure G n =
      closure (Set.range (fun u : nativeWidthGroup G n => (u.val : QubitMatrix n))) := by
  rw [nativeClosure, signed_word_range_eq_nativeWidthGroup_matrix_range]

/-- The same bounded actual-word endpoint accepts the subgroup-matrix
closure directly, while keeping exactly the same finite word net. -/
theorem exists_bounded_signed_word_of_nativeWidthGroup_closure
    (G : GateLibrary) (n : ℕ) (ε : ℝ) (hε : 0 < ε) {U : QubitMatrix n}
    (hU : U ∈ closure (Set.range (fun u : nativeWidthGroup G n =>
      (u.val : QubitMatrix n)))) :
    ∃ w : SignedWord G n, w.length ≤ wordNetLength G n ε hε ∧
      operatorNorm (U - evaluateSigned w) < ε := by
  apply exists_bounded_signed_word G n ε hε
  rwa [nativeClosure_eq_nativeWidthGroup_matrix_closure]

end
end AdditiveDichotomyRebuild.NativeCompactWordNet
