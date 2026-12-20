import AdditiveDichotomyRebuild.AdmissibleLieClosure
import AdditiveDichotomyRebuild.NativeFreshAncillaComposition

/-!
# Positive-native replacement inside literal clean endpoint blocks

The only input approximation is a signed native circuit's complete endpoint.
Checked positive-word substitution replaces all formal adjoints at their
native arities. The output is an actual positive `NativeBlock`, with the same
auxiliary count and endpoint strings, unchanged common comparison phase,
and explicit polynomial length. The endpoint error never gains a dimension
factor or a success-amplitude divisor. Certified search/runtime is separate.
-/
namespace AdditiveDichotomyRebuild.PositiveNativeCleanApproximation

open GateSemantics WeakCompressionBounds PositiveWordSubstitution
  NativeFreshAncillaComposition
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The usual bit split is an actual star-algebra equivalence. -/
def splitStarAlgEquiv (n m : ℕ) :
    QubitMatrix (n + m) ≃⋆ₐ[ℂ] Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ (bitsEquiv n m) with
    map_smul' c U := by ext y x; rfl
    map_star' U := (Matrix.conjTranspose_reindex (bitsEquiv n m) (bitsEquiv n m) U).symm }

/-- Full operator errors are exactly unchanged by contiguous wire grouping. -/
theorem splitMatrix_operator_norm {n m : ℕ} (U : QubitMatrix (n + m)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (splitMatrix U)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ := by
  change ‖splitStarAlgEquiv n m U‖ = ‖U‖
  exact StarAlgEquiv.norm_map (splitStarAlgEquiv n m) U

/-- Endpoints remain 1-Lipschitz for the full operator norm, with different
specified auxiliary input and output strings allowed. -/
theorem split_endpoint_error {n m : ℕ} (U V : QubitMatrix (n + m)) (a b : Bits m) :
    ‖AdmissibleLieClosure.endpoint (splitMatrix U) a b -
      AdmissibleLieClosure.endpoint (splitMatrix V) a b‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U - V)‖ := by
  have he : AdmissibleLieClosure.endpoint (splitMatrix U) a b -
      AdmissibleLieClosure.endpoint (splitMatrix V) a b =
      AdmissibleLieClosure.endpoint (splitMatrix (U - V)) a b := by
    simp only [AdmissibleLieClosure.endpoint_eq_matrix, ← map_sub]
    rfl
  rw [he, ← splitMatrix_operator_norm (n := n) (m := m) (U - V)]
  exact AdmissibleLieClosure.endpoint_norm_le _ a b

/-- The existing native block has exactly the literal endpoint used in
clean-flow estimates. -/
theorem native_operator_eq_endpoint {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) :
    u.operator = AdmissibleLieClosure.endpoint (splitMatrix (evaluate u.circuit)) u.input u.output := by
  rw [AdmissibleLieClosure.endpoint_eq_matrix]
  rfl

/-- Formal inverses occur only in the input. The output stores an actual
positive native word on exactly the original wires, with a full endpoint
error that includes the original arbitrary comparison phase unchanged. -/
theorem exists_positive_clean_block (G : GateLibrary) {n m : ℕ}
    (w : SignedWord G (n + m)) (a b : Bits m) (V : Operator (Bits n))
    (ζ : ℂ) (_hζ : ‖ζ‖ = 1) (ε : ℝ)
    (hw : ‖AdmissibleLieClosure.endpoint (splitMatrix (evaluateSigned w)) a b - ζ • V‖ ≤ ε)
    (r : ℕ) (hr : 0 < r) :
    ∃ u : NativeBlock G n,
      u.auxiliary = m ∧
      u.length ≤ w.length * libraryConstant G *
        (((w.length + 1) * r) ^ libraryDegree G) ∧
      ‖u.operator - ζ • V‖ < ε + (1 / (r : ℝ)) / 2 := by
  obtain ⟨c, hlen, _, herr⟩ := exists_positive_circuit G w r hr
  let u : NativeBlock G n := ⟨m, c, a, b⟩
  refine ⟨u, rfl, hlen, ?_⟩
  rw [native_operator_eq_endpoint]
  have he := (split_endpoint_error (evaluate c) (evaluateSigned w) a b).trans_lt herr
  have ht := norm_add_le
    (AdmissibleLieClosure.endpoint (splitMatrix (evaluate c)) a b -
      AdmissibleLieClosure.endpoint (splitMatrix (evaluateSigned w)) a b)
    (AdmissibleLieClosure.endpoint (splitMatrix (evaluateSigned w)) a b - ζ • V)
  simp only [sub_add_sub_cancel] at ht
  exact ht.trans_lt (by linarith)

/-- Allocate a half-budget to signed synthesis and a half-budget to actual
positive replacement, keeping the same complete auxiliary labels. -/
theorem exists_positive_clean_block_allocated (G : GateLibrary) {n m : ℕ}
    (w : SignedWord G (n + m)) (a b : Bits m) (V : Operator (Bits n))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (k : ℕ) (hk : 0 < k)
    (hw : ‖AdmissibleLieClosure.endpoint (splitMatrix (evaluateSigned w)) a b - ζ • V‖ ≤
      (1 / (k : ℝ)) / 2) :
    ∃ u : NativeBlock G n,
      u.auxiliary = m ∧
      u.length ≤ w.length * libraryConstant G *
        (((w.length + 1) * k) ^ libraryDegree G) ∧
      ‖u.operator - ζ • V‖ < 1 / (k : ℝ) := by
  obtain ⟨u, ha, hl, he⟩ := exists_positive_clean_block G w a b V ζ hζ _ hw k hk
  exact ⟨u, ha, hl, by linarith⟩

end
end AdditiveDichotomyRebuild.PositiveNativeCleanApproximation
