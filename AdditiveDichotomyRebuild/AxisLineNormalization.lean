import AdditiveDichotomyRebuild.OneAxisNormalizerMonomial

/-!
# A common axis from a one-dimensional space of unary observables

Normalizing a nonzero traceless Hermitian generator gives a Pauli axis.
If each gate preserves the span of the single-site copies of this line
under conjugation, the eigenbasis of the axis is a common monomial frame.
The conclusion concerns existence and imposes no algebraicity or
computability condition on the frame.
-/

namespace AdditiveDichotomyRebuild.AxisLineNormalization

open GateSemantics
open OneSitePauliAlgebra hiding UnaryMatrix
open LocalPauliLineClassification
open GlobalCommonDiagonal OneAxisNormalizerMonomial

noncomputable section

theorem real_smul_unary_eq (c : ℝ) (P : UnaryMatrix) : c • P = (c : ℂ) • P := by
  ext i j
  rfl

/-- A nonzero traceless Hermitian matrix is a nonzero real multiple of an
actual Hermitian Pauli axis, with the normalizing scalar constructed. -/
theorem exists_normalized_axis {P : UnaryMatrix}
    (hH : Hermitian P) (ht : Matrix.trace P = 0) (hP : P ≠ 0) :
    ∃ Q : UnaryMatrix, IsUnaryAxis Q ∧ ∃ c : ℝ, c ≠ 0 ∧ P = c • Q := by
  have hp := (hermitian_trace_zero_iff hH).mp ht
  have hv : vectorPart P ≠ zeroCoordinates := by
    intro hz
    apply hP
    rw [hp, hz]
    exact matrix_zero
  let v := normalizedCoordinates (vectorPart P)
  have hunit : normSq v = 1 := normSq_normalized hv
  let c := Real.sqrt (normSq (vectorPart P))
  have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hv))
  refine ⟨axis v, (isUnaryAxis_iff _).mpr ⟨v, hunit, rfl⟩, c, hc, ?_⟩
  calc
    P = axis (vectorPart P) := hp
    _ = axis (scale c v) := by rw [recover_from_normalized hv]
    _ = c • axis v := by rw [axis_scale, real_smul_unary_eq]

/-- The generator is chosen from the actual one-dimensional submodule. -/
theorem exists_axis_spanning_line (L : Submodule ℝ UnaryMatrix)
    (hd : Module.finrank ℝ L = 1)
    (hH : ∀ P ∈ L, Hermitian P) (ht : ∀ P ∈ L, Matrix.trace P = 0) :
    ∃ Q : UnaryMatrix, IsUnaryAxis Q ∧ L = Submodule.span ℝ ({Q} : Set UnaryMatrix) := by
  classical
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := L)).mp
    (show 0 < Module.finrank ℝ L by rw [hd]; decide)
  have hp : (v : UnaryMatrix) ≠ 0 := by
    intro h
    apply hv
    exact Subtype.ext h
  obtain ⟨Q, hQ, c, hc, hvc⟩ := exists_normalized_axis (hH v v.property)
    (ht v v.property) hp
  have hQL : Q ∈ L := by
    have h := L.smul_mem c⁻¹ v.property
    rw [hvc, smul_smul, inv_mul_cancel₀ hc, one_smul] at h
    exact h
  refine ⟨Q, hQ, le_antisymm ?_ ?_⟩
  · intro M hM
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hd hv (⟨M, hM⟩ : L)
    have he : a • (v : UnaryMatrix) = M := congrArg Subtype.val ha
    rw [← he, hvc, smul_smul]
    exact (Submodule.span ℝ ({Q} : Set UnaryMatrix)).smul_mem _
      (Submodule.subset_span (by simp))
  · apply Submodule.span_le.mpr
    intro M hM
    have hMQ : M = Q := Set.mem_singleton_iff.mp hM
    subst M
    exact hQL

/-- Actual linear placement of a unary operator at one physical site. -/
def siteLinear {n : ℕ} (i : Fin n) : UnaryMatrix →ₗ[ℝ] QubitMatrix n where
  toFun := siteOperator i
  map_add' A B := by
    classical
    ext x y
    by_cases h : (fun k : PortLocalAxisGeometry.OtherPort i => x k.val) =
        (fun k : PortLocalAxisGeometry.OtherPort i => y k.val)
    · simp only [siteOperator_apply, if_pos h, Matrix.add_apply]
    · simp only [siteOperator_apply, if_neg h, Matrix.add_apply, add_zero]
  map_smul' c A := by
    classical
    ext x y
    change siteOperator i (c • A) x y = c • siteOperator i A x y
    by_cases h : (fun k : PortLocalAxisGeometry.OtherPort i => x k.val) =
        (fun k : PortLocalAxisGeometry.OtherPort i => y k.val)
    · simp only [siteOperator_apply, if_pos h, Matrix.smul_apply]
    · simp only [siteOperator_apply, if_neg h, Matrix.smul_apply, smul_zero]

/-- This is the actual sum of the copies of L at all physical sites. -/
def siteSpace (L : Submodule ℝ UnaryMatrix) (n : ℕ) : Submodule ℝ (QubitMatrix n) :=
  Submodule.span ℝ {M | ∃ i : Fin n, ∃ P ∈ L, M = siteOperator i P}

theorem siteSpace_span_singleton (P : UnaryMatrix) (n : ℕ) :
    siteSpace (Submodule.span ℝ ({P} : Set UnaryMatrix)) n = axisSiteSpan P n := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro M ⟨i, Q, hQ, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hQ
    rw [← hc]
    change siteLinear i (c • P) ∈ axisSiteSpan P n
    rw [map_smul]
    exact (axisSiteSpan P n).smul_mem c (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro M ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, P, Submodule.subset_span (by simp), rfl⟩

/-- The one-dimensional branch with the original real-space input, rather
than a preselected normalized generator. One frame works at all widths. -/
theorem one_dimensional_adjoint_spaces_monomial
    {J : Type*} {arity : J → ℕ} (U : (j : J) → QubitMatrix (arity j))
    (hU : ∀ j, IsUnitary (U j)) (L : Submodule ℝ UnaryMatrix)
    (hd : Module.finrank ℝ L = 1)
    (hH : ∀ P ∈ L, Hermitian P) (ht : ∀ P ∈ L, Matrix.trace P = 0)
    (hn : ∀ j, (siteSpace L (arity j)).map (conjugationLinear (U j)) =
      siteSpace L (arity j)) :
    ∃ V : UnaryFrame, ∀ j, IsMonomialUnitary (inFrame V (U j)) := by
  obtain ⟨Q, hQ, hL⟩ := exists_axis_spanning_line L hd hH ht
  apply family_one_axis_normalizers_monomial U hU hQ
  intro j
  have h := hn j
  rw [hL, siteSpace_span_singleton] at h
  exact h

theorem library_one_dimensional_adjoint_spaces_monomial (G : GateLibrary)
    (L : Submodule ℝ UnaryMatrix) (hd : Module.finrank ℝ L = 1)
    (hH : ∀ P ∈ L, Hermitian P) (ht : ∀ P ∈ L, Matrix.trace P = 0)
    (hn : ∀ g, (siteSpace L (G.arity g)).map (conjugationLinear (G.matrix g)) =
      siteSpace L (G.arity g)) : SatisfiesMonomialCondition G :=
  one_dimensional_adjoint_spaces_monomial G.matrix G.unitary L hd hH ht hn

end

end AdditiveDichotomyRebuild.AxisLineNormalization
