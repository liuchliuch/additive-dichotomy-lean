import AdditiveDichotomyRebuild.GlobalCommonDiagonal
import AdditiveDichotomyRebuild.GenericMonomialSupport

/-!
# Monomiality from a common one-site axis

Suppose each unitary in a family normalizes the real span of the
single-site copies of one fixed Pauli axis. A unary frame diagonalizing
that axis makes the entire family monomial. The normalization hypothesis
is equality of real subspaces under matrix conjugation.
-/

namespace AdditiveDichotomyRebuild.OneAxisNormalizerMonomial

open GateSemantics CommonUnaryFrame GlobalCommonDiagonal
open TensorFrameReflection
open scoped BigOperators

noncomputable section

theorem mul_diagonal_apply {n : ℕ} (U D : QubitMatrix n)
    (hD : IsDiagonal D) (y x : Bits n) :
    (U * D) y x = U y x * D x x := by
  classical
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single x
  · intro z hz hzx
    rw [hD z x hzx, mul_zero]
  · simp

/-- Z signs separate complete computational strings, including the empty one. -/
theorem bits_eq_of_z_signs {n : ℕ} (y z : Bits n)
    (h : ∀ i : Fin n, (if y i = 0 then (1 : ℂ) else -1) =
      (if z i = 0 then (1 : ℂ) else -1)) : y = z := by
  funext i
  have he := h i
  generalize hy : y i = a at he ⊢
  generalize hz : z i = b at he ⊢
  fin_cases a <;> fin_cases b
  all_goals first | rfl | norm_num at he

/-- Actual conjugated Z operators, not an assumed output permutation. -/
theorem monomial_of_conjugated_z_diagonal {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hD : ∀ i : Fin n, IsDiagonal (U.conjTranspose * zPauli i * U)) :
    IsMonomialUnitary U := by
  apply monomial_of_column_unique hU
  intro x y z hy hz
  apply bits_eq_of_z_signs y z
  intro i
  let D := U.conjTranspose * zPauli i * U
  have hcomm : zPauli i * U = U * D := by
    dsimp [D]
    rw [← mul_assoc, ← mul_assoc, hU.2]
    simp
  have hval (w : Bits n) (hw : U w x ≠ 0) :
      (if w i = 0 then (1 : ℂ) else -1) = D x x := by
    have he := congrArg (fun A : QubitMatrix n => A w x) hcomm
    rw [zPauli_mul_apply, mul_diagonal_apply U D (hD i)] at he
    apply mul_right_cancel₀ hw
    simpa only [mul_comm] using he
  exact (hval y hy).trans (hval z hz).symm

/-- All diagonal matrices form an actual real linear subspace. -/
def diagonalSpace (n : ℕ) : Submodule ℝ (QubitMatrix n) where
  carrier := {D | IsDiagonal D}
  zero_mem' := by intro x y hxy; rfl
  add_mem' := by
    intro A B hA hB x y hxy
    simp [hA x y hxy, hB x y hxy]
  smul_mem' := by
    intro c A hA x y hxy
    simp [hA x y hxy]

/-- The real direct sum of a single common axis over physical sites. -/
def axisSiteSpan (P : UnaryMatrix) (n : ℕ) : Submodule ℝ (QubitMatrix n) :=
  Submodule.span ℝ (Set.range (fun i : Fin n => siteOperator i P))

def conjugationLinear {n : ℕ} (U : QubitMatrix n) :
    QubitMatrix n →ₗ[ℝ] QubitMatrix n where
  toFun M := U * M * U.conjTranspose
  map_add' A B := by simp [mul_add, add_mul]
  map_smul' c A := by simp [mul_smul_comm, smul_mul_assoc]

/-- Equality of actual submodule images is precisely the normalizer input. -/
def NormalizesAxisSpan {n : ℕ} (U : QubitMatrix n) (P : UnaryMatrix) : Prop :=
  (axisSiteSpan P n).map (conjugationLinear U) = axisSiteSpan P n

theorem zSiteSpan_le_diagonal (n : ℕ) :
    axisSiteSpan OneSitePauliAlgebra.pauliZ n ≤ diagonalSpace n := by
  apply Submodule.span_le.mpr
  rintro M ⟨i, rfl⟩
  change IsDiagonal (siteOperator i OneSitePauliAlgebra.pauliZ)
  rw [siteOperator_pauliZ]
  intro x y hxy
  simp [zPauli, hxy]

/-- Surjectivity on the span derives the inverse-conjugation membership. -/
theorem inverse_conjugate_site_mem {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) {P : UnaryMatrix} (hn : NormalizesAxisSpan U P)
    (i : Fin n) : U.conjTranspose * siteOperator i P * U ∈ axisSiteSpan P n := by
  have hi : siteOperator i P ∈ axisSiteSpan P n :=
    Submodule.subset_span ⟨i, rfl⟩
  rw [← hn] at hi
  obtain ⟨M, hM, he⟩ := hi
  have hc : U.conjTranspose * siteOperator i P * U = M := by
    rw [← he]
    change U.conjTranspose * (U * M * U.conjTranspose) * U = M
    calc
      U.conjTranspose * (U * M * U.conjTranspose) * U =
          (U.conjTranspose * U) * M * (U.conjTranspose * U) := by
        simp only [mul_assoc]
      _ = M := by rw [hU.1]; simp
  rw [hc]
  exact hM

theorem monomial_of_normalizes_z_span {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hn : NormalizesAxisSpan U OneSitePauliAlgebra.pauliZ) :
    IsMonomialUnitary U := by
  apply monomial_of_conjugated_z_diagonal hU
  intro i
  have hm := inverse_conjugate_site_mem hU hn i
  rw [siteOperator_pauliZ] at hm
  exact zSiteSpan_le_diagonal n hm

/-- The common unary change of frame takes the actual span to diagonal matrices. -/
theorem inFrame_axis_span_diagonal {n : ℕ} (V : UnaryFrame)
    {P : UnaryMatrix} (hVP : unaryConj V P = OneSitePauliAlgebra.pauliZ)
    {M : QubitMatrix n} (hM : M ∈ axisSiteSpan P n) :
    IsDiagonal (inFrame V M) := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
      obtain ⟨i, rfl⟩ := hM
      rw [inFrame_siteOperator, hVP, siteOperator_pauliZ]
      intro x y hxy
      simp [zPauli, hxy]
  | zero => simp [inFrame, IsDiagonal]
  | add M N hM hN ihM ihN =>
      intro x y hxy
      have he : inFrame V (M + N) = inFrame V M + inFrame V N := by
        simp [inFrame, mul_add, add_mul]
      rw [he]
      simp [ihM x y hxy, ihN x y hxy]
  | smul c M hM ihM =>
      intro x y hxy
      have he : inFrame V (c • M) = c • inFrame V M := by
        simp [inFrame, mul_smul_comm, smul_mul_assoc]
      rw [he]
      simp [ihM x y hxy]

theorem inFrame_conjTranspose {n : ℕ} (V : UnaryFrame) (U : QubitMatrix n) :
    inFrame V U.conjTranspose = (inFrame V U).conjTranspose := by
  simp [inFrame, Matrix.conjTranspose_mul, mul_assoc]

/-- A single actual axis gives a single actual unary frame for the whole family. -/
theorem family_one_axis_normalizers_monomial {J : Type*} {arity : J → ℕ}
    (U : (j : J) → QubitMatrix (arity j))
    (hU : ∀ j, IsUnitary (U j)) {P : UnaryMatrix}
    (hP : OneSitePauliAlgebra.IsUnaryAxis P)
    (hn : ∀ j, NormalizesAxisSpan (U j) P) :
    ∃ V : UnaryFrame, ∀ j, IsMonomialUnitary (inFrame V (U j)) := by
  obtain ⟨V, hVP⟩ := exists_axis_frame hP
  refine ⟨V, fun j => monomial_of_conjugated_z_diagonal (inFrame_isUnitary V (hU j)) ?_⟩
  intro i
  have hm := inverse_conjugate_site_mem (hU j) (hn j) i
  have hd := inFrame_axis_span_diagonal V hVP hm
  rw [inFrame_mul, inFrame_mul, inFrame_conjTranspose,
    inFrame_siteOperator, hVP, siteOperator_pauliZ] at hd
  exact hd

theorem library_one_axis_normalizers_monomial (G : GateLibrary)
    {P : UnaryMatrix} (hP : OneSitePauliAlgebra.IsUnaryAxis P)
    (hn : ∀ g, NormalizesAxisSpan (G.matrix g) P) :
    SatisfiesMonomialCondition G :=
  family_one_axis_normalizers_monomial G.matrix G.unitary hP hn

end

end AdditiveDichotomyRebuild.OneAxisNormalizerMonomial
