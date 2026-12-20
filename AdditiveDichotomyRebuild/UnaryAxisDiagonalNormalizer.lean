import AdditiveDichotomyRebuild.UnaryAxisTensorAlgebra

/-!
# Forward conjugates of one common unary axis force a monomial frame

The hypothesis concerns individual forward conjugates of the local axis.
It does not assume normalization of the much smaller sum of local unary
spaces. Joint computational Z eigenvalues separate complete strings, so
actual diagonal forward conjugates suffice for monomial support.
-/
namespace AdditiveDichotomyRebuild.UnaryAxisDiagonalNormalizer

open GateSemantics CommonUnaryFrame GlobalCommonDiagonal
open OneSitePauliAlgebra (pauliZ IsUnaryAxis)
open OneAxisNormalizerMonomial TensorFrameReflection UnaryAxisTensorAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Adjoint exchanges the actual unique row and column supports. -/
theorem monomial_conjTranspose {n : ℕ} {U : QubitMatrix n}
    (hU : IsMonomialUnitary U) : IsMonomialUnitary U.conjTranspose := by
  refine ⟨conjTranspose_isUnitary hU.1, ?_, ?_⟩
  · intro y
    simpa only [Matrix.conjTranspose_apply, star_ne_zero] using hU.2.2 y
  · intro x
    simpa only [Matrix.conjTranspose_apply, star_ne_zero] using hU.2.1 x

/-- The forward-conjugation form used in the unary-control argument.
This derives monomiality directly, without an algebra-normalizer premise. -/
theorem monomial_of_forward_z_diagonal {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hD : ∀ i : Fin n, IsDiagonal (U * zPauli i * U.conjTranspose)) :
    IsMonomialUnitary U := by
  have hstar : IsMonomialUnitary U.conjTranspose :=
    monomial_of_conjugated_z_diagonal (conjTranspose_isUnitary hU)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hD)
  simpa only [Matrix.conjTranspose_conjTranspose] using monomial_conjTranspose hstar

/-- One selected eigenframe works for all physical ports of the same gate. -/
theorem monomial_inFrame_of_forward_axis_diagonal {n : ℕ}
    (V : UnaryFrame) {N : UnaryMatrix} (hVN : unaryConj V N = pauliZ)
    {U : QubitMatrix n} (hU : IsUnitary U)
    (hD : ∀ i : Fin n,
      IsDiagonal (inFrame V (U * siteOperator i N * U.conjTranspose))) :
    IsMonomialUnitary (inFrame V U) := by
  apply monomial_of_forward_z_diagonal (inFrame_isUnitary V hU)
  intro i
  have hd := hD i
  rw [inFrame_mul, inFrame_mul, inFrame_conjTranspose,
    inFrame_siteOperator, hVN, siteOperator_pauliZ] at hd
  exact hd

/-- Failure of monomiality exposes a genuine off-diagonal coefficient of
an actual forward-conjugated local axis, with no closure or control oracle. -/
theorem exists_forward_axis_offDiagonal {n : ℕ}
    (V : UnaryFrame) {N : UnaryMatrix} (hVN : unaryConj V N = pauliZ)
    {U : QubitMatrix n} (hU : IsUnitary U)
    (hm : ¬ IsMonomialUnitary (inFrame V U)) :
    ∃ (i : Fin n) (x y : Bits n), x ≠ y ∧
      inFrame V (U * siteOperator i N * U.conjTranspose) x y ≠ 0 := by
  classical
  by_contra h
  apply hm
  apply monomial_inFrame_of_forward_axis_diagonal V hVN hU
  intro i x y hxy
  by_contra hne
  exact h ⟨i, x, y, hxy, hne⟩

/-- A single actual unary eigenframe is retained across arbitrary varying-width
families, including empty families and zero-arity gates. -/
theorem family_forward_axis_diagonal_monomial {J : Type*} {arity : J → ℕ}
    (U : (j : J) → QubitMatrix (arity j)) (hU : ∀ j, IsUnitary (U j))
    (V : UnaryFrame) {N : UnaryMatrix} (hVN : unaryConj V N = pauliZ)
    (hD : ∀ j (i : Fin (arity j)),
      IsDiagonal (inFrame V (U j * siteOperator i N * (U j).conjTranspose))) :
    ∀ j, IsMonomialUnitary (inFrame V (U j)) :=
  fun j => monomial_inFrame_of_forward_axis_diagonal V hVN (hU j) (hD j)

/-- Outside the common monomial class, every proposed common axis frame has
an actual native gate and local site witnessing an off-diagonal conjugate. -/
theorem native_forward_axis_offDiagonal (G : GateLibrary)
    (hm : ¬ SatisfiesMonomialCondition G)
    (V : UnaryFrame) {N : UnaryMatrix} (hVN : unaryConj V N = pauliZ) :
    ∃ (g : Fin G.size) (i : Fin (G.arity g)) (x y : Bits (G.arity g)), x ≠ y ∧
      inFrame V (G.matrix g * siteOperator i N * (G.matrix g).conjTranspose) x y ≠ 0 := by
  classical
  have hgate : ∃ g, ¬ IsMonomialUnitary (inFrame V (G.matrix g)) := by
    by_contra h
    push_neg at h
    exact hm ⟨V, h⟩
  obtain ⟨g, hg⟩ := hgate
  obtain ⟨i, x, y, hxy, hne⟩ := exists_forward_axis_offDiagonal V hVN (G.unitary g) hg
  exact ⟨g, i, x, y, hxy, hne⟩

/-- Membership of each forward local-axis conjugate in the full tensor
algebra suffices. No normalization of the smaller local-axis sum is required. -/
theorem monomial_inFrame_of_forward_axisTensorAlgebra {n : ℕ}
    (V : UnaryFrame) {N : UnaryMatrix} (hVN : unaryConj V N = pauliZ)
    {U : QubitMatrix n} (hU : IsUnitary U)
    (hA : ∀ i : Fin n,
      U * siteOperator i N * U.conjTranspose ∈ axisTensorAlgebra N n) :
    IsMonomialUnitary (inFrame V U) :=
  monomial_inFrame_of_forward_axis_diagonal V hVN hU
    (fun i => inFrame_axisTensorAlgebra_diagonal V hVN (hA i))

/-- The common eigenframe is obtained from the actual axis and lies outside
all gate and arity quantifiers, as required by unary-control classification. -/
theorem family_forward_axisTensorAlgebra_monomial {J : Type*} {arity : J → ℕ}
    (U : (j : J) → QubitMatrix (arity j)) (hU : ∀ j, IsUnitary (U j))
    {N : UnaryMatrix} (hN : IsUnaryAxis N)
    (hA : ∀ j (i : Fin (arity j)),
      U j * siteOperator i N * (U j).conjTranspose ∈ axisTensorAlgebra N (arity j)) :
    ∃ V : UnaryFrame, ∀ j, IsMonomialUnitary (inFrame V (U j)) := by
  obtain ⟨V, hVN⟩ := exists_axis_frame hN
  exact ⟨V, fun j => monomial_inFrame_of_forward_axisTensorAlgebra V hVN (hU j) (hA j)⟩

/-- The native common-axis branch of `lem:ic-unary-classification`, with the
literal original matrices and one shared unary frame. -/
theorem library_forward_axisTensorAlgebra_monomial (G : GateLibrary)
    {N : UnaryMatrix} (hN : IsUnaryAxis N)
    (hA : ∀ g (i : Fin (G.arity g)),
      G.matrix g * siteOperator i N * (G.matrix g).conjTranspose ∈
        axisTensorAlgebra N (G.arity g)) :
    SatisfiesMonomialCondition G :=
  family_forward_axisTensorAlgebra_monomial G.matrix G.unitary hN hA

/-- A nonmonomial gate must produce a local-axis conjugate outside the
actual tensor algebra, in the forward direction used by native controls. -/
theorem exists_forward_axis_outside_algebra {n : ℕ}
    (V : UnaryFrame) {N : UnaryMatrix} (hVN : unaryConj V N = pauliZ)
    {U : QubitMatrix n} (hU : IsUnitary U)
    (hm : ¬ IsMonomialUnitary (inFrame V U)) :
    ∃ i : Fin n, U * siteOperator i N * U.conjTranspose ∉ axisTensorAlgebra N n := by
  classical
  by_contra h
  push Not at h
  exact hm (monomial_inFrame_of_forward_axisTensorAlgebra V hVN hU h)

/-- Outside the monomial class, every actual unary axis admits an actual
native conjugate escaping its tensor algebra. This supplies the obstruction
used in the computational and equatorial branches of unary classification. -/
theorem native_forward_axis_outside_algebra (G : GateLibrary)
    (hm : ¬ SatisfiesMonomialCondition G) {N : UnaryMatrix} (hN : IsUnaryAxis N) :
    ∃ (g : Fin G.size) (i : Fin (G.arity g)),
      G.matrix g * siteOperator i N * (G.matrix g).conjTranspose ∉
        axisTensorAlgebra N (G.arity g) := by
  classical
  by_contra h
  push Not at h
  exact hm (library_forward_axisTensorAlgebra_monomial G hN h)

end
end AdditiveDichotomyRebuild.UnaryAxisDiagonalNormalizer
