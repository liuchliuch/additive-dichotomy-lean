import AdditiveDichotomyRebuild.OneAxisNormalizerMonomial

/-!
# The tensor algebra of one common unary axis

The generators are literal tensor products whose individual unary factors
belong to the complex span of the identity and the same actual axis. A
single frame carrying that axis to Z makes every element diagonal, at every
width. Factors may have arbitrary complex coefficients; no tensor
decomposition or reality condition on the final operator is assumed.
-/
namespace AdditiveDichotomyRebuild.UnaryAxisTensorAlgebra

open GateSemantics (QubitMatrix UnaryFrame inFrame Bits)
open OneSitePauliAlgebra CommonUnaryFrame GlobalCommonDiagonal
open PortTensorFactorization
open scoped BigOperators Matrix
noncomputable section

def unaryAxisSpan (N : UnaryMatrix) : Submodule ℂ UnaryMatrix :=
  Submodule.span ℂ ({(1 : UnaryMatrix), N} : Set UnaryMatrix)

theorem one_mem_unaryAxisSpan (N : UnaryMatrix) :
    (1 : UnaryMatrix) ∈ unaryAxisSpan N :=
  Submodule.subset_span (by simp)

theorem axis_mem_unaryAxisSpan (N : UnaryMatrix) : N ∈ unaryAxisSpan N :=
  Submodule.subset_span (by simp)

/-- The actual tensor span, allowing all unary factors in the complex
identity/axis plane. -/
def axisTensorAlgebra (N : UnaryMatrix) (n : ℕ) : Submodule ℂ (QubitMatrix n) :=
  Submodule.span ℂ {T | ∃ F : Fin n → UnaryMatrix,
    (∀ i, F i ∈ unaryAxisSpan N) ∧ tensorFactors F = T}

theorem tensorFactors_mem_axisTensorAlgebra (N : UnaryMatrix) {n : ℕ}
    (F : Fin n → UnaryMatrix) (hF : ∀ i, F i ∈ unaryAxisSpan N) :
    tensorFactors F ∈ axisTensorAlgebra N n :=
  Submodule.subset_span ⟨F, hF, rfl⟩

theorem one_mem_axisTensorAlgebra (N : UnaryMatrix) (n : ℕ) :
    (1 : QubitMatrix n) ∈ axisTensorAlgebra N n := by
  simpa only [tensorFactors_identity] using tensorFactors_mem_axisTensorAlgebra N
    (fun _ : Fin n => (1 : UnaryMatrix)) (fun _ => one_mem_unaryAxisSpan N)

theorem siteOperator_mem_axisTensorAlgebra (N : UnaryMatrix) {n : ℕ} (i : Fin n) :
    siteOperator i N ∈ axisTensorAlgebra N n := by
  apply tensorFactors_mem_axisTensorAlgebra N (siteFactors i N)
  intro j
  by_cases hji : j = i
  · simpa only [siteFactors, hji, ite_true] using axis_mem_unaryAxisSpan N
  · simpa only [siteFactors, hji, ite_false] using one_mem_unaryAxisSpan N

/-- The usual identity/axis tensor words are particular actual generators. -/
def axisTensorWord (N : UnaryMatrix) {n : ℕ} (s : Fin n → Bool) : QubitMatrix n :=
  tensorFactors (fun i => if s i then N else 1)

theorem axisTensorWord_mem (N : UnaryMatrix) {n : ℕ} (s : Fin n → Bool) :
    axisTensorWord N s ∈ axisTensorAlgebra N n := by
  apply tensorFactors_mem_axisTensorAlgebra N
  intro i
  cases h : s i <;> simp only [h, Bool.false_eq_true, ite_false, ite_true]
  · exact one_mem_unaryAxisSpan N
  · exact axis_mem_unaryAxisSpan N

theorem unaryAxisSpan_mul_mem {N A B : UnaryMatrix} (hN : N * N = 1)
    (hA : A ∈ unaryAxisSpan N) (hB : B ∈ unaryAxisSpan N) :
    A * B ∈ unaryAxisSpan N := by
  obtain ⟨a, b, ha⟩ := Submodule.mem_span_pair.mp hA
  obtain ⟨c, d, hb⟩ := Submodule.mem_span_pair.mp hB
  apply Submodule.mem_span_pair.mpr
  refine ⟨a * c + b * d, a * d + b * c, ?_⟩
  rw [← ha, ← hb]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    one_mul, mul_one, hN, add_smul, smul_add, mul_comm]
  abel

/-- The displayed tensor span really is closed under multiplication for
an involutory axis. -/
theorem axisTensorAlgebra_mul_mem {N : UnaryMatrix} (hN : N * N = 1)
    {n : ℕ} {A B : QubitMatrix n}
    (hA : A ∈ axisTensorAlgebra N n) (hB : B ∈ axisTensorAlgebra N n) :
    A * B ∈ axisTensorAlgebra N n := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨F, hF, rfl⟩ := hA
    induction hB using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨H, hH, rfl⟩ := hB
      rw [← tensorFactors_mul]
      exact tensorFactors_mem_axisTensorAlgebra N _
        (fun i => unaryAxisSpan_mul_mem hN (hF i) (hH i))
    | zero => simpa using (axisTensorAlgebra N n).zero_mem
    | add B C _ _ ihB ihC =>
      rw [mul_add]
      exact (axisTensorAlgebra N n).add_mem ihB ihC
    | smul c B _ ih =>
      rw [mul_smul_comm]
      exact (axisTensorAlgebra N n).smul_mem c ih
  | zero => simpa using (axisTensorAlgebra N n).zero_mem
  | add A C _ _ ihA ihC =>
    rw [add_mul]
    exact (axisTensorAlgebra N n).add_mem ihA ihC
  | smul c A _ ih =>
    rw [smul_mul_assoc]
    exact (axisTensorAlgebra N n).smul_mem c ih

theorem inFrame_unaryAxisSpan_diagonal (V : UnaryFrame) {N A : UnaryMatrix}
    (hVN : unaryConj V N = pauliZ) (hA : A ∈ unaryAxisSpan N) :
    IsDiagonal (unaryConj V A) := by
  obtain ⟨a, b, ha⟩ := Submodule.mem_span_pair.mp hA
  rw [← ha, unaryConj_add, unaryConj_smul, unaryConj_smul, unaryConj_one, hVN]
  exact scalar_plus_Z_diagonal a b

theorem tensorFactors_diagonal {n : ℕ} (F : Fin n → UnaryMatrix)
    (hF : ∀ i, IsDiagonal (F i)) : IsDiagonal (tensorFactors F) := by
  classical
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    push_neg at h
    exact hxy (funext h)
  change (∏ j : Fin n, F j (x j) (y j)) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hF i (x i) (y i) hi)

/-- One fixed unary frame diagonalizes every element of the full actual
axis tensor algebra, with zero width and zero operators included. -/
theorem inFrame_axisTensorAlgebra_diagonal (V : UnaryFrame) {N : UnaryMatrix}
    (hVN : unaryConj V N = pauliZ) {n : ℕ} {A : QubitMatrix n}
    (hA : A ∈ axisTensorAlgebra N n) : IsDiagonal (inFrame V A) := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨F, hF, rfl⟩ := hA
    rw [inFrame_tensorFactors]
    exact tensorFactors_diagonal _ (fun i => inFrame_unaryAxisSpan_diagonal V hVN (hF i))
  | zero => simp [inFrame, IsDiagonal]
  | add A B _ _ ihA ihB =>
    intro x y hxy
    have he : inFrame V (A + B) = inFrame V A + inFrame V B := by
      simp [inFrame, mul_add, add_mul]
    rw [he]
    simp [ihA x y hxy, ihB x y hxy]
  | smul c A _ ih =>
    rw [inFrame_smul]
    intro x y hxy
    simp [ih x y hxy]

end
end AdditiveDichotomyRebuild.UnaryAxisTensorAlgebra
