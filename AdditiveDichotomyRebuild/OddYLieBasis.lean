import AdditiveDichotomyRebuild.OddYLieGeneration
import AdditiveDichotomyRebuild.PauliRealSkewCore

/-!
# The concrete odd-Y basis of so(8)

The 28 matrices are exactly i times the Pauli tensors enumerated by
OddYLieGeneration, interpreted as real matrices in the eight-element
three-rebit computational basis. Independence follows from trace
orthogonality; spanning follows from the full matrix completeness theorem,
with symmetric coordinates proved to vanish. No rank, span, or generation
claim is assumed. This finite certificate is not an effective circuit
compiler or a proof of plane-rotation synthesis.
-/
namespace AdditiveDichotomyRebuild.OddYLieBasis
open GateSemantics PauliSamplingCoordinates PauliRealSkewCore OddYLieGeneration Module
open scoped BigOperators Matrix
noncomputable section

/-- The coordinate space really has eight computational basis states. -/
theorem three_rebit_card : Fintype.card (Bits 3) = 8 := by decide

def oddLabelEquiv : Fin 28 ≃ {p : Label 3 // OddY p} :=
  Equiv.ofBijective (fun k => ⟨oddLabel k, oddLabel_odd k⟩) <| by
    constructor
    · intro i j h
      exact oddLabel_injective (congrArg Subtype.val h)
    · intro p
      obtain ⟨k, hk⟩ := (oddLabel_complete p.val).mp p.property
      exact ⟨k, Subtype.ext hk⟩

/-- All and only the odd-Y labels, counted without a rank assumption. -/
theorem odd_label_card : Fintype.card {p : Label 3 // OddY p} = 28 := by
  rw [← Fintype.card_congr oddLabelEquiv]
  rfl

theorem transpose_sign (p : Label 3) :
    (∏ i, transposeSign (p i)) = if OddY p then (-1 : ℂ) else 1 := by
  have hp : p = ![p 0, p 1, p 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hp]
  generalize p 0 = a
  generalize p 1 = b
  generalize p 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [OddY, transposeSign, Fin.prod_univ_succ]

theorem odd_transpose (p : Label 3) (hp : OddY p) :
    (pauli p).transpose = -pauli p := by
  rw [pauli_transpose, transpose_sign, ite_eq_left hp, neg_one_smul]

theorem even_transpose (p : Label 3) (hp : ¬OddY p) :
    (pauli p).transpose = pauli p := by
  rw [pauli_transpose, transpose_sign, ite_eq_right hp, one_smul]

/-- Entries are real, with the source's exact +i convention. -/
def generator (k : Fin 28) : RealQubitMatrix 3 :=
  realPart (Complex.I • pauli (oddLabel k))

theorem complexify_generator (k : Fin 28) :
    complexify (generator k) = Complex.I • pauli (oddLabel k) :=
  pauli_i_real _ (odd_transpose _ (oddLabel_odd k))

theorem generator_mem (k : Fin 28) : generator k ∈ realSkew 3 :=
  pauli_i_real_skew _ (odd_transpose _ (oddLabel_odd k))

/-- Independence over the real numbers is proved using actual matrix traces. -/
theorem generator_linearIndependent : LinearIndependent ℝ generator := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  have ht := congrArg (fun A : RealQubitMatrix 3 =>
    Matrix.trace (complexify A * pauli (oddLabel k))) hc
  simp only [complexify_sum, complexify_smul, complexify_generator, complexify_zero,
    zero_mul, Matrix.trace_zero, Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc,
    Matrix.trace_smul, pauli_trace_orthogonal, oddLabel_injective.eq_iff] at ht
  simp only [smul_eq_mul, Complex.real_smul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at ht
  have hi := congrArg Complex.im ht
  norm_num at hi
  linarith

/-- Exact span equality in the actual real 8-by-8 matrix space. -/
theorem span_generator : Submodule.span ℝ (Set.range generator) = realSkew 3 := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro A ⟨k, rfl⟩
    exact generator_mem k
  · intro A hA
    rw [real_skew_expansion A hA]
    apply Submodule.sum_mem
    intro p hp
    by_cases ho : OddY p
    · obtain ⟨k, rfl⟩ := (oddLabel_complete p).mp ho
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [realCoefficient_zero_of_symmetric A hA p (even_transpose p ho)]
      simp

def skewGenerator (k : Fin 28) : realSkew 3 := ⟨generator k, generator_mem k⟩

theorem skewGenerator_linearIndependent : LinearIndependent ℝ skewGenerator := by
  exact LinearIndependent.of_comp (realSkew 3).subtype generator_linearIndependent

theorem span_skewGenerator : Submodule.span ℝ (Set.range skewGenerator) = ⊤ :=
  (Submodule.span_range_subtype_eq_top_iff (realSkew 3) generator_mem).mpr span_generator

/-- An actual real basis of so(8), not merely 28 pairwise distinct matrices. -/
def skewBasis : Basis (Fin 28) ℝ (realSkew 3) :=
  Basis.mk skewGenerator_linearIndependent span_skewGenerator.ge

@[simp] theorem skewBasis_apply (k : Fin 28) :
    (skewBasis k : RealQubitMatrix 3) = generator k := by
  simp [skewBasis, Basis.mk_apply, skewGenerator]

theorem realSkew_finrank : Module.finrank ℝ (realSkew 3) = 28 := by
  simpa using Module.finrank_eq_card_basis skewBasis

/-- Finite sums do not add any generation premise. -/
theorem generated_sum {ι : Type*} (s : Finset ι) (A : ι → QubitMatrix 3)
    (hA : ∀ i ∈ s, Generated (A i)) : Generated (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using Generated.smul 0 (Generated.seed (0 : Fin 15))
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact Generated.add (hA i (Finset.mem_insert_self _ _))
        (ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)))

/-- Every real skew matrix is +i times an actually generated Hermitian
control, with no span or rank hypothesis on that matrix. -/
theorem every_real_skew_generated (A : RealQubitMatrix 3) (hA : A ∈ realSkew 3) :
    Generated ((-Complex.I) • complexify A) := by
  let B := (-Complex.I) • complexify A
  have hB : B.conjTranspose = B := hermitian_of_real_skew A hA
  change Generated B
  rw [pauli_complete B]
  apply generated_sum
  intro p hp
  have hc : coefficient B p • basisMatrix p =
      (realCoefficient B p * (Real.sqrt 2)⁻¹ ^ 3) • pauli p := by
    rw [basisMatrix_eq_real_scale, ← realCoefficient_cast B hB p]
    ext y x
    simp [Complex.real_smul, mul_assoc]
  rw [hc]
  by_cases ho : OddY p
  · exact Generated.smul _ (every_odd_generated p ho)
  · have hz : realCoefficient B p = 0 :=
      realCoefficient_zero_of_symmetric A hA p (even_transpose p ho)
    rw [hz, zero_mul, zero_smul]
    simpa using Generated.smul 0 (Generated.seed (0 : Fin 15))

/-- Finite source certificate: generated Hermitian controls and their real
skew multiples are one independent, spanning 28-element family. -/
theorem hopping_finite_lie_certificate :
    (∀ k : Fin 28, Generated (pauli (oddLabel k))) ∧
    LinearIndependent ℝ generator ∧
    Submodule.span ℝ (Set.range generator) = realSkew 3 ∧
    Module.finrank ℝ (realSkew 3) = 28 :=
  ⟨all_odd_generated, generator_linearIndependent, span_generator, realSkew_finrank⟩

end
end AdditiveDichotomyRebuild.OddYLieBasis
