import AdditiveDichotomyRebuild.NativeInfinitePolynomialControl
import AdditiveDichotomyRebuild.ClosedMatrixWordLogBasis

/-! The nonscalar infinite-branch control can be selected as the explicit
principal logarithm of one actual original signed word. This replaces an
arbitrary Lie-vector choice by finite word preprocessing and a fixed local
log series. It still makes no encoded bit-runtime assertion.
-/
namespace AdditiveDichotomyRebuild.NativeInfiniteWordLogControl

open GateSemantics ProjectiveTower PositiveWordSubstitution
  NativeCompactFlowWitness NativeFlowPlacementFamily NativeScalarSaturationLie
  ClosedMatrixIdentityComponent ClosedMatrixCommutatorClosure ClosedMatrixFlowLie
  ClosedMatrixDerivedTrace ClosedMatrixPerfectCommutator ClosedMatrixWordLogBasis
  DerivedMatrixTraceless NativeLocalMatrixLog NativePolynomialCleanControl
  EncodedNativeLieControls
open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The selected control is `-i log(eval w)` for a literal small original
signed word. All nonzero, trace, Hermitian and native-family conclusions
follow from the original infinite/nonmonomial hypotheses. -/
theorem exists_word_log_polynomial_native_control_mem (G : GateLibrary)
    (hM : ¬ SatisfiesMonomialCondition G)
    (hinf : ∃ n, ¬ Finite (projectiveWidthGroup G n)) :
    ∃ (n : ℕ) (w : SignedWord G n) (A : QubitMatrix n),
      ‖evaluateSigned w - 1‖ < 1/2 ∧
      matrixLog (evaluateSigned w) ∈
        matrixFlowLieSubalgebra (commutatorClosure (nativeMatrixMonoid G n))
          (commutatorClosure_closed (nativeMatrixMonoid G n)) ∧
      A = (-Complex.I) • matrixLog (evaluateSigned w) ∧
      A.conjTranspose = A ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      (¬ ∃ c : ℂ, A = c • (1 : QubitMatrix n)) ∧
      PolynomialNativeCleanGenerator G (skewOperator A) := by
  classical
  obtain ⟨n,hns,_⟩ := exists_nonzero_perfect_native_derived G hM hinf
  have hna := actual_native_derived_ne_bot_of_saturated G n hns
  let H := nativeMatrixMonoid G n
  let J := commutatorClosure H
  let L := matrixFlowLieSubalgebra J (commutatorClosure_closed H)
  have hLne : L ≠ ⊥ := commutator_flow_ne_bot H (nativeMatrixMonoid_closed G n) hna
  have hLsub : L.toSubmodule ≠ ⊥ := by
    intro hz
    apply hLne
    apply LieSubalgebra.toSubmodule_injective
    exact hz
  let : Nontrivial L.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hLsub
  have hJunitary := commutatorClosure_unitary H (nativeMatrixMonoid_closed G n)
    (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n)
  obtain ⟨ε,_hε,hhalf,_hspan,d,_N,w,b,hb⟩ := exists_signed_word_log_basis G n J
    (commutatorClosure_closed H) hJunitary (commutatorClosure_star H)
    (native_commutatorClosure_restrictedValues_dense G n)
  obtain ⟨i⟩ := b.index_nonempty
  let X : L := ⟨(b i : QubitMatrix n),(b i).property⟩
  have hXne : X.val ≠ 0 := by
    intro hz
    apply b.ne_zero i
    exact Subtype.ext hz
  have hXskew : X.val.conjTranspose = -X.val :=
    ((mem_matrixFlowLieSubalgebra J (commutatorClosure_closed H) X.val).mp X.property).1
  have hXbase : X.val ∈ matrixFlowLieSubalgebra H (nativeMatrixMonoid_closed G n) := by
    obtain ⟨hs,hf⟩ :=
      (mem_matrixFlowLieSubalgebra J (commutatorClosure_closed H) X.val).mp X.property
    exact (mem_matrixFlowLieSubalgebra H (nativeMatrixMonoid_closed G n) X.val).mpr
      ⟨hs,fun t => commutatorClosure_le H (nativeMatrixMonoid_closed G n)
        (nativeMatrixMonoid_star G n) (hf t)⟩
  have hXtrace : Matrix.trace X.val = 0 :=
    trace_eq_zero_of_mem_derived _ ⟨X.val,hXbase⟩
      (flowLie_commutatorClosure_mem_derived H (nativeMatrixMonoid_closed G n)
        (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n)
        ⟨X.val,hXbase⟩ X.property)
  let A := (-Complex.I) • X.val
  have hcancel : Complex.I • A = X.val := by
    dsimp [A]
    rw [smul_smul]
    norm_num [Complex.I_mul_I]
  have hHerm : A.conjTranspose = A := by
    simp only [A,Matrix.conjTranspose_smul,hXskew,star_neg,Complex.star_def,
      Complex.conj_I,neg_neg]
    module
  have htrace : Matrix.trace A = 0 := by simp [A,Matrix.trace_smul,hXtrace]
  have hne : A ≠ 0 := by
    intro hz
    apply hXne
    rw [← hcancel,hz,smul_zero]
  have hfamily : PolynomialNativeCleanGenerator G (matrixOperator X.val) :=
    PerfectGroupNativeControl.polynomial_native_flow_of_perfect_group J
      (commutatorClosure_closed H) hJunitary (commutatorClosure_star H)
      (commutator_flow_perfect H (nativeMatrixMonoid_closed G n)
        (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n))
      (native_commutatorClosure_restrictedValues_dense G n) X.val X.property
  refine ⟨n,w i,A,(hb i).2.1.trans_le hhalf,?_,?_,hHerm,htrace,hne,
    AbelianPlacementFamily.nonzero_traceless_not_scalar A htrace hne,?_⟩
  · have hlog : X.val = matrixLog (evaluateSigned (w i)) := (hb i).2.2.2
    rw [← hlog]
    exact X.property
  · exact congrArg (fun M : QubitMatrix n => (-Complex.I) • M) (hb i).2.2.2
  · change PolynomialNativeCleanGenerator G (matrixOperator (Complex.I • A))
    rwa [hcancel]

theorem exists_word_log_polynomial_native_control (G : GateLibrary)
    (hM : ¬ SatisfiesMonomialCondition G)
    (hinf : ∃ n, ¬ Finite (projectiveWidthGroup G n)) :
    ∃ (n : ℕ) (w : SignedWord G n) (A : QubitMatrix n),
      ‖evaluateSigned w - 1‖ < 1/2 ∧
      A = (-Complex.I) • matrixLog (evaluateSigned w) ∧
      A.conjTranspose = A ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      (¬ ∃ c : ℂ, A = c • (1 : QubitMatrix n)) ∧
      PolynomialNativeCleanGenerator G (skewOperator A) := by
  obtain ⟨n,w,A,hnear,_,hA,hHerm,htrace,hne,hnscalar,hfamily⟩ :=
    exists_word_log_polynomial_native_control_mem G hM hinf
  exact ⟨n,w,A,hnear,hA,hHerm,htrace,hne,hnscalar,hfamily⟩

end
end AdditiveDichotomyRebuild.NativeInfiniteWordLogControl
