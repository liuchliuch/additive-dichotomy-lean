import AdditiveDichotomyRebuild.ObliqueProductTomography
import AdditiveDichotomyRebuild.SeededControlCalculus
import AdditiveDichotomyRebuild.SeededUnaryGeneration
import AdditiveDichotomyRebuild.NonscalarControlActivation

namespace AdditiveDichotomyRebuild.ObliqueUnaryControlClassification
open GateSemantics GlobalCommonDiagonal ObliqueUnaryProjectors
open HomogeneousPowerActivation ComputationalSlicing
open PortTensorFactorization PauliSamplingCoordinates
open LocalAdjointProductRigidity hiding hermitianBracket
open OneSitePauliAlgebra hiding UnaryMatrix
open TransverseControlReduction (hermitianBracket)
open scoped BigOperators Matrix
noncomputable section

def testRotation (u : Coordinates) : Fin 4 → UnaryMatrix := ![1,1,quarterTurn u,axis u]
def testEndpoint : Fin 4 → Bit := ![1,0,0,0]

theorem test_projector_entries (u : Coordinates) (q : Fin 4) (a b : Bit) :
    pureProjectorFamily u q a b =
      testRotation u q a (testEndpoint q) * star (testRotation u q b (testEndpoint q)) := by
  fin_cases q
  · fin_cases a <;> fin_cases b <;> simp [pureProjectorFamily,testRotation,testEndpoint,poleProjector]
  · fin_cases a <;> fin_cases b <;> simp [pureProjectorFamily,testRotation,testEndpoint,poleProjector]
  · have h := congrArg (fun M : UnaryMatrix => M a b) (quarterTurn_projector u)
    simpa [pureProjectorFamily,testRotation,testEndpoint,poleProjector,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Fin.sum_univ_two] using h.symm
  · have hN : (axis u).conjTranspose=axis u := matrix_hermitian 0 u
    have h := congrArg (fun M : UnaryMatrix => M b 0) hN
    change star (axis u 0 b)=axis u b 0 at h
    have hs : axis u 0 b=star (axis u b 0) := by rw [← h]; simp
    simp [pureProjectorFamily,testRotation,testEndpoint,halfTurnProjector,poleProjector,
      Matrix.mul_apply,Fin.sum_univ_two,hs]

theorem site_hermitian {n : ℕ} (i : Fin n) {N : UnaryMatrix} (hN : N.conjTranspose=N) :
    (siteOperator i N).conjTranspose=siteOperator i N := by
  rw [siteOperator_eq_place,place_conjTranspose]
  rw [NonscalarControlActivation.unaryQubitMatrix_hermitian hN]

theorem quarter_inverse_conjugation {n : ℕ} (Q A : QubitMatrix n) (hQ : Q.conjTranspose=Q) :
    (inverseRootTwo • (1 + Complex.I • Q)).conjTranspose * A *
      (inverseRootTwo • (1 + Complex.I • Q)) =
      (1/2:ℂ) • (A+Q*A*Q-hermitianBracket Q A) := by
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_one,
    hQ,conjugate_inverseRootTwo,Complex.star_def,Complex.conj_I,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,inverseRootTwo_square]
  congr 1
  simp only [add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_assoc,hermitianBracket,smul_sub]
  ext y x
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]

theorem site_quarterTurn {n : ℕ} (i : Fin n) (u : Coordinates) :
    siteOperator i (quarterTurn u) = inverseRootTwo • (1+Complex.I • siteOperator i (axis u)) := by
  rw [quarterTurn,siteOperator_complex_smul]
  have hadd : siteOperator i (1+Complex.I • axis u) =
      siteOperator i 1 + siteOperator i (Complex.I • axis u) := (AxisLineNormalization.siteLinear i).map_add _ _
  rw [hadd,siteOperator_one,siteOperator_complex_smul]

def recipe_testRotation {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s}
    (u : Coordinates) (hu : normSq u=1)
    (rN : SeededControlRecipe G S (unaryQubitMatrix (axis u)))
    {A : QubitMatrix n} (rA : SeededControlRecipe G S A) (i : Fin n) (q : Fin 4) :
    SeededControlRecipe G S ((siteOperator i (testRotation u q)).conjTranspose * A *
      siteOperator i (testRotation u q)) := by
  apply Classical.choice
  have rQ : SeededControlRecipe G S (siteOperator i (axis u)) :=
    (rN.place (singlePort i)).cast (siteOperator_eq_place i (axis u)).symm
  have hQ : siteOperator i (axis u)*siteOperator i (axis u)=1 := by
    rw [← siteOperator_mul,(axis_square_eq_one_iff u).mpr hu,siteOperator_one]
  have hH : (siteOperator i (axis u)).conjTranspose=siteOperator i (axis u) :=
    site_hermitian i (matrix_hermitian 0 u)
  fin_cases q
  · simpa [testRotation] using (show Nonempty (SeededControlRecipe G S A) from ⟨rA⟩)
  · simpa [testRotation] using (show Nonempty (SeededControlRecipe G S A) from ⟨rA⟩)
  · refine ⟨(SeededControlRecipe.scale (1/2)
      ((rA.add (rQ.involutionConjugate rA hQ)).sub (rQ.bracket rA))).cast ?_⟩
    change (↑(1/2:ℝ):ℂ) • _ =
      (siteOperator i (quarterTurn u)).conjTranspose * A * siteOperator i (quarterTurn u)
    rw [site_quarterTurn,quarter_inverse_conjugation _ _ hH]
    norm_num
  · have hr := rQ.involutionConjugate rA hQ
    exact ⟨hr.cast (by simp [testRotation,hH])⟩

def partialRotation {n : ℕ} (u : Coordinates) (q : Fin n → Fin 4) (s : Finset (Fin n)) :
    QubitMatrix n := tensor (fun i => if i∈s then testRotation u (q i) else 1)

theorem partialRotation_empty {n : ℕ} (u : Coordinates) (q : Fin n → Fin 4) :
    partialRotation u q ∅ = 1 := by simp [partialRotation,tensor_one]

theorem partialRotation_insert {n : ℕ} (u : Coordinates) (q : Fin n → Fin 4)
    (i : Fin n) (s : Finset (Fin n)) (hi : i∉s) :
    partialRotation u q (insert i s) = partialRotation u q s * siteOperator i (testRotation u (q i)) := by
  change tensor _ = tensor _ * tensor (siteFactors i _)
  rw [← tensor_mul]
  congr 1
  funext j
  by_cases hji : j=i
  · subst j
    simp [hi,siteFactors]
  · simp [hji,siteFactors]

theorem recipe_partialRotation {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s}
    (u : Coordinates) (hu : normSq u=1)
    (rN : SeededControlRecipe G S (unaryQubitMatrix (axis u)))
    {A : QubitMatrix n} (rA : SeededControlRecipe G S A)
    (q : Fin n → Fin 4) (t : Finset (Fin n)) :
    Nonempty (SeededControlRecipe G S
      ((partialRotation u q t).conjTranspose*A*partialRotation u q t)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa [partialRotation_empty] using (show Nonempty (SeededControlRecipe G S A) from ⟨rA⟩)
  | @insert i t hi ih =>
    obtain ⟨rT⟩ := ih
    refine ⟨(recipe_testRotation u hu rN rT i (q i)).cast ?_⟩
    rw [partialRotation_insert u q i t hi,Matrix.conjTranspose_mul]
    simp only [mul_assoc]

end
end AdditiveDichotomyRebuild.ObliqueUnaryControlClassification
