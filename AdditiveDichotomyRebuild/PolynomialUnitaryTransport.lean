import AdditiveDichotomyRebuild.UnitaryTensorTransport
import Mathlib.Algebra.Algebra.Equiv

/-! Actual polynomial substitution and kernel covariance under unitary tensor transport. -/
namespace AdditiveDichotomyRebuild.PolynomialUnitaryTransport
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open UnitaryTensorTransport
open scoped BigOperators Matrix
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Substitute the actual linear forms given by the rows of a matrix. -/
def linearSubstitution (A : Matrix α α ℂ) : MvPolynomial α ℂ →ₐ[ℂ] MvPolynomial α ℂ :=
  MvPolynomial.aeval (fun j => ∑ k, A j k • MvPolynomial.X k)

@[simp] theorem linearSubstitution_X (A : Matrix α α ℂ) (j : α) :
    linearSubstitution A (MvPolynomial.X j) = ∑ k, A j k • MvPolynomial.X k := by
  simp [linearSubstitution]

@[simp] theorem linearSubstitution_C (A : Matrix α α ℂ) (c : ℂ) :
    linearSubstitution A (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [linearSubstitution]

/-- Polynomial composition is contravariant in the coordinate matrix. -/
theorem linearSubstitution_mul (A B : Matrix α α ℂ) (f : MvPolynomial α ℂ) :
    linearSubstitution A (linearSubstitution B f) = linearSubstitution (B * A) f := by
  have h : (linearSubstitution A).comp (linearSubstitution B) = linearSubstitution (B * A) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, linearSubstitution_X, map_sum, map_smul,
      Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  exact AlgHom.congr_fun h f

@[simp] theorem linearSubstitution_one (f : MvPolynomial α ℂ) :
    linearSubstitution (1 : Matrix α α ℂ) f = f := by
  have h : linearSubstitution (1 : Matrix α α ℂ) = AlgHom.id ℂ (MvPolynomial α ℂ) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [Matrix.one_apply]
  exact AlgHom.congr_fun h f

theorem linearSubstitution_homogeneous (A : Matrix α α ℂ) (d : ℕ)
    (f : MvPolynomial α ℂ) (hf : f.IsHomogeneous d) :
    (linearSubstitution A f).IsHomogeneous d := by
  have hg : ∀ j : α, (∑ k, A j k • (MvPolynomial.X k : MvPolynomial α ℂ)).IsHomogeneous 1 := by
    intro j
    apply MvPolynomial.IsHomogeneous.sum
    intro k hk
    exact (MvPolynomial.homogeneousSubmodule α ℂ 1).smul_mem (A j k)
      (MvPolynomial.isHomogeneous_X ℂ k)
  simpa only [linearSubstitution, one_mul] using hf.aeval _ hg

/-- Widthwise application of the explicit tensor-power matrix. -/
def sectorTransport (A : Matrix α α ℂ) : Module.End ℂ (SectorProduct α) where
  toFun x n := symmetricTensorAction n A (x n)
  map_add' x y := by funext n; exact (symmetricTensorAction n A).map_add _ _
  map_smul' c x := by funext n; exact (symmetricTensorAction n A).map_smul c _

theorem sectorTransport_annihilate (A : Matrix α α ℂ) (j : α) (x : SectorProduct α) :
    annihilator j (sectorTransport A x) =
      sectorTransport A (polynomialOperator (linearSubstitution A (MvPolynomial.X j)) x) := by
  funext n
  apply Subtype.ext
  change annihilate n j (tensorAction (n + 1) A (x (n + 1)).val) = _
  rw [annihilate_tensorAction]
  simp only [linearSubstitution_X, map_sum, map_smul, polynomialOperator_X,
    LinearMap.sum_apply, LinearMap.smul_apply]
  simp [sectorTransport, symmetricTensorAction, annihilator, symmetricAnnihilator]

/-- Naturality for every actual polynomial follows from the generator
identity, not from a postulated normalized-kernel condition. -/
theorem polynomialOperator_transport (A : Matrix α α ℂ) (f : MvPolynomial α ℂ)
    (x : SectorProduct α) :
    polynomialOperator f (sectorTransport A x) =
      sectorTransport A (polynomialOperator (linearSubstitution A f) x) := by
  induction f using MvPolynomial.induction_on generalizing x with
  | C c => simp [polynomialOperator_C]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f j hf =>
      simp only [map_mul, polynomialOperator_X, linearSubstitution_X]
      change polynomialOperator f (annihilator j (sectorTransport A x)) =
        sectorTransport A (polynomialOperator (linearSubstitution A f)
          (polynomialOperator (∑ k, A j k • MvPolynomial.X k) x))
      rw [sectorTransport_annihilate, hf, linearSubstitution_X]

theorem sectorTransport_embedding (N : ℕ) (A : Matrix α α ℂ)
    (x : symmetricSector (α := α) N) :
    sectorTransport A (sectorEmbedding N x) =
      sectorEmbedding N (symmetricTensorAction N A x) := by
  funext n
  by_cases hn : n = N
  · subst n
    simp [sectorTransport, sectorEmbedding]
  · simp [sectorTransport, sectorEmbedding, hn]

/-- An inverse coordinate substitution transports the original annihilation
constraint to the unitary-transformed tensor at the same finite width. -/
theorem original_kernel_transport (N : ℕ) (A B : Matrix α α ℂ) (hBA : B * A = 1)
    (f : MvPolynomial α ℂ) (x : symmetricSector (α := α) N)
    (hx : polynomialOperator f (sectorEmbedding N x) = 0) :
    polynomialOperator (linearSubstitution B f)
      (sectorEmbedding N (symmetricTensorAction N A x)) = 0 := by
  rw [← sectorTransport_embedding, polynomialOperator_transport, linearSubstitution_mul,
    hBA, linearSubstitution_one, hx, map_zero]

end
end AdditiveDichotomyRebuild.PolynomialUnitaryTransport
