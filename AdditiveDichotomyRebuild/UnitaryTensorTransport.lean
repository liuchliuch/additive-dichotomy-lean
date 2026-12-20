import AdditiveDichotomyRebuild.PolynomialAnnihilationBridge
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Actual tensor-power coordinate transport

The tensor action is the finite matrix with entries `∏ i, A (u i) (v i)` on
exactly the ordered-word Euclidean Hilbert space used by the annihilators.
No tensor-power identification or norm-preservation hypothesis is assumed.
-/
namespace AdditiveDichotomyRebuild.UnitaryTensorTransport
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open scoped BigOperators Matrix
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

def tensorMatrix (n : ℕ) (A : Matrix α α ℂ) :
    Matrix (Fin n → α) (Fin n → α) ℂ := fun u v => ∏ i, A (u i) (v i)

def tensorAction (n : ℕ) (A : Matrix α α ℂ) : TensorHilbert n α →ₗ[ℂ] TensorHilbert n α :=
  Matrix.toEuclideanLin (tensorMatrix n A)

@[simp] theorem tensorAction_apply (n : ℕ) (A : Matrix α α ℂ)
    (x : TensorHilbert n α) (u : Fin n → α) :
    tensorAction n A x u = ∑ v, (∏ i, A (u i) (v i)) * x v := rfl

theorem tensorMatrix_mul (n : ℕ) (A B : Matrix α α ℂ) :
    tensorMatrix n (A * B) = tensorMatrix n A * tensorMatrix n B := by
  ext u w
  simp only [tensorMatrix, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v hv
  exact Finset.prod_mul_distrib

@[simp] theorem tensorMatrix_one (n : ℕ) : tensorMatrix n (1 : Matrix α α ℂ) = 1 := by
  ext u v
  by_cases h : u = v
  · subst v
    simp [tensorMatrix]
  · have hi : ∃ i, u i ≠ v i := by
      by_contra hn
      exact h (funext (fun i => by simpa using not_exists.mp hn i))
    obtain ⟨i, hi⟩ := hi
    rw [Matrix.one_apply, if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply, hi])

theorem tensorMatrix_conjTranspose (n : ℕ) (A : Matrix α α ℂ) :
    tensorMatrix n A.conjTranspose = (tensorMatrix n A).conjTranspose := by
  ext u v
  simp [tensorMatrix, Matrix.conjTranspose_apply, map_prod]

theorem tensorMatrix_unitary (n : ℕ) (A : Matrix α α ℂ)
    (hA : A.conjTranspose * A = 1) :
    (tensorMatrix n A).conjTranspose * tensorMatrix n A = 1 := by
  rw [← tensorMatrix_conjTranspose, ← tensorMatrix_mul, hA, tensorMatrix_one]

theorem tensorAction_mul (n : ℕ) (A B : Matrix α α ℂ) :
    tensorAction n (A * B) = (tensorAction n A).comp (tensorAction n B) := by
  simp only [tensorAction, tensorMatrix_mul, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

@[simp] theorem tensorAction_one (n : ℕ) : tensorAction n (1 : Matrix α α ℂ) = LinearMap.id := by
  simp [tensorAction, Matrix.toEuclideanLin]

theorem matrixAction_inner (A : Matrix α α ℂ) (hA : A.conjTranspose * A = 1)
    (x y : EuclideanSpace ℂ α) :
    inner ℂ (Matrix.toEuclideanLin A x) (Matrix.toEuclideanLin A y) = inner ℂ x y := by
  change (A *ᵥ y.ofLp) ⬝ᵥ star (A *ᵥ x.ofLp) = y.ofLp ⬝ᵥ star x.ofLp
  rw [dotProduct_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hA, Matrix.one_mulVec, dotProduct_comm]

theorem tensorAction_inner (n : ℕ) (A : Matrix α α ℂ) (hA : A.conjTranspose * A = 1)
    (x y : TensorHilbert n α) :
    inner ℂ (tensorAction n A x) (tensorAction n A y) = inner ℂ x y :=
  matrixAction_inner (tensorMatrix n A) (tensorMatrix_unitary n A hA) x y

def tensorIsometry (n : ℕ) (A : Matrix α α ℂ) (hA : A.conjTranspose * A = 1) :
    TensorHilbert n α →ₗᵢ[ℂ] TensorHilbert n α :=
  (tensorAction n A).isometryOfInner (tensorAction_inner n A hA)

@[simp] theorem tensorAction_norm (n : ℕ) (A : Matrix α α ℂ)
    (hA : A.conjTranspose * A = 1) (x : TensorHilbert n α) :
    ‖tensorAction n A x‖ = ‖x‖ :=
  (tensorIsometry n A hA).norm_map x

theorem tensorAction_coherent (n : ℕ) (A : Matrix α α ℂ) (z : EuclideanSpace ℂ α) :
    tensorAction n A (coherentTensor n z) = coherentTensor n (Matrix.toEuclideanLin A z) := by
  ext u
  change (∑ v : Fin n → α, (∏ i, A (u i) (v i)) * ∏ i, z (v i)) =
    ∏ i, ∑ j, A (u i) j * z j
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v hv
  exact Finset.prod_mul_distrib.symm

theorem tensorMatrix_permute (n : ℕ) (A : Matrix α α ℂ)
    (σ : Equiv.Perm (Fin n)) (u v : Fin n → α) :
    tensorMatrix n A (u ∘ σ) (v ∘ σ) = tensorMatrix n A u v :=
  Equiv.prod_comp σ (fun i => A (u i) (v i))

theorem tensorAction_symmetric (n : ℕ) (A : Matrix α α ℂ)
    (x : TensorHilbert n α) (hx : IsSymmetric x) : IsSymmetric (tensorAction n A x) := by
  intro σ u
  change (∑ v, tensorMatrix n A (u ∘ σ) v * x v) =
    ∑ v, tensorMatrix n A u v * x v
  rw [← (permuteWords (α := α) σ).sum_comp (fun v => tensorMatrix n A (u ∘ σ) v * x v)]
  apply Finset.sum_congr rfl
  intro v hv
  change tensorMatrix n A (u ∘ σ) (v ∘ σ) * x (v ∘ σ) = _
  rw [tensorMatrix_permute, hx]

def symmetricTensorAction (n : ℕ) (A : Matrix α α ℂ) :
    symmetricSector (α := α) n →ₗ[ℂ] symmetricSector (α := α) n where
  toFun x := ⟨tensorAction n A x.val, tensorAction_symmetric n A x.val x.property⟩
  map_add' x y := by apply Subtype.ext; exact (tensorAction n A).map_add _ _
  map_smul' c x := by apply Subtype.ext; exact (tensorAction n A).map_smul c _

/-- Complex-valued word decomposition by the last site. -/
theorem sum_snoc_complex (n : ℕ) (f : (Fin (n + 1) → α) → ℂ) :
    (∑ j : α, ∑ w : Fin n → α, f (Fin.snoc w j)) = ∑ v, f v := by
  have h := Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) => α)) f
  change (∑ p : α × (Fin n → α), f (Fin.snoc p.2 p.1)) = ∑ v, f v at h
  simpa only [Fintype.sum_prod_type] using h

/-- Actual normalized annihilation intertwines with tensor transport. -/
theorem annihilate_tensorAction (n : ℕ) (A : Matrix α α ℂ) (j : α)
    (x : TensorHilbert (n + 1) α) :
    annihilate n j (tensorAction (n + 1) A x) =
      ∑ k, A j k • tensorAction n A (annihilate n k x) := by
  ext u
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    annihilate_apply, tensorAction_apply, smul_eq_mul]
  rw [← sum_snoc_complex n]
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro v hv
  ring

/-- The matrix of an actual Euclidean unitary, in the standard coordinates. -/
def unitaryMatrix (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) : Matrix α α ℂ :=
  Matrix.toEuclideanLin.symm U.toLinearEquiv.toLinearMap

@[simp] theorem unitaryMatrix_action (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    Matrix.toEuclideanLin (unitaryMatrix U) = U.toLinearEquiv.toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

theorem unitaryMatrix_column (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (i j : α) : unitaryMatrix U i j = U (EuclideanSpace.single j 1) i := by
  have h := congrArg (fun f : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α =>
    f (EuclideanSpace.single j 1) i) (unitaryMatrix_action U)
  change (unitaryMatrix U *ᵥ Pi.single j 1) i = U (EuclideanSpace.single j 1) i at h
  rw [Matrix.mulVec_single_one] at h
  exact h

theorem unitaryMatrix_unitary (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    (unitaryMatrix U).conjTranspose * unitaryMatrix U = 1 := by
  ext i j
  have h := U.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, unitaryMatrix_column,
    dotProduct, mul_comm, EuclideanSpace.inner_single_left, Matrix.one_apply] using h

/-- Every unit vacuum can be moved to the fixed coordinate vacuum by an
actual complex-linear isometric equivalence; the choice is independent of width. -/
theorem exists_unitary_vacuum (a₀ : α) (z₀ : EuclideanSpace ℂ α) (hz₀ : ‖z₀‖ = 1) :
    ∃ U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α,
      U z₀ = EuclideanSpace.single a₀ 1 := by
  have hv : Orthonormal ℂ (({a₀} : Set α).domRestrict (fun _ : α => z₀)) := by
    constructor
    · intro i
      exact hz₀
    · intro i j hij
      exact False.elim (hij (Subtype.ext (by simpa using i.property.trans j.property.symm)))
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b.repr, ?_⟩
  rw [← hb a₀ (Set.mem_singleton a₀), b.repr_self]

/-- Coherent overlaps are unchanged under the same actual unitary on each site. -/
theorem coherent_overlap_transport (n : ℕ)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (z : EuclideanSpace ℂ α) (x : TensorHilbert n α) :
    inner ℂ (coherentTensor n (U z)) (tensorAction n (unitaryMatrix U) x) =
      inner ℂ (coherentTensor n z) x := by
  have h := tensorAction_inner n (unitaryMatrix U) (unitaryMatrix_unitary U)
    (coherentTensor n z) x
  simpa [tensorAction_coherent] using h

end
end AdditiveDichotomyRebuild.UnitaryTensorTransport
