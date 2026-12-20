import AdditiveDichotomyRebuild.PolynomialExcitationRecurrence
import AdditiveDichotomyRebuild.PolynomialJacobianNormalForm
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Genuine polynomial substitution on symmetric word sectors

The generators are the actual normalized coordinate annihilators. Their
commutation is proved from permutation symmetry before the MvPolynomial
algebra homomorphism is constructed.
-/
namespace AdditiveDichotomyRebuild.PolynomialAnnihilationBridge
open CoherentExcitationDecay PolynomialExcitationRecurrence
open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

def symmetricSector (n : ℕ) : Submodule ℂ (TensorHilbert n α) where
  carrier := Set.ofPred IsSymmetric
  zero_mem' := by intro σ w; rfl
  add_mem' := by intro x y hx hy σ w; change x _ + y _ = x _ + y _; rw [hx σ, hy σ]
  smul_mem' := by intro c x hx σ w; change c * x _ = c * x _; rw [hx σ]

def symmetricAnnihilator (n : ℕ) (j : α) :
    symmetricSector (α := α) (n + 1) →ₗ[ℂ] symmetricSector (α := α) n where
  toFun x := ⟨annihilate n j x.val, annihilate_symmetric n j x.val x.property⟩
  map_add' x y := by apply Subtype.ext; exact (annihilate n j).map_add _ _
  map_smul' c x := by apply Subtype.ext; exact (annihilate n j).map_smul c _

def swapLastTwoFn (n : ℕ) : Fin (n + 2) → Fin (n + 2) :=
  Fin.lastCases (Fin.last n).castSucc
    (Fin.lastCases (Fin.last (n + 1)) (fun i => i.castSucc.castSucc))

theorem swapLastTwoFn_involutive (n : ℕ) : Function.Involutive (swapLastTwoFn n) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [swapLastTwoFn]
  · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [swapLastTwoFn]

def swapLastTwo (n : ℕ) : Equiv.Perm (Fin (n + 2)) where
  toFun := swapLastTwoFn n
  invFun := swapLastTwoFn n
  left_inv := swapLastTwoFn_involutive n
  right_inv := swapLastTwoFn_involutive n

theorem snoc_swapLastTwo {n : ℕ} (w : Fin n → α) (j k : α) :
    (Fin.snoc (Fin.snoc w j) k) ∘ swapLastTwo n = Fin.snoc (Fin.snoc w k) j := by
  funext i
  change (Fin.snoc (Fin.snoc w j) k : Fin (n + 2) → α) (swapLastTwoFn n i) =
    (Fin.snoc (Fin.snoc w k) j : Fin (n + 2) → α) i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp [swapLastTwo, swapLastTwoFn, Function.comp_def]
  · refine Fin.lastCases ?_ (fun l => ?_) l <;>
      simp [swapLastTwo, swapLastTwoFn, Function.comp_def]

theorem annihilators_commute_on_symmetric (n : ℕ) (j k : α)
    (x : TensorHilbert (n + 2) α) (hx : IsSymmetric x) :
    annihilate n j (annihilate (n + 1) k x) = annihilate n k (annihilate (n + 1) j x) := by
  ext w
  have h := hx (swapLastTwo n) (Fin.snoc (Fin.snoc w j) k)
  rw [snoc_swapLastTwo] at h
  simp only [annihilate_apply]
  rw [h]

abbrev SectorProduct (α : Type*) [Fintype α] [DecidableEq α] :=
  ∀ n : ℕ, symmetricSector (α := α) n

def annihilator (j : α) : Module.End ℂ (SectorProduct α) where
  toFun x n := symmetricAnnihilator n j (x (n + 1))
  map_add' x y := by funext n; exact (symmetricAnnihilator n j).map_add _ _
  map_smul' c x := by funext n; exact (symmetricAnnihilator n j).map_smul c _

theorem annihilators_commute (j k : α) : Commute (annihilator j) (annihilator k) := by
  apply LinearMap.ext
  intro x
  funext n
  apply Subtype.ext
  exact annihilators_commute_on_symmetric n j k (x (n + 2)).val (x (n + 2)).property

def annihilatorAlgebra : Subalgebra ℂ (Module.End ℂ (SectorProduct α)) :=
  Algebra.adjoin ℂ (Set.range (annihilator (α := α)))

instance annihilatorAlgebraCommRing : CommRing (annihilatorAlgebra (α := α)) :=
  { (inferInstance : Ring (annihilatorAlgebra (α := α))) with
    mul_comm := by
      intro x y
      apply Subtype.ext
      change Commute x.val y.val
      apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute y.property
      rintro _ ⟨j, rfl⟩
      apply Commute.symm
      apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.property
      rintro _ ⟨k, rfl⟩
      exact annihilators_commute j k }

def annihilatorGenerator (j : α) : annihilatorAlgebra (α := α) :=
  ⟨annihilator j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

/-- Genuine multivariate polynomial substitution in actual bosonic operators. -/
def polynomialOperator : MvPolynomial α ℂ →ₐ[ℂ] Module.End ℂ (SectorProduct α) :=
  (annihilatorAlgebra (α := α)).val.comp (MvPolynomial.aeval (R := ℂ) (annihilatorGenerator (α := α)))

@[simp] theorem polynomialOperator_X (j : α) :
    polynomialOperator (MvPolynomial.X j) = annihilator j := by
  simp [polynomialOperator, annihilatorGenerator]

@[simp] theorem polynomialOperator_C (c : ℂ) :
    polynomialOperator (α := α) (MvPolynomial.C c) = c • (1 : Module.End ℂ (SectorProduct α)) := by
  simp [polynomialOperator, Algebra.algebraMap_eq_smul_one]

def wordPolynomial (r : ℕ) (v : Fin r → α) : MvPolynomial α ℂ :=
  ∏ i, MvPolynomial.X (v i)

theorem wordPolynomial_succ (r : ℕ) (v : Fin (r + 1) → α) :
    wordPolynomial (r + 1) v = wordPolynomial r (Fin.init v) * MvPolynomial.X (v (Fin.last r)) := by
  simp [wordPolynomial, Fin.prod_univ_castSucc, Fin.init_def]

/-- At output degree `n`, substitution of a word of length `r` acts
by the corresponding sequence of annihilators on the symmetric input
of degree `n + r`. -/
theorem polynomialOperator_word (n r : ℕ) (v : Fin r → α) (x : SectorProduct α) :
    (polynomialOperator (wordPolynomial r v) x n).val =
      annihilateWord n r v (x (n + r)).val := by
  induction r generalizing x with
  | zero => simp [wordPolynomial]
  | succ r ih =>
      rw [wordPolynomial_succ, map_mul, polynomialOperator_X]
      change (polynomialOperator (wordPolynomial r (Fin.init v)) (annihilator (v (Fin.last r)) x) n).val = _
      rw [ih]
      rfl

/-- Actual annihilation kernels are preserved by polynomial multiplication. -/
theorem polynomialOperator_mul_zero (f h : MvPolynomial α ℂ) (x : SectorProduct α)
    (hf : polynomialOperator f x = 0) : polynomialOperator (h * f) x = 0 := by
  rw [map_mul, Module.End.mul_apply, hf, map_zero]

/-- Actual annihilation kernels are preserved by fixed linear combinations. -/
theorem polynomialOperator_linearCombination_zero {ν : Type*} [Fintype ν]
    (f : ν → MvPolynomial α ℂ) (c : ν → ℂ) (x : SectorProduct α)
    (hf : ∀ k, polynomialOperator (f k) x = 0) :
    polynomialOperator (∑ k, c k • f k) x = 0 := by
  simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hf]

/-- Actual single-width input in the algebraic product of symmetric sectors. -/
def sectorEmbedding (N : ℕ) (x : symmetricSector (α := α) N) : SectorProduct α :=
  fun k => if h : k = N then h.symm ▸ x else 0

@[simp] theorem sectorEmbedding_same (N : ℕ) (x : symmetricSector (α := α) N) :
    sectorEmbedding N x N = x := by simp [sectorEmbedding]

@[simp] theorem wordPolynomial_vacuum (r : ℕ) (a₀ : α) :
    wordPolynomial r (fun _ => a₀) = MvPolynomial.X a₀ ^ r := by simp [wordPolynomial]

theorem polynomialOperator_word_sum_component {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α) (x : SectorProduct α) :
    (polynomialOperator (∑ k, c k • wordPolynomial r (v k)) x n).val =
      homogeneousTransverseOperator n r c v (x (n + r)).val := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
    polynomialOperator_word, homogeneousTransverseOperator]

/-- The normalized finite-sector operator is derived from literal polynomial
substitution; no operator-kernel identification is assumed. -/
theorem polynomialOperator_normal_form_component {κ : Type*} [Fintype κ]
    (n r : ℕ) (a₀ j : α) (c : κ → ℂ) (v : κ → Fin (r + 1) → α)
    (x : SectorProduct α) :
    (polynomialOperator (MvPolynomial.X a₀ ^ r * MvPolynomial.X j +
      ∑ k, c k • wordPolynomial (r + 1) (v k)) x n).val =
      normalFormOperator n r a₀ j c v (x (n + r + 1)).val := by
  rw [map_add, LinearMap.add_apply]
  change (polynomialOperator (MvPolynomial.X a₀ ^ r * MvPolynomial.X j) x n).val +
      (polynomialOperator (∑ k, c k • wordPolynomial (r + 1) (v k)) x n).val = _
  rw [polynomialOperator_word_sum_component, ← wordPolynomial_vacuum r a₀,
    map_mul, polynomialOperator_X]
  change (polynomialOperator (wordPolynomial r (fun _ => a₀)) (annihilator j x) n).val + _ = _
  rw [polynomialOperator_word]
  rfl

end
end AdditiveDichotomyRebuild.PolynomialAnnihilationBridge
