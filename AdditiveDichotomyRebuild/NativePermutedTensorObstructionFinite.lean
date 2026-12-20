import AdditiveDichotomyRebuild.NativePermutedTensorObstruction

/-! Uniform tensor factors over an arbitrary finite site set. The actual sum
of all local copy flips is invariant under arbitrary site permutations. -/
namespace AdditiveDichotomyRebuild.NativePermutedTensorObstructionFinite
open DesignCommutantGenerators FiniteMomentCommutant NativeDesignTensorIndecomposability
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

section Permutations
variable {α : Type*} [Fintype α] [DecidableEq α]

def permMatrix (e : Equiv.Perm α) : Matrix α α ℂ := fun p q => if e p = q then 1 else 0

@[simp] theorem permMatrix_mul_apply (e : Equiv.Perm α) (A : Matrix α α ℂ) (p q : α) :
    (permMatrix e * A) p q = A (e p) q := by
  simp [Matrix.mul_apply, permMatrix, ite_mul]

@[simp] theorem mul_permMatrix_apply (e : Equiv.Perm α) (A : Matrix α α ℂ) (p q : α) :
    (A * permMatrix e) p q = A p (e.symm q) := by
  simp [Matrix.mul_apply, permMatrix, ← e.eq_symm_apply, mul_ite]

theorem permMatrix_mul (e f : Equiv.Perm α) :
    permMatrix e * permMatrix f = permMatrix (e.trans f) := by
  ext p q
  simp only [permMatrix_mul_apply, permMatrix, Equiv.trans_apply]

theorem tensorSquare_permMatrix (e : Equiv.Perm α) :
    tensorSquareMatrix (permMatrix e) = permMatrix (e.prodCongr e) := by
  ext p q
  by_cases h : e p.1 = q.1 <;> by_cases k : e p.2 = q.2 <;>
    simp [tensorSquareMatrix, permMatrix, Prod.ext_iff, h, k]
end Permutations

variable {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]
abbrev Config := S → D

def swapAt (i : S) (p : Config (S := S) (D := D) × Config (S := S) (D := D)) :=
  ((fun k => if k = i then p.2 k else p.1 k),
   (fun k => if k = i then p.1 k else p.2 k))

@[simp] theorem swapAt_involutive (i : S) (p : Config (S := S) (D := D) × Config (S := S) (D := D)) :
    swapAt i (swapAt i p) = p := by
  apply Prod.ext <;> funext k <;> by_cases h : k = i <;> simp [swapAt, h]

def swapAtEquiv (i : S) : Equiv.Perm (Config (S := S) (D := D) × Config (S := S) (D := D)) where
  toFun := swapAt i
  invFun := swapAt i
  left_inv := swapAt_involutive i
  right_inv := swapAt_involutive i

def localFlip (i : S) : PairMatrix (Config (S := S) (D := D)) := permMatrix (swapAtEquiv i)
def flipSum : PairMatrix (Config (S := S) (D := D)) := ∑ i : S, localFlip i

def tensorFactors (A : S → Matrix D D ℂ) : Matrix (Config (S := S) (D := D)) (Config (S := S) (D := D)) ℂ :=
  fun p q => ∏ i, A i (p i) (q i)

def reindexEquiv (σ : Equiv.Perm S) : Equiv.Perm (Config (S := S) (D := D)) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by funext k; simp
  right_inv x := by funext k; simp

def sitePermutation (σ : Equiv.Perm S) : Matrix (Config (S := S) (D := D)) (Config (S := S) (D := D)) ℂ :=
  permMatrix (reindexEquiv σ)

theorem localFlip_commutes_tensorFactors (i : S) (A : S → Matrix D D ℂ) :
    localFlip i * tensorSquareMatrix (tensorFactors A) =
      tensorSquareMatrix (tensorFactors A) * localFlip i := by
  ext p q
  simp only [localFlip, permMatrix_mul_apply, mul_permMatrix_apply]
  change (∏ k, A k ((swapAt i p).1 k) (q.1 k)) * (∏ k, A k ((swapAt i p).2 k) (q.2 k)) =
    (∏ k, A k (p.1 k) ((swapAt i q).1 k)) * (∏ k, A k (p.2 k) ((swapAt i q).2 k))
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  by_cases h : k = i <;> simp [swapAt, h, mul_comm]

theorem flipSum_commutes_tensorFactors (A : S → Matrix D D ℂ) :
    flipSum * tensorSquareMatrix (tensorFactors A) = tensorSquareMatrix (tensorFactors A) * flipSum := by
  simp only [flipSum, Matrix.sum_mul, Matrix.mul_sum, localFlip_commutes_tensorFactors]

/-- Relabeling the sites permutes the actual local flip operators. -/
theorem localFlip_sitePermutation (i : S) (σ : Equiv.Perm S) :
    localFlip (D := D) i * tensorSquareMatrix (sitePermutation (D := D) σ) =
      tensorSquareMatrix (sitePermutation (D := D) σ) * localFlip (σ.symm i) := by
  simp only [localFlip, sitePermutation, tensorSquare_permMatrix, permMatrix_mul]
  congr 1
  apply Equiv.ext
  intro p
  apply Prod.ext <;> funext k
  · change (if σ k = i then p.2 (σ k) else p.1 (σ k)) =
      (if k = σ.symm i then p.2 (σ k) else p.1 (σ k))
    simp only [Equiv.eq_symm_apply]
  · change (if σ k = i then p.1 (σ k) else p.2 (σ k)) =
      (if k = σ.symm i then p.1 (σ k) else p.2 (σ k))
    simp only [Equiv.eq_symm_apply]

theorem flipSum_commutes_sitePermutation (σ : Equiv.Perm S) :
    flipSum (D := D) * tensorSquareMatrix (sitePermutation σ) =
      tensorSquareMatrix (sitePermutation σ) * flipSum := by
  simp only [flipSum, Matrix.sum_mul, Matrix.mul_sum, localFlip_sitePermutation]
  exact Equiv.sum_comp σ.symm (fun i => tensorSquareMatrix (sitePermutation (D := D) σ) * localFlip i)

/-- A different site permutation and different unary factors are allowed for
every matrix. Invertibility of the factors is not needed for the obstruction. -/
def IsPermutedTensor (U : Matrix (Config (S := S) (D := D)) (Config (S := S) (D := D)) ℂ) : Prop :=
  ∃ A : S → Matrix D D ℂ, ∃ σ : Equiv.Perm S, U = tensorFactors A * sitePermutation σ

theorem flipSum_commutes_permutedTensor
    (U : Matrix (Config (S := S) (D := D)) (Config (S := S) (D := D)) ℂ) (hU : IsPermutedTensor U) :
    flipSum * tensorSquareMatrix U = tensorSquareMatrix U * flipSum := by
  obtain ⟨A,σ,rfl⟩ := hU
  rw [tensorSquareMatrix_mul]
  calc
    _ = (flipSum * tensorSquareMatrix (tensorFactors A)) * tensorSquareMatrix (sitePermutation σ) := by
      rw [Matrix.mul_assoc]
    _ = (tensorSquareMatrix (tensorFactors A) * flipSum) * tensorSquareMatrix (sitePermutation σ) := by
      rw [flipSum_commutes_tensorFactors]
    _ = tensorSquareMatrix (tensorFactors A) * (tensorSquareMatrix (sitePermutation σ) * flipSum) := by
      rw [Matrix.mul_assoc, flipSum_commutes_sitePermutation]
    _ = _ := by rw [Matrix.mul_assoc]

theorem flipSum_mem_pairCommutant {G : Type*}
    (ρ : G → Matrix (Config (S := S) (D := D)) (Config (S := S) (D := D)) ℂ)
    (hp : ∀ g, IsPermutedTensor (ρ g)) : flipSum ∈ pairCommutant ρ :=
  fun g => flipSum_commutes_permutedTensor (ρ g) (hp g)

/-- Every nontrivial one-site swap contributes exactly one to the sum. -/
theorem flipSum_swapAt_entry (p : Config (S := S) (D := D) × Config (S := S) (D := D))
    (i : S) (hi : p.1 i ≠ p.2 i) : flipSum p (swapAt i p) = 1 := by
  change (∑ k : S, localFlip k) p (swapAt i p) = 1
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [localFlip, permMatrix, swapAtEquiv]
  · intro j _ hji
    have hn : swapAt j p ≠ swapAt i p := by
      intro h
      have he := congrArg (fun q => q.1 i) h
      exact hi (by simpa [swapAt, Ne.symm hji] using he)
    simp [localFlip, permMatrix, swapAtEquiv, hn]
  · simp

/-- The sum has an entry outside both the identity and full-swap supports. -/
theorem flipSum_not_mem_unitarySpan [Nontrivial S] [Nontrivial D] :
    (flipSum : PairMatrix (Config (S := S) (D := D))) ∉ unitarySpan := by
  intro h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  have heq : c 0 • (1 : PairMatrix (Config (S := S) (D := D))) + c 1 • flipMatrix = flipSum := by
    simpa [unitaryGenerators, Fin.sum_univ_two] using hc
  obtain ⟨i,j,hij⟩ := exists_pair_ne S
  obtain ⟨a,b,hab⟩ := exists_pair_ne D
  let p : Config (S := S) (D := D) × Config (S := S) (D := D) := (fun _ => a, fun _ => b)
  have hentry : flipSum p (swapAt i p) = 1 := flipSum_swapAt_entry p i hab
  have hne : p ≠ swapAt i p := by
    intro h
    have he := congrArg (fun q => q.1 i) h
    exact hab (by simpa [p,swapAt] using he)
  have hswap : p.swap ≠ swapAt i p := by
    intro h
    have he := congrArg (fun q => q.1 j) h
    exact hab.symm (by simpa [p,swapAt,hij.symm] using he)
  have he := congrArg (fun M : PairMatrix (Config (S := S) (D := D)) => M p (swapAt i p)) heq
  simp [flipMatrix, hne, hswap, hentry] at he

end
end AdditiveDichotomyRebuild.NativePermutedTensorObstructionFinite
