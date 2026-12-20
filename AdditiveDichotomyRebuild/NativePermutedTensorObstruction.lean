import AdditiveDichotomyRebuild.NativeDesignGLPrimitivityCoordinates

/-! The sum of the two local tensor-copy flips survives a permutation of the
two tensor factors. Both local factors may be arbitrary complex matrices. -/
namespace AdditiveDichotomyRebuild.NativePermutedTensorObstruction
open DesignCommutantGenerators FiniteMomentCommutant NativeDesignTensorIndecomposability
open NativeDesignGLTensorIndecomposability NativeDesignGLPrimitivity
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def rightSwap (p : (I × J) × (I × J)) : (I × J) × (I × J) :=
  ((p.1.1, p.2.2), (p.2.1, p.1.2))

@[simp] theorem rightSwap_involutive (p : (I × J) × (I × J)) :
    rightSwap (rightSwap p) = p := by cases p; rfl

def rightFlip : PairMatrix (I × J) := fun p q => if rightSwap p = q then 1 else 0

@[simp] theorem rightFlip_mul_apply (A : PairMatrix (I × J)) (p q) :
    ((rightFlip : PairMatrix (I × J)) * A) p q = A (rightSwap p) q := by
  simp [Matrix.mul_apply, rightFlip, ite_mul]

@[simp] theorem mul_rightFlip_apply (A : PairMatrix (I × J)) (p q) :
    (A * (rightFlip : PairMatrix (I × J))) p q = A p (rightSwap q) := by
  have he (r) : rightSwap r = q ↔ r = rightSwap q := by
    constructor <;> intro h
    · simpa using congrArg rightSwap h
    · rw [h, rightSwap_involutive]
  simp [Matrix.mul_apply, rightFlip, he, mul_ite]

def localFlipSum : PairMatrix (I × J) := partialFlip + rightFlip

theorem rightFlip_commutes_product (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (rightFlip : PairMatrix (I × J)) * tensorSquareMatrix (A ⊗ₖ B) =
      tensorSquareMatrix (A ⊗ₖ B) * (rightFlip : PairMatrix (I × J)) := by
  ext p q
  simp only [rightFlip_mul_apply, mul_rightFlip_apply, tensorSquareMatrix,
    Matrix.kroneckerMap_apply, rightSwap]
  ring

theorem localFlipSum_commutes_product (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    localFlipSum * tensorSquareMatrix (A ⊗ₖ B) = tensorSquareMatrix (A ⊗ₖ B) * localFlipSum := by
  simp only [localFlipSum, Matrix.add_mul, Matrix.mul_add,
    partialFlip_commutes_product, rightFlip_commutes_product]

/-- The physical factor swap interchanges the two local copy flips, so their
sum is invariant even though neither individual partial flip is invariant. -/
theorem localFlipSum_commutes_swap :
    (localFlipSum : PairMatrix (I × I)) * tensorSquareMatrix (flipMatrix : PairMatrix I) =
      tensorSquareMatrix (flipMatrix : PairMatrix I) * localFlipSum := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
  simp only [localFlipSum, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply,
    partialFlip_mul_apply, mul_partialFlip_apply, rightFlip_mul_apply, mul_rightFlip_apply,
    tensorSquareMatrix, flipMatrix, partialSwap, rightSwap, Prod.swap_prod_mk, Prod.ext_iff]
  simp [← ite_and, and_assoc, and_left_comm, and_comm, mul_comm, add_comm]

/-- Each matrix may independently swap the tensor factors. -/
def IsPermutedProduct (U : Matrix (I × I) (I × I) ℂ) : Prop :=
  ∃ A B : Matrix I I ℂ, U = A ⊗ₖ B ∨ U = (A ⊗ₖ B) * flipMatrix

theorem localFlipSum_commutes_permutedProduct (U : Matrix (I × I) (I × I) ℂ)
    (hU : IsPermutedProduct U) :
    localFlipSum * tensorSquareMatrix U = tensorSquareMatrix U * localFlipSum := by
  obtain ⟨A, B, h | h⟩ := hU
  · rw [h]; exact localFlipSum_commutes_product A B
  · rw [h, tensorSquareMatrix_mul]
    calc
      _ = (localFlipSum * tensorSquareMatrix (A ⊗ₖ B)) * tensorSquareMatrix flipMatrix := by
        rw [Matrix.mul_assoc]
      _ = (tensorSquareMatrix (A ⊗ₖ B) * localFlipSum) * tensorSquareMatrix flipMatrix := by
        rw [localFlipSum_commutes_product]
      _ = tensorSquareMatrix (A ⊗ₖ B) * (tensorSquareMatrix flipMatrix * localFlipSum) := by
        rw [Matrix.mul_assoc, localFlipSum_commutes_swap]
      _ = _ := by rw [Matrix.mul_assoc]

theorem localFlipSum_mem_pairCommutant {G : Type*} (ρ : G → Matrix (I × I) (I × I) ℂ)
    (hprod : ∀ g, IsPermutedProduct (ρ g)) : localFlipSum ∈ pairCommutant ρ :=
  fun g => localFlipSum_commutes_permutedProduct (ρ g) (hprod g)

/-- One off-diagonal local-flip entry already excludes the identity/full-flip
span, including the two-by-two tensor-factor case. -/
theorem localFlipSum_ne_identity_flip (i₀ i₁ : I) (hi : i₀ ≠ i₁)
    (j₀ j₁ : J) (hj : j₀ ≠ j₁) (x y : ℂ) :
    (localFlipSum : PairMatrix (I × J)) ≠ x • 1 + y • flipMatrix := by
  intro h
  have he := congrArg (fun M : PairMatrix (I × J) => M ((i₀,j₀),(i₁,j₁)) ((i₁,j₀),(i₀,j₁))) h
  simp [localFlipSum, partialFlip, partialSwap, rightFlip, rightSwap,
    flipMatrix, Prod.ext_iff, hi, hi.symm, hj, hj.symm] at he

/-- Two disjoint local-swap edges have a nonzero minor, provided one tensor
factor has at least three coordinates. This excludes every general dyad. -/
theorem localFlipSum_ne_identity_flip_dyad_left
    (i₀ i₁ i₂ : I) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (j₀ j₁ : J) (hj : j₀ ≠ j₁) (u v : PairVector (I × J)) (x y z : ℂ) :
    localFlipSum ≠ x • (1 : PairMatrix (I × J)) + y • flipMatrix + z • Matrix.vecMulVec u v := by
  intro h
  let p : (I × J) × (I × J) := ((i₀,j₀),(i₁,j₁))
  let q : (I × J) × (I × J) := ((i₀,j₀),(i₂,j₁))
  let r : (I × J) × (I × J) := ((i₁,j₀),(i₀,j₁))
  let t : (I × J) × (I × J) := ((i₂,j₀),(i₀,j₁))
  have hpr : z * Matrix.vecMulVec u v p r = 1 := by
    simpa [p,r,localFlipSum,partialFlip,partialSwap,rightFlip,rightSwap,Matrix.one_apply,
      flipMatrix,Prod.ext_iff,h01,h01.symm,hj,hj.symm,smul_eq_mul] using
      congrArg (fun M : PairMatrix (I × J) => M p r) h.symm
  have hqt : z * Matrix.vecMulVec u v q t = 1 := by
    simpa [q,t,localFlipSum,partialFlip,partialSwap,rightFlip,rightSwap,Matrix.one_apply,
      flipMatrix,Prod.ext_iff,h02,h02.symm,hj,hj.symm,smul_eq_mul] using
      congrArg (fun M : PairMatrix (I × J) => M q t) h.symm
  have hpt : z * Matrix.vecMulVec u v p t = 0 := by
    simpa [p,t,localFlipSum,partialFlip,partialSwap,rightFlip,rightSwap,Matrix.one_apply,
      flipMatrix,Prod.ext_iff,h01,h01.symm,h02,h02.symm,h12,h12.symm,hj,hj.symm,smul_eq_mul] using
      congrArg (fun M : PairMatrix (I × J) => M p t) h.symm
  have hqr : z * Matrix.vecMulVec u v q r = 0 := by
    simpa [q,r,localFlipSum,partialFlip,partialSwap,rightFlip,rightSwap,Matrix.one_apply,
      flipMatrix,Prod.ext_iff,h01,h01.symm,h02,h02.symm,h12,h12.symm,hj,hj.symm,smul_eq_mul] using
      congrArg (fun M : PairMatrix (I × J) => M q r) h.symm
  have hm := scaled_dyad_minor z u v p q r t
  rw [hpr,hqt,hpt,hqr] at hm
  norm_num at hm

variable [Nontrivial I]

theorem localFlipSum_not_mem_unitarySpan : (localFlipSum : PairMatrix (I × I)) ∉ unitarySpan := by
  intro h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  obtain ⟨a,b,hab⟩ := exists_pair_ne I
  apply localFlipSum_ne_identity_flip a b hab a b hab (c 0) (c 1)
  simpa [unitaryGenerators, Fin.sum_univ_two] using hc.symm

/-- The actual ambient-dimension threshold deliberately preserves the
four-dimensional alternating-tensor exception. -/
theorem localFlipSum_ne_identity_flip_dyad (hd : 5 ≤ Fintype.card (I × I))
    (u v : PairVector (I × I)) (x y z : ℂ) :
    localFlipSum ≠ x • (1 : PairMatrix (I × I)) + y • flipMatrix + z • Matrix.vecMulVec u v := by
  have hdI : 3 ≤ Fintype.card I := by
    rw [Fintype.card_prod] at hd
    nlinarith
  let e := indexEmbedding (ι := I) 3 hdI
  have he (a b : Fin 3) (h : a ≠ b) : e a ≠ e b := fun he => h (e.injective he)
  exact localFlipSum_ne_identity_flip_dyad_left (e 0) (e 1) (e 2)
    (he _ _ (by decide)) (he _ _ (by decide)) (he _ _ (by decide))
    (e 0) (e 1) (he _ _ (by decide)) u v x y z

theorem localFlipSum_not_mem_formSpan (hd : 5 ≤ Fintype.card (I × I)) (v : PairVector (I × I)) :
    localFlipSum ∉ formSpan v := by
  intro h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  apply localFlipSum_ne_identity_flip_dyad hd v (fun p => star (v p)) (c 0) (c 1) (c 2)
  change localFlipSum = c 0 • (1 : PairMatrix (I × I)) + c 1 • flipMatrix + c 2 • contraction v
  simpa only [formGenerators, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val, add_assoc] using hc.symm

end
end AdditiveDichotomyRebuild.NativePermutedTensorObstruction
