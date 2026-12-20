import AdditiveDichotomyRebuild.NativeDesignPrimitivity
import AdditiveDichotomyRebuild.NativeDesignGLTensorIndecomposabilityCoordinates

/-! General rank-one obstruction for the block selector, without a Hermitian
outer-product assumption. This survives arbitrary invertible coordinates. -/
namespace AdditiveDichotomyRebuild.NativeDesignGLPrimitivity
open DesignCommutantGenerators FiniteMomentCommutant NativeDesignTensorIndecomposability
open NativeDesignPrimitivity NativeDesignGLTensorIndecomposability
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

omit [Fintype ι] [DecidableEq ι] in
theorem scaled_dyad_minor (z : ℂ) (u v : PairVector ι) (p q r s : ι × ι) :
    (z * Matrix.vecMulVec u v p r) * (z * Matrix.vecMulVec u v q s) =
      (z * Matrix.vecMulVec u v p s) * (z * Matrix.vecMulVec u v q r) := by
  simp only [Matrix.vecMulVec, Matrix.of_apply]
  ring

theorem selector_relation_flip_coefficient_dyad (label : ι → β)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u v : PairVector ι) (x y z : ℂ)
    (h : x • (1 : PairMatrix ι) + y • flipMatrix + z • Matrix.vecMulVec u v = blockSelector label) :
    y = 0 := by
  have h₁ : z * Matrix.vecMulVec u v (i, j) (j, i) = -y := by
    have he := congrArg (fun M : PairMatrix ι => M (i, j) (j, i)) h
    simp [ flipMatrix, blockSelector_apply, Prod.ext_iff,
      hij, hij.symm, smul_eq_mul] at he
    linear_combination he
  have h₂ : z * Matrix.vecMulVec u v (i, k) (k, i) = -y := by
    have he := congrArg (fun M : PairMatrix ι => M (i, k) (k, i)) h
    simp [ flipMatrix, blockSelector_apply, Prod.ext_iff,
      hik, hik.symm, smul_eq_mul] at he
    linear_combination he
  have h₃ : z * Matrix.vecMulVec u v (i, j) (k, i) = 0 := by
    simpa [Matrix.one_apply, flipMatrix, blockSelector_apply, Prod.ext_iff,
      hij, hij.symm, hik, hik.symm, hjk, hjk.symm, smul_eq_mul] using
      congrArg (fun M : PairMatrix ι => M (i, j) (k, i)) h
  have h₄ : z * Matrix.vecMulVec u v (i, k) (j, i) = 0 := by
    simpa [Matrix.one_apply, flipMatrix, blockSelector_apply, Prod.ext_iff,
      hij, hij.symm, hik, hik.symm, hjk, hjk.symm, smul_eq_mul] using
      congrArg (fun M : PairMatrix ι => M (i, k) (j, i)) h
  have he := scaled_dyad_minor z u v (i, j) (i, k) (j, i) (k, i)
  rw [h₁, h₂, h₃, h₄] at he
  have hy : y * y = 0 := by simpa using he
  exact (mul_self_eq_zero.mp hy)

/-- Three distinct coordinates and a genuine split obstruct any general dyad. -/
theorem blockSelector_ne_identity_flip_dyad (label : ι → β)
    (hd : 3 ≤ Fintype.card ι) (hsplit : ∃ i j, label i ≠ label j)
    (u v : PairVector ι) (x y z : ℂ) :
    blockSelector label ≠ x • (1 : PairMatrix ι) + y • flipMatrix +
      z • Matrix.vecMulVec u v := by
  intro h
  have hh := h.symm
  let e := indexEmbedding (ι := ι) 3 hd
  have he (a b : Fin 3) (hab : a ≠ b) : e a ≠ e b := fun h => hab (e.injective h)
  have hy : y = 0 := selector_relation_flip_coefficient_dyad label (e 0) (e 1) (e 2)
    (he _ _ (by decide)) (he _ _ (by decide)) (he _ _ (by decide)) u v x y z hh
  rw [hy, zero_smul, add_zero] at hh
  obtain ⟨i, j, hij⟩ := hsplit
  have hne : i ≠ j := fun h => hij (congrArg label h)
  have hdiag (a : ι) : z * Matrix.vecMulVec u v (a, a) (a, a) = 1 - x := by
    have h := congrArg (fun M : PairMatrix ι => M (a, a) (a, a)) hh
    simp [ blockSelector_apply, smul_eq_mul] at h
    linear_combination h
  have ho₁ : z * Matrix.vecMulVec u v (i, i) (j, j) = 0 := by
    simpa [Matrix.one_apply, blockSelector_apply, Prod.ext_iff, hne, hne.symm,
      smul_eq_mul] using congrArg (fun M : PairMatrix ι => M (i, i) (j, j)) hh
  have ho₂ : z * Matrix.vecMulVec u v (j, j) (i, i) = 0 := by
    simpa [Matrix.one_apply, blockSelector_apply, Prod.ext_iff, hne, hne.symm,
      smul_eq_mul] using congrArg (fun M : PairMatrix ι => M (j, j) (i, i)) hh
  have hminor := scaled_dyad_minor z u v (i, i) (j, j) (i, i) (j, j)
  rw [hdiag, hdiag, ho₁, ho₂] at hminor
  have hx : x = 1 := by
    have hz : (1 - x) * (1 - x) = 0 := by simpa using hminor
    exact (sub_eq_zero.mp (mul_self_eq_zero.mp hz)).symm
  rw [hx, one_smul] at hh
  have hp : z * Matrix.vecMulVec u v (i, j) (i, j) = -1 := by
    have h := congrArg (fun M : PairMatrix ι => M (i, j) (i, j)) hh
    simp [ blockSelector_apply, hij, smul_eq_mul] at h
    linear_combination h
  have hq : z * Matrix.vecMulVec u v (j, i) (j, i) = -1 := by
    have h := congrArg (fun M : PairMatrix ι => M (j, i) (j, i)) hh
    simp [ blockSelector_apply, hij.symm, smul_eq_mul] at h
    linear_combination h
  have hpq : z * Matrix.vecMulVec u v (i, j) (j, i) = 0 := by
    simpa [Matrix.one_apply, blockSelector_apply, Prod.ext_iff, hne, hne.symm,
      smul_eq_mul] using congrArg (fun M : PairMatrix ι => M (i, j) (j, i)) hh
  have hqp : z * Matrix.vecMulVec u v (j, i) (i, j) = 0 := by
    simpa [Matrix.one_apply, blockSelector_apply, Prod.ext_iff, hne, hne.symm,
      smul_eq_mul] using congrArg (fun M : PairMatrix ι => M (j, i) (i, j)) hh
  have hminor' := scaled_dyad_minor z u v (i, j) (j, i) (i, j) (j, i)
  rw [hp, hq, hpq, hqp] at hminor'
  norm_num at hminor'

end
end AdditiveDichotomyRebuild.NativeDesignGLPrimitivity
