import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUPairTrace

/-! Rank estimates for the odd part of the line Gram matrix restricted to
opposites of a unitary axis. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Cauchy–Schwarz on the nonzero Hermitian eigenvalues gives a lower
bound on rank from the two trace moments. -/
theorem hermitian_rank_trace_bound (A : Matrix X X ℂ) (hA : A.IsHermitian) :
    A.trace.re^2 ≤ (A.rank:ℝ)*(A*A).trace.re := by
  classical
  let e := hA.eigenvalues
  let s := Finset.univ.filter (fun i => e i ≠ 0)
  have hc : s.card=A.rank := by
    rw [hA.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  have h₁ : A.trace.re = ∑ i ∈ s, e i := by
    rw [hA.trace_eq_sum_eigenvalues,Complex.re_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases he : e i=0 <;> simp [← show e i=hA.eigenvalues i from rfl,he]
  have h₂ : (A*A).trace.re = ∑ i ∈ s, e i^2 := by
    let U := hA.eigenvectorUnitary
    let D : Matrix X X ℂ := Matrix.diagonal (fun i => (e i:ℂ))
    have hd : A = Unitary.conjStarAlgAut ℂ _ U D := hA.spectral_theorem
    rw [hd,←map_mul,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self,one_mul]
    change (D*D).trace.re = _
    rw [show D*D=Matrix.diagonal (fun i => (e i:ℂ)^2) by
      simp only [D,Matrix.diagonal_mul_diagonal,pow_two], Matrix.trace_diagonal,
      Complex.re_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases he : e i=0 <;> simp [he,←Complex.ofReal_pow]
  rw [h₁,h₂,←hc]
  exact sq_sum_le_card_mul_sum_sq

/-- The two trace moments imply the mixed-block rank bound. -/
theorem mixedBlocks_le_rank_of_moments (H : Matrix X X ℂ) (hH : H.IsHermitian)
    (a b : ℕ) (x : ℝ)
    (ht : H.trace.re=(a:ℝ)^2*(x-1))
    (hs : (H*H).trace.re=(a:ℝ)^2*((3:ℝ)/2*(x*(x-1))))
    (hxb : 3*(b:ℝ)*x=(a:ℝ)*(x-1)) (ha : 0 < a) (hpos : 0 < x*(x-1)) :
    2*a*b ≤ H.rank := by
  have hr := hermitian_rank_trace_bound H hH
  rw [ht,hs] at hr
  have hh : 0 < (a:ℝ)^2*((3:ℝ)/2*(x*(x-1))) := by positivity
  refine (Nat.cast_le (α := ℝ)).mp ?_
  push_cast
  apply (le_of_mul_le_mul_right ?_ hh)
  calc
    (2*(a:ℝ)*(b:ℝ))*((a:ℝ)^2*(3/2*(x*(x-1)))) = ((a:ℝ)^2*(x-1))^2 := by
      linear_combination (a:ℝ)^3*(x-1)*hxb
    _ ≤ _ := hr

/-- When the odd opposition adjacency has the two chart trace moments,
the compressed Gram coefficient `xI-C` has at least the dimension of
both mixed eigenspace blocks. -/
theorem odd_opposition_rank_bound (C : Matrix X X ℂ) (hC : C.IsHermitian)
    (a b : ℕ) (x : ℝ) (hχ : (Fintype.card X:ℝ)=(a:ℝ)^2)
    (hχ₁ : C.trace.re=(a:ℝ)^2)
    (hχ₂ : (C*C).trace.re=(a:ℝ)^2*((x^2+x)/2))
    (hxb : 3*(b:ℝ)*x=(a:ℝ)*(x-1)) (ha : 0 < a) (hpos : 0 < x*(x-1)) :
    2*a*b ≤ ((x:ℂ) • (1:Matrix X X ℂ)-C).rank := by
  let H : Matrix X X ℂ := (x:ℂ) • (1:Matrix X X ℂ)-C
  have hH : H.IsHermitian := by
    change ((x:ℂ) • (1:Matrix X X ℂ)-C)ᴴ = _
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,hC]
    simp [H]
  have ht : H.trace.re=(a:ℝ)^2*(x-1) := by
    simp only [H,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Complex.sub_re]
    rw [show ((x:ℂ)*(Fintype.card X:ℂ)).re=x*(Fintype.card X:ℝ) by norm_cast, hχ,hχ₁]
    ring
  have hs : (H*H).trace.re=(a:ℝ)^2*((3:ℝ)/2*(x*(x-1))) := by
    simp only [H,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
      Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im, Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero]
    rw [hχ,hχ₁,hχ₂]
    ring
  exact mixedBlocks_le_rank_of_moments H hH a b x ht hs hxb ha hpos

/-- A matrix whose doubled entries minus the all-ones matrix have scalar
square has no `x` eigenvectors in the augmentation subspace. -/
theorem even_opposition_augmentation_injective (C : Matrix X X ℂ) (x : ℂ) (hx : x ≠ 0)
    (hD : let D := (2:ℂ) • C - rankThreeAllOnes X
      D*D = x^2 • (1:Matrix X X ℂ))
    (v : X → ℂ) (hv : ∑ i, v i=0)
    (he : (x • (1:Matrix X X ℂ)-C) *ᵥ v=0) : v=0 := by
  let D := (2:ℂ) • C - rankThreeAllOnes X
  have hJ : rankThreeAllOnes X *ᵥ v=0 := by
    ext i
    simp [Matrix.mulVec,dotProduct,rankThreeAllOnes,hv]
  have hc : C *ᵥ v = x • v := by
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at he
    exact he.symm
  have hd : D *ᵥ v = (2*x) • v := by
    rw [show D = (2:ℂ) • C - rankThreeAllOnes X from rfl,
      Matrix.sub_mulVec,Matrix.smul_mulVec,hJ,sub_zero,hc,smul_smul]
  have hsq : (2*x)^2 • v = x^2 • v := by
    calc
      _ = D *ᵥ (D *ᵥ v) := by rw [hd,Matrix.mulVec_smul,hd,smul_smul,pow_two]
      _ = _ := by rw [Matrix.mulVec_mulVec,show D*D=x^2 • (1:Matrix X X ℂ) from hD,
        Matrix.smul_mulVec,Matrix.one_mulVec]
  have h : (3*x^2) • v=0 := by
    rw [show 3*x^2=(2*x)^2-x^2 by ring,sub_smul,hsq,sub_self]
  exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hx))

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
