import AdditiveDichotomyRebuild.NativeTetrahedralOddGaugeFusion

/-! Rectangular gauge intertwiners descend to literal zero-gauge
compressions, including the cubic action with nonzero diagonal entry. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics Matrix
open OneSitePauliAlgebra (pauliZ)
open scoped Matrix Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def gaugeZeroRect (M : Matrix (Bit × I) (Bit × J) ℂ) : Matrix I J ℂ :=
  fun x y => M (0,x) (0,y)

private theorem gaugeZ_diagonal (I : Type*) [DecidableEq I] :
    pauliZ ⊗ₖ (1 : Matrix I I ℂ) =
      Matrix.diagonal (fun b : Bit × I => if b.1=0 then (1:ℂ) else -1) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [Matrix.kronecker_apply,Matrix.one_apply,Matrix.diagonal_apply]
  by_cases h : x=y
  · subst y
    fin_cases a <;> fin_cases b <;> simp [pauliZ]
  · simp [h]

theorem gaugeRect_offDiagonal_eq_zero (M : Matrix (Bit × I) (Bit × J) ℂ)
    (h : (pauliZ ⊗ₖ (1 : Matrix I I ℂ)) * M = M * (pauliZ ⊗ₖ (1 : Matrix J J ℂ)))
    (x : I) (y : J) {a b : Bit} (hab : a ≠ b) : M (a,x) (b,y)=0 := by
  rw [gaugeZ_diagonal, gaugeZ_diagonal] at h
  have he := congrArg (fun N : Matrix (Bit × I) (Bit × J) ℂ => N (a,x) (b,y)) h
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  fin_cases a <;> fin_cases b <;> norm_num at hab
  all_goals norm_num at he
  all_goals norm_num
  all_goals first | linear_combination he/2 | linear_combination -he/2

/-- A preserved diagonal entry of the small gauge factor cancels in
the true rectangular logical intertwiner. -/
theorem gaugeZeroRect_intertwines (M : Matrix (Bit × I) (Bit × J) ℂ)
    (hZ : (pauliZ ⊗ₖ (1 : Matrix I I ℂ)) * M = M * (pauliZ ⊗ₖ (1 : Matrix J J ℂ)))
    (C : UnaryMatrix) (hC : C 0 0 ≠ 0) (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (h : (C ⊗ₖ A) * M = M * (C ⊗ₖ B)) :
    A * gaugeZeroRect M = gaugeZeroRect M * B := by
  ext x y
  have he := congrArg (fun N : Matrix (Bit × I) (Bit × J) ℂ => N (0,x) (0,y)) h
  have hz₁ (i : I) : M (1,i) (0,y)=0 :=
    gaugeRect_offDiagonal_eq_zero M hZ i y (by decide)
  have hz₂ (j : J) : M (0,x) (1,j)=0 :=
    gaugeRect_offDiagonal_eq_zero M hZ x j (by decide)
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.kronecker_apply,
    hz₁,hz₂,mul_zero,zero_mul,Finset.sum_const_zero,add_zero] at he
  change (∑ i, A x i*M (0,i) (0,y)) = ∑ j, M (0,x) (0,j)*B j y
  apply mul_left_cancel₀ hC
  simpa only [Finset.mul_sum] using (show C 0 0 * (∑ i, A x i*M (0,i) (0,y)) =
      C 0 0 * (∑ j, M (0,x) (0,j)*B j y) by
    rw [Finset.mul_sum, Finset.mul_sum]
    convert he using 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring)

/-- Full column injectivity descends to the zero-gauge components
because the off-diagonal gauge blocks vanish. -/
theorem gaugeZeroRect_mulVec_injective (M : Matrix (Bit × I) (Bit × J) ℂ)
    (hZ : (pauliZ ⊗ₖ (1 : Matrix I I ℂ)) * M = M * (pauliZ ⊗ₖ (1 : Matrix J J ℂ)))
    (hM : Function.Injective M.mulVec) : Function.Injective (gaugeZeroRect M).mulVec := by
  let injectZero (v : J→ℂ) : (Bit×J)→ℂ := fun t => if t.1=0 then v t.2 else 0
  intro v w he
  have h (t : J→ℂ) (b : Bit) (x : I) :
      M.mulVec (injectZero t) (b,x) = if b=0 then (gaugeZeroRect M).mulVec t x else 0 := by
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,injectZero]
    fin_cases b
    · simp [gaugeZeroRect]
    · simp [gaugeRect_offDiagonal_eq_zero M hZ _ _ (by decide : (1:Bit)≠0)]
  have hvec : M.mulVec (injectZero v) = M.mulVec (injectZero w) := by
    funext t
    rcases t with ⟨b,x⟩
    rw [h,h,he]
  funext j
  exact congrFun (hM hvec) (0,j)

end
end AdditiveDichotomyRebuild.NativeTetrahedral
