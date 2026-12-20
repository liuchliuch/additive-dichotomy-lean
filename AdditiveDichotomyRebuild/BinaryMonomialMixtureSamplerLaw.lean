import AdditiveDichotomyRebuild.BinaryAlgebraicBasisSamplingAlgorithm

/-! A single physical fair bit chooses between two actual finite-seed
programs. The law and its variation bound follow from a concrete head/tail
seed bijection, without an independence assumption. -/
namespace AdditiveDichotomyRebuild.BinaryMonomialMixtureSampler
open ComputationalBitModel DyadicSamplingApproximation BinaryProductBernoulliSampler
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def averageLaw {α : Type*} [Fintype α] (p q : FiniteLaw α) : FiniteLaw α where
  mass x := (p.mass x + q.mass x)/2
  nonneg x := div_nonneg (add_nonneg (p.nonneg x) (q.nonneg x)) (by norm_num)
  total := by rw [← Finset.sum_div,Finset.sum_add_distrib,p.total,q.total]; norm_num

theorem averageLaw_tv_le {α : Type*} [Fintype α] (p q p' q' : FiniteLaw α) :
    (averageLaw p q).tv (averageLaw p' q') ≤ (p.tv p' + q.tv q')/2 := by
  have hb (x : α) :
      |(averageLaw p q).mass x - (averageLaw p' q').mass x| ≤
        (|p.mass x - p'.mass x| + |q.mass x - q'.mass x|)/2 := by
    change |(p.mass x + q.mass x)/2 - (p'.mass x + q'.mass x)/2| ≤ _
    rw [show (p.mass x + q.mass x)/2 - (p'.mass x + q'.mass x)/2 =
      ((p.mass x-p'.mass x)+(q.mass x-q'.mass x))/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hb x)
  simp only [← Finset.sum_div,Finset.sum_add_distrib] at hs
  rw [FiniteLaw.tv_eq_half_l1,FiniteLaw.tv_eq_half_l1,FiniteLaw.tv_eq_half_l1]
  linarith

def flagSeedEquiv (k : ℕ) : Seed (k+1) ≃ Bool × Seed k where
  toFun s := (s 0,fun i => s i.succ)
  invFun s := Fin.cases s.1 s.2
  left_inv s := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv s := by ext i <;> rfl

theorem seedBits_flag (k : ℕ) (s : Seed (k+1)) :
    seedBits s = (flagSeedEquiv k s).1 :: seedBits (flagSeedEquiv k s).2 := by
  exact List.ofFn_succ

theorem outputLaw_flag {α : Type*} [Fintype α] (k : ℕ) (f₀ f₁ : Seed k → α) :
    outputLaw (k+1) (fun s => if (flagSeedEquiv k s).1 then f₁ (flagSeedEquiv k s).2
      else f₀ (flagSeedEquiv k s).2) = averageLaw (outputLaw k f₀) (outputLaw k f₁) := by
  apply FiniteLaw.ext
  intro x
  change (∑ s : Seed (k+1), if x = (if (flagSeedEquiv k s).1 then f₁ (flagSeedEquiv k s).2
      else f₀ (flagSeedEquiv k s).2) then 1/(2:ℝ)^(k+1) else 0) = _
  rw [← FiniteLaw.sum_equiv (flagSeedEquiv k).symm]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type,Fintype.sum_bool,
    Bool.false_eq_true,ite_false,ite_true]
  change (∑ s : Seed k, if x = f₁ s then 1/(2:ℝ)^(k+1) else 0) +
    (∑ s : Seed k, if x = f₀ s then 1/(2:ℝ)^(k+1) else 0) =
    ((∑ s : Seed k, if x = f₀ s then 1/(2:ℝ)^k else 0) +
      (∑ s : Seed k, if x = f₁ s then 1/(2:ℝ)^k else 0))/2
  have ht (a : Seed k → α) :
      (∑ s : Seed k, if x = a s then 1/(2:ℝ)^(k+1) else 0) =
        (∑ s : Seed k, if x = a s then 1/(2:ℝ)^k else 0)/2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp [pow_succ,div_mul_eq_div_div]
  rw [ht,ht]
  ring

theorem outputLaw_postprocess {α β : Type*} [Fintype α] [Fintype β]
    (k : ℕ) (f : Seed k → α) (g : α → β) :
    outputLaw k (fun s => g (f s)) = (outputLaw k f).map g := by
  apply FiniteLaw.ext
  intro y
  simp only [outputLaw,FiniteLaw.map_mass,seedLaw]
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have he (x : α) : (if y = g x then if x = f s then 1/(2:ℝ)^k else 0 else 0) =
      if x = f s then (if y = g (f s) then 1/(2:ℝ)^k else 0) else 0 := by
    by_cases hx : x = f s <;> simp [hx]
  simp_rw [he]
  simp

end
end AdditiveDichotomyRebuild.BinaryMonomialMixtureSampler
