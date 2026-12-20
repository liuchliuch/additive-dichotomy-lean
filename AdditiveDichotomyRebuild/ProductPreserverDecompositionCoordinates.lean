import AdditiveDichotomyRebuild.LocalAdjointProductRigidity

/-! Product vectors with nonzero vacuum coordinate are determined by their
vacuum and single-site coordinates. These literal coordinate identities
avoid any projective-variety or local-constancy assumption. -/
namespace AdditiveDichotomyRebuild.ProductPreserverDecomposition

open GateSemantics PortTensorFactorization
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

def vacuum (n : ℕ) : Bits n := fun _ => 0
def single {n : ℕ} (i : Fin n) : Bits n := Function.update (vacuum n) i 1

theorem tensorState_single {n : ℕ} (v : Fin n → UnaryState) (i : Fin n) :
    tensorState v (single i) = v i 1 * ∏ j ∈ Finset.univ.erase i, v j 0 := by
  classical
  unfold tensorState
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [single,Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hj
  simp [Function.update_of_ne hj,vacuum]

theorem tensorState_vacuum {n : ℕ} (v : Fin n → UnaryState) (i : Fin n) :
    tensorState v (vacuum n) = v i 0 * ∏ j ∈ Finset.univ.erase i, v j 0 := by
  classical
  exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm

theorem product_single_ratio {n : ℕ} (v : Fin n → UnaryState) (c : ℂ)
    (hn : c * tensorState v (vacuum n) ≠ 0) (i : Fin n) :
    (c * tensorState v (single i)) / (c * tensorState v (vacuum n)) = v i 1 / v i 0 := by
  classical
  have hc : c ≠ 0 := (mul_ne_zero_iff.mp hn).1
  have hv : v i 0 ≠ 0 := by
    have h := (mul_ne_zero_iff.mp hn).2
    rw [tensorState_vacuum v i] at h
    exact (mul_ne_zero_iff.mp h).1
  have hp : (∏ j ∈ Finset.univ.erase i, v j 0) ≠ 0 := by
    have h := (mul_ne_zero_iff.mp hn).2
    rw [tensorState_vacuum v i] at h
    exact (mul_ne_zero_iff.mp h).2
  rw [tensorState_single,tensorState_vacuum v i]
  field_simp

theorem product_coordinate_ratio {n : ℕ} (v : Fin n → UnaryState) (c : ℂ)
    (hn : c * tensorState v (vacuum n) ≠ 0) (x : Bits n) :
    c * tensorState v x = (c * tensorState v (vacuum n)) * ∏ i, (v i (x i) / v i 0) := by
  classical
  have hp : (∏ i, v i 0) ≠ 0 := (mul_ne_zero_iff.mp hn).2
  simp only [tensorState,vacuum,Finset.prod_div_distrib]
  field_simp

/-- Equality of the vacuum and n single-site amplitudes determines every
amplitude of a product vector on the nonzero-vacuum chart. -/
theorem product_eq_of_vacuum_single {n : ℕ} {ψ φ : State n}
    (hψ : ∃ (c : ℂ) (v : Fin n → UnaryState), ψ = c • tensorState v)
    (hφ : ∃ (c : ℂ) (v : Fin n → UnaryState), φ = c • tensorState v)
    (hn : ψ (vacuum n) ≠ 0)
    (hzero : ψ (vacuum n) = φ (vacuum n))
    (hsingle : ∀ i, ψ (single i) = φ (single i)) : ψ = φ := by
  classical
  obtain ⟨c,v,rfl⟩ := hψ
  obtain ⟨d,w,rfl⟩ := hφ
  change c * tensorState v (vacuum n) ≠ 0 at hn
  change c * tensorState v (vacuum n) = d * tensorState w (vacuum n) at hzero
  have hn' : d * tensorState w (vacuum n) ≠ 0 := hzero ▸ hn
  have hv (i : Fin n) : v i 0 ≠ 0 := by
    have h := (mul_ne_zero_iff.mp hn).2
    rw [tensorState_vacuum v i] at h
    exact (mul_ne_zero_iff.mp h).1
  have hw (i : Fin n) : w i 0 ≠ 0 := by
    have h := (mul_ne_zero_iff.mp hn').2
    rw [tensorState_vacuum w i] at h
    exact (mul_ne_zero_iff.mp h).1
  have hratio (i : Fin n) : v i 1 / v i 0 = w i 1 / w i 0 := by
    rw [← product_single_ratio v c hn i,← product_single_ratio w d hn' i,hzero]
    exact congrArg (fun z : ℂ => z / (d * tensorState w (vacuum n))) (hsingle i)
  funext x
  change c * tensorState v x = d * tensorState w x
  rw [product_coordinate_ratio v c hn,product_coordinate_ratio w d hn',hzero]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hb : x i = 0 ∨ x i = 1 := (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (x i)
  rcases hb with hb | hb
  · simp [hb,hv i,hw i]
  · simpa only [hb] using hratio i

end
end AdditiveDichotomyRebuild.ProductPreserverDecomposition
