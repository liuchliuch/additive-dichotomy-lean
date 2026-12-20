import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherIncidence
import CFSG.FeitThompson.Representations.CentralSubgroupBoundsDegreeSquare

/-! The full augmentation is reducible under the original semilinear group. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open Module Matrix Representation
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

/-- An invariant incidence matrix has nonscalar induced action on the
full augmentation if a column has both off-diagonal entries zero and one. -/
theorem finrank_ne_full_polar_augmentation {G X W : Type*} [Group G]
    [Fintype X] [DecidableEq X] [Nonempty X] [MulAction G X]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) [IsIrreducible σ] (T : X → W)
    (heq : ∀ g : G, ∀ x : X, T (g • x)=σ g (T x))
    (hspan : Submodule.span ℂ (Set.range T)=⊤) (hzero : ∑ x, T x=0)
    (A : Matrix X X ℂ) (k : ℂ)
    (hA : ∀ g : G, ∀ x y : X, A (g • x) (g • y)=A x y)
    (hrow : ∀ x, ∑ y, A x y=k)
    (hcols : ∃ x y z : X, y≠x ∧ z≠x ∧ A y x=1 ∧ A z x=0) :
    (finrank ℂ W : ℤ) ≠ (Fintype.card X : ℤ)-1 := by
  classical
  intro hd
  let f := Fintype.linearCombination ℂ T
  let L : Module.End ℂ (X → ℂ) := A.mulVecLin
  have hf : Function.Surjective f := by rw [← LinearMap.range_eq_top,Fintype.range_linearCombination,hspan]
  have hf₁ : f (1 : X → ℂ)=0 := by
    rw [Fintype.linearCombination_apply]
    simpa using hzero
  have hfker := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,finrank_fintype_fun_eq_card] at hfker
  have h1 : (1 : X → ℂ) ≠ 0 := one_ne_zero
  have hK : f.ker=ℂ ∙ (1 : X → ℂ) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (by simpa [LinearMap.mem_ker] using hf₁)
    · rw [finrank_span_singleton h1]
      omega
  have hL1 : L (1 : X → ℂ)=k • (1 : X → ℂ) := by
    ext x
    change (∑ y, A x y*1)=k*1
    simpa using hrow x
  have hKL : f.ker ≤ (f.comp L).ker := by
    intro u hu
    rw [hK] at hu
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [LinearMap.mem_ker,LinearMap.comp_apply,map_smul,hL1,map_smul,map_smul,hf₁,smul_zero,smul_zero]
  let E := f.quotKerEquivOfSurjective hf
  let C : Module.End ℂ W := (f.ker.liftQ (f.comp L) hKL).comp E.symm.toLinearMap
  have hC (u : X → ℂ) : C (f u)=f (L u) := by
    change f.ker.liftQ (f.comp L) hKL (E.symm (f u))=_
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply,Submodule.liftQ_apply,LinearMap.comp_apply]
  let τ (g : G) (u : X → ℂ) : X → ℂ := fun x => u (g⁻¹ • x)
  have hfτ (g : G) (u : X → ℂ) : f (τ g u)=σ g (f u) := by
    simp only [f,Fintype.linearCombination_apply,map_sum,map_smul]
    calc
      ∑ x : X, u (g⁻¹ • x) • T x =
          ∑ x : X, u (g⁻¹ • (g • x)) • T (g • x) :=
        ((MulAction.toPerm g : Equiv.Perm X).bijective.sum_comp
          (fun x : X => u (g⁻¹ • x) • T x)).symm
      _ = ∑ x : X, u x • σ g (T x) := by simp only [inv_smul_smul,heq]
  have hLτ (g : G) (u : X → ℂ) : L (τ g u)=τ g (L u) := by
    ext x
    change (∑ y, A x y * u (g⁻¹ • y))=∑ y, A (g⁻¹ • x) y * u y
    calc
      _ = ∑ y : X, A x (g • y) * u (g⁻¹ • (g • y)) :=
        ((MulAction.toPerm g : Equiv.Perm X).bijective.sum_comp
          (fun y : X => A x y * u (g⁻¹ • y))).symm
      _ = _ := Finset.sum_congr rfl fun y _ => by
        rw [inv_smul_smul,← hA g (g⁻¹ • x) y,smul_inv_smul]
  have hcomm (g : G) : Commute C (σ g) := by
    apply LinearMap.ext
    intro w
    obtain ⟨u,rfl⟩ := hf w
    change C (σ g (f u))=σ g (C (f u))
    rw [← hfτ,hC,hLτ,hfτ,hC]
  obtain ⟨c,hc⟩ := CFSG.FeitThompson.Representation.IsIrreducible.exists_eq_smul_one_of_commute
    σ C hcomm
  obtain ⟨x,y,z,hy,hz,hxy,hxz⟩ := hcols
  let u : X → ℂ := Pi.single x 1
  have hmem : L u-c • u ∈ f.ker := by
    rw [LinearMap.mem_ker,map_sub,← hC,hc,map_smul]
    simp
  rw [hK] at hmem
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hmem
  have hLu (w : X) : L u w = A w x := by
    change (A *ᵥ Pi.single x 1) w=_
    rw [Matrix.mulVec_single_one,Matrix.col_apply]
  have ht₁ := congrFun ht y
  have ht₀ := congrFun ht z
  simp [u,Pi.single_eq_of_ne hy,hLu,hxy] at ht₁
  simp [u,Pi.single_eq_of_ne hz,hLu,hxz] at ht₀
  exact one_ne_zero (ht₁.symm.trans ht₀)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
