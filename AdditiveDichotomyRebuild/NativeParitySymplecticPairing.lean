import AdditiveDichotomyRebuild.NativeParitySymplecticRefinements
import CFSG.ClassicalGroups.Alternating.Transvections

/-! Over the binary field the full symplectic group determines its
nondegenerate invariant pairing. Its transvections recover each polar
functional from its kernel. -/
namespace AdditiveDichotomyRebuild.NativeParitySymplecticRefinements

open NativeBinaryGLCocycle NativeParityOrthogonalGraph QuadraticMap
open CFSG.ClassicalGroups.Alternating CFSG.LocalAnalysis.ComponentInitial
open CFSG.GroupTheory.GLnTwoSplitting (two_add_self)

noncomputable section
set_option backward.isDefEq.respectTransparency false

def hyperbolicSymplectic (d : ℕ) : Subgroup (HyperbolicLinear d) where
  carrier := {g | ∀ x y, polar (hyperbolicForm d) (g x) (g y) = polar (hyperbolicForm d) x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x y
    change polar (hyperbolicForm d) (g (h x)) (g (h y)) = polar (hyperbolicForm d) x y
    exact (hg _ _).trans (hh _ _)
  inv_mem' := by
    intro g hg x y
    have he := hg (g.symm x) (g.symm y)
    change polar (hyperbolicForm d) (g.symm x) (g.symm y) = polar (hyperbolicForm d) x y
    simpa only [LinearEquiv.apply_symm_apply] using he.symm

theorem hyperbolicOrthogonal_le_symplectic (d : ℕ) :
    hyperbolicOrthogonal d ≤ hyperbolicSymplectic d := by
  intro g hg x y
  have h := (mem_hyperbolicOrthogonal_iff g).mp hg
  simp only [polar, ← g.map_add, h]

theorem polar_hyperbolicForm_alternating (d : ℕ) :
    (polarBilin (hyperbolicForm d)).IsAlt := by
  intro x
  rw [polarBilin_apply_apply, polar, two_add_self, map_zero, sub_sub, two_add_self, sub_zero]

theorem invariant_binary_pairing_eq_polar {d : ℕ}
    (C : LinearMap.BilinForm (ZMod 2) (HyperbolicSpace d))
    (hC : C.Nondegenerate)
    (hInv : ∀ (g : hyperbolicSymplectic d) x y, C (g.val x) (g.val y) = C x y) :
    C = polarBilin (hyperbolicForm d) := by
  let B := polarBilin (hyperbolicForm d)
  have hB := polar_hyperbolicForm_alternating d
  have hnd := polar_hyperbolicForm_nondegenerate d
  apply LinearMap.ext₂
  intro x u
  by_cases hu : u = 0
  · simp [hu]
  let T := symplecticTransvection B hB u 1
  have hT : T.toLinearEquiv ∈ hyperbolicSymplectic d := by
    intro a b
    simp only [← polarBilin_apply_apply]
    exact mem_bilinIsometryGroup.mp (symplecticTransvection_mem_bilinIsometryGroup hB u 1) a b
  have hact (a b : HyperbolicSpace d) :
      C (a + B a u • u) (b + B b u • u) = C a b := by
    have h := hInv ⟨T.toLinearEquiv,hT⟩ a b
    change C ((T : HyperbolicSpace d →ₗ[ZMod 2] HyperbolicSpace d) a)
      ((T : HyperbolicSpace d →ₗ[ZMod 2] HyperbolicSpace d) b) = C a b at h
    simpa only [T,symplecticTransvection_apply,one_mul] using h
  have hCzero (a : HyperbolicSpace d) (ha : B a u = 0) : C a u = 0 := by
    obtain ⟨b,hb⟩ : ∃ b, B b u ≠ 0 := by
      by_contra! h
      exact hu (hnd.2 u h)
    have hb1 := (CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.zero_or_one_zmod
      (B b u)).resolve_left hb
    have he := hact a b
    rw [ha,hb1,zero_smul,add_zero,one_smul,map_add] at he
    exact add_left_cancel (show C a b + C a u = C a b + 0 by rw [he,add_zero])
  rcases CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.zero_or_one_zmod (B x u) with h | h
  · exact (hCzero x h).trans h.symm
  · obtain ⟨a,ha⟩ : ∃ a, C a u ≠ 0 := by
      by_contra! h'
      exact hu (hC.2 u h')
    have haB := (CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.zero_or_one_zmod
      (B a u)).resolve_left (fun hz => ha (hCzero a hz))
    have haC := (CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.zero_or_one_zmod
      (C a u)).resolve_left ha
    have hzero : B (x+a) u = 0 := by rw [map_add, LinearMap.add_apply,h,haB,two_add_self]
    have he := hCzero (x+a) hzero
    rw [map_add, LinearMap.add_apply,haC] at he
    exact (add_right_cancel (he.trans (two_add_self (1 : ZMod 2)).symm)).trans h.symm

end
end AdditiveDichotomyRebuild.NativeParitySymplecticRefinements
