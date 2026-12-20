import AdditiveDichotomyRebuild.NativeParityOrthogonalGraphCoupling
import AdditiveDichotomyRebuild.NativeBinaryQuadraticLevels
import CFSG.ClassicalGroups.Orthogonal.Models

/-! A polar isometry pulls a split binary quadratic form back to a refinement
with the same Arf sum. The difference is represented by a unique singular
vector. This bounds the affine orbit without a group-order formula. -/
namespace AdditiveDichotomyRebuild.NativeParitySymplecticRefinements

open NativeBinaryGLCocycle NativeParityOrthogonalGraph QuadraticMap
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.GroupTheory.GLnTwoSplitting (two_add_self)
open Function

noncomputable section
set_option backward.isDefEq.respectTransparency false

section Refinement

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The difference of two quadratic refinements of the same binary polar
form is a linear functional. -/
def refinementDifference (A B : QuadraticForm (ZMod 2) V)
    (h : ∀ x y, polar A x y = polar B x y) : Module.Dual (ZMod 2) V where
  toFun x := A x - B x
  map_add' x y := by rw [QuadraticMap.map_add A, QuadraticMap.map_add B, h]; abel
  map_smul' c x := by
    rcases zero_or_one_zmod c with rfl | rfl
    · simp
    · simp

theorem cs_shift_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (A : QuadraticForm (ZMod 2) V) (v : V) :
    cs (fun x => A x + polar A v x) = (-1 : ℤ) ^ (A v).val * cs A := by
  have he (x : V) : A x + polar A v x = A v + A (v + x) := by
    rw [QuadraticMap.map_add A]
    have h : A v + (A v + A x + polar A v x) =
        (A v + A v) + (A x + polar A v x) := by abel
    rw [h, two_add_self, zero_add]
  have ht := cs_equiv (Equiv.addLeft v) (fun x => A x + polar A v x)
    (fun x => A v + A x) (fun x => (he x).symm)
  rw [ht, cs_eq_sum, cs_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact neg_one_pow_val_add _ _

end Refinement

def hyperbolicForm (d : ℕ) : QuadraticForm (ZMod 2) (HyperbolicSpace d) :=
  (splitForm d).comp (coordinateEquiv d).symm.toLinearMap

theorem hyperbolicForm_apply {d : ℕ} (x : HyperbolicSpace d) :
    hyperbolicForm d x = splitForm d ((coordinateEquiv d).symm x) := rfl

theorem polar_hyperbolicForm_nondegenerate (d : ℕ) :
    (polarBilin (hyperbolicForm d)).Nondegenerate := by
  let e := (coordinateEquiv d).symm
  have hpol (x y : HyperbolicSpace d) :
      polarBilin (hyperbolicForm d) x y = polarBilin (splitForm d) (e x) (e y) := by
    rw [hyperbolicForm, polarBilin_comp]
    rfl
  have hnd := nondegenerate_polarBilin_quadPlus d (ZMod 2)
  constructor
  · intro x hx
    apply e.injective
    rw [map_zero]
    apply hnd.1
    intro y
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← hpol, hx]
  · intro x hx
    apply e.injective
    rw [map_zero]
    apply hnd.2
    intro y
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← hpol, hx]

theorem cs_hyperbolicForm (d : ℕ) : cs (hyperbolicForm d) = 2 ^ d := by
  rw [cs_equiv (coordinateEquiv d).symm.toEquiv
    (hyperbolicForm d) (splitForm d) (fun _ => rfl)]
  exact cs_quadPlus d

theorem exists_hyperbolicForm_one {d : ℕ} (hd : 0 < d) :
    ∃ x, hyperbolicForm d x = 1 := by
  let P := plusPair (ZMod 2) (⟨0,hd⟩ : Fin d)
  refine ⟨coordinateEquiv d (P.e + P.f), ?_⟩
  change splitForm d ((coordinateEquiv d).symm (coordinateEquiv d _)) = 1
  rw [LinearEquiv.symm_apply_apply, QuadraticMap.map_add (splitForm d), P.Q_e, P.Q_f, P.polar_ef]
  simp

theorem mem_hyperbolicOrthogonal_iff {d : ℕ} (g : HyperbolicLinear d) :
    g ∈ hyperbolicOrthogonal d ↔ ∀ x, hyperbolicForm d (g x) = hyperbolicForm d x := by
  change toCoordinates d g ∈ TauCeti.QuadraticMap.orthogonalGroup (splitForm d) ↔ _
  rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
  constructor
  · intro h x
    simpa only [toCoordinates_apply, LinearEquiv.apply_symm_apply, hyperbolicForm_apply]
      using h ((coordinateEquiv d).symm x)
  · intro h x
    simpa only [toCoordinates_apply, LinearEquiv.symm_apply_apply, hyperbolicForm_apply]
      using h (coordinateEquiv d x)

/-- The vector representing the linear difference between the pulled back
form and the original form. -/
def refinementDisplacement {d : ℕ} (g : HyperbolicLinear d)
    (hg : ∀ x y, polar (hyperbolicForm d) (g x) (g y) = polar (hyperbolicForm d) x y) :
    HyperbolicSpace d :=
  (LinearMap.BilinForm.toDual (polarBilin (hyperbolicForm d))
      (polar_hyperbolicForm_nondegenerate d)).symm
    (refinementDifference ((hyperbolicForm d).comp g.toLinearMap) (hyperbolicForm d)
      (by
        intro x y
        simpa only [polar, QuadraticMap.comp_apply, LinearEquiv.coe_coe, map_add] using hg x y))

theorem refinementDisplacement_spec {d : ℕ} (g : HyperbolicLinear d)
    (hg : ∀ x y, polar (hyperbolicForm d) (g x) (g y) = polar (hyperbolicForm d) x y)
    (x : HyperbolicSpace d) :
    hyperbolicForm d (g x) =
      hyperbolicForm d x + polar (hyperbolicForm d) (refinementDisplacement g hg) x := by
  rw [← polarBilin_apply_apply, refinementDisplacement, LinearMap.BilinForm.apply_toDual_symm_apply]
  change _ = _ + (hyperbolicForm d (g x) - hyperbolicForm d x)
  abel

theorem refinementDisplacement_singular {d : ℕ} (g : HyperbolicLinear d)
    (hg : ∀ x y, polar (hyperbolicForm d) (g x) (g y) = polar (hyperbolicForm d) x y) :
    hyperbolicForm d (refinementDisplacement g hg) = 0 := by
  let A := hyperbolicForm d
  let v := refinementDisplacement g hg
  rcases zero_or_one_zmod (A v) with h | h
  · exact h
  · have hr := cs_equiv g.toEquiv (fun x => A x + polar A v x) A
      (refinementDisplacement_spec g hg)
    rw [cs_shift_eq, h] at hr
    change (-1 : ℤ) ^ (1 : ZMod 2).val * cs (hyperbolicForm d) = cs (hyperbolicForm d) at hr
    rw [cs_hyperbolicForm] at hr
    have hn : -(2 : ℤ)^d = (2 : ℤ)^d := by
      simpa only [show (1 : ZMod 2).val = 1 by decide, pow_one, neg_one_mul] using hr
    have hpos : 0 < (2 : ℤ)^d := by positivity
    exact (ne_of_lt (by omega : -(2 : ℤ)^d < (2 : ℤ)^d) hn).elim

end
end AdditiveDichotomyRebuild.NativeParitySymplecticRefinements
