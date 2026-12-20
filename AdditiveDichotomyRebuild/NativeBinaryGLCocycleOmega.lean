import AdditiveDichotomyRebuild.NativeBinaryGLCocycleOmegaGeneration
import AdditiveDichotomyRebuild.NativeBinaryGLCocycleOmegaMembership
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-! The affine fixed-point statement for the standard binary plus type. -/
namespace AdditiveDichotomyRebuild.NativeBinaryGLCocycle

open CFSG.ClassicalGroups.Orthogonal
open CFSG.GroupTheory.GLnTwoSplitting (two_sub two_add_self)

noncomputable section

/-- The standard split orthogonal derived group, acting on the indicated
natural and dual coordinates. -/
def hyperbolicOmega (d : ℕ) : Subgroup (HyperbolicLinear d) :=
  (splitOmega d).comap (toCoordinates d).toMonoidHom

theorem levi_mem_hyperbolicOmega {d : ℕ} (hd : 2 ≤ d) (g : BinaryGL d) :
    levi d g ∈ hyperbolicOmega d := coordinateLevi_mem_omega hd g

theorem doubleSwap_mem_hyperbolicOmega {d : ℕ} (hd : 3 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    doubleSwap a b ∈ hyperbolicOmega d := coordinateDoubleSwap_mem_omega hd hab

variable {d : ℕ}
local notation "Ω" => hyperbolicOmega d
local notation "V" => HyperbolicSpace d
local notation "L" => HyperbolicLinear d

private theorem cocycle_one {Q : Subgroup L} (c : Q → V)
    (hc : ∀ x y, c (x*y) = c x + (x : L) (c y)) : c 1 = 0 := by
  have h := hc 1 1
  rw [one_mul] at h
  change c 1 = c 1 + c 1 at h
  exact add_left_cancel (show c 1 + c 1 = c 1 + 0 by simpa using h.symm)

private def cocycleKernel {Q : Subgroup L} (c : Q → V)
    (hc : ∀ x y, c (x*y) = c x + (x : L) (c y)) : Subgroup Q where
  carrier := {g | c g = 0}
  one_mem' := cocycle_one c hc
  mul_mem' := by
    intro g h hg hh
    change c g = 0 at hg
    change c h = 0 at hh
    change c (g*h) = 0
    rw [hc, hg, hh, map_zero, add_zero]
  inv_mem' := by
    intro g hg
    change c g = 0 at hg
    change c g⁻¹ = 0
    have h := hc g g⁻¹
    rw [mul_inv_cancel, cocycle_one c hc, hg, zero_add] at h
    exact (g : L).injective (h.symm.trans ((g : L).map_zero).symm)

theorem omega_cocycle_coboundary (hd : 4 ≤ d) (c : Ω → V)
    (hc : ∀ x y, c (x*y) = c x + (x : L) (c y)) :
    ∃ z : V, ∀ g, c g = (g : L) z - z := by
  let ι : BinaryGL d →* Ω := (levi d).codRestrict Ω (levi_mem_hyperbolicOmega (by omega))
  obtain ⟨z,hz⟩ := levi_cocycle_coboundary hd (c ∘ ι) (by
    intro g h
    simp only [Function.comp_apply, map_mul]
    exact hc (ι g) (ι h))
  refine ⟨z, fun g => ?_⟩
  let c' : Ω → V := fun h => c h - ((h : L) z-z)
  have hc' (x y : Ω) : c' (x*y) = c' x + (x : L) (c' y) := by
    simp only [c', hc, Subgroup.coe_mul, LinearEquiv.mul_apply, map_sub]
    abel
  have hz' (g : BinaryGL d) : c' (ι g) = 0 := sub_eq_zero.mpr (hz g)
  let f : Ω →* CoordinateLinear d := (toCoordinates d).toMonoidHom.comp (Subgroup.subtype Ω)
  let K : Subgroup Ω := cocycleKernel c' hc'
  let H : Subgroup (CoordinateLinear d) := K.map f
  have hHO : H ≤ TauCeti.QuadraticMap.orthogonalGroup (splitForm d) := by
    rintro _ ⟨x, _, rfl⟩
    exact elementaryGroup_le_orthogonalGroup _ x.property
  have hLevi i j (hij : i ≠ j) : eichler (splitForm d) (basisE i) (basisF j) ∈ H := by
    rw [← coordinateLevi_elementary i j hij]
    exact ⟨ι (elementary i j hij), hz' _, rfl⟩
  have hSwap (a b : Fin d) (hab : a ≠ b) : coordinateDoubleSwap a b ∈ H := by
    have hmem := doubleSwap_mem_hyperbolicOmega (by omega) hab
    exact ⟨⟨doubleSwap a b, hmem⟩,
      cocycle_doubleSwap_eq_zero hd hab (levi_mem_hyperbolicOmega (by omega)) hmem c' hc' hz', rfl⟩
  obtain ⟨x,hx,he⟩ := splitOmega_le_of_levi_and_swaps (by omega) hHO hLevi hSwap g.property
  have hxg : x = g := Subtype.ext ((toCoordinates d).injective he)
  subst x
  exact sub_eq_zero.mp hx

theorem omega_existsUnique_affine_fixed (hd : 4 ≤ d) (c : Ω → V)
    (hc : ∀ x y, c (x*y) = c x + (x : L) (c y)) :
    ∃! z : V, ∀ g : Ω, (g : L) z + c g = z := by
  obtain ⟨z,hz⟩ := omega_cocycle_coboundary hd c hc
  have hfixed (g : Ω) : (g : L) z + c g = z := by
    rw [hz g, two_sub, ← add_assoc, two_add_self, zero_add]
  refine ⟨z,hfixed,fun w hw => sub_eq_zero.mp (levi_fixed_eq_zero (by omega) (w-z) ?_)⟩
  intro g
  let g' : Ω := ⟨levi d g, levi_mem_hyperbolicOmega (by omega) g⟩
  change (g' : L) (w-z) = w-z
  calc
    _ = (g' : L) w - (g' : L) z := map_sub _ _ _
    _ = ((g' : L) w + c g') - ((g' : L) z + c g') := by abel
    _ = _ := by rw [hw, hfixed]

theorem normal_omega_existsUnique_affine_fixed (hd : 4 ≤ d) {Q : Subgroup L}
    (hle : Ω ≤ Q) [(Subgroup.subgroupOf Ω Q).Normal] (c : Q → V)
    (hc : ∀ x y, c (x*y) = c x + (x : L) (c y)) :
    ∃! z : V, ∀ g : Q, (g : L) z + c g = z := by
  let i : Ω →* Q := Subgroup.inclusion hle
  obtain ⟨z,hz,hu⟩ := omega_existsUnique_affine_fixed hd (c ∘ i) (by
    intro g h
    simpa only [i, Function.comp_apply, map_mul, Subgroup.coe_inclusion] using hc (i g) (i h))
  let : MulAction Q V :=
    { smul := fun g v => (g : L) v + c g
      one_smul := by
        intro v
        change v + c 1 = v
        rw [cocycle_one c hc, add_zero]
      mul_smul := by
        intro x y v
        change ((x*y : Q) : L) v + c (x*y) = (x : L) ((y : L) v + c y) + c x
        simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, map_add, hc]
        abel }
  have hfixH : z ∈ MulAction.fixedPoints (Subgroup.subgroupOf Ω Q) V := by
    intro g
    exact hz ⟨g.val.val,g.property⟩
  refine ⟨z,fun g => hu _ fun x => ?_,fun w hw => hu w fun g => hw (i g)⟩
  have h := smul_mem_fixedPoints_of_normal g hfixH
  exact h ⟨i x,x.property⟩

end
end AdditiveDichotomyRebuild.NativeBinaryGLCocycle
