import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Basic.Real.Basic

/-! A finite-dimensional Lie algebra with a positive invariant form splits
as its center and its perfect derived ideal. No norm instance is introduced. -/
namespace AdditiveDichotomyRebuild.PositiveInvariantLieDecomposition

noncomputable section
open LieAlgebra
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [LieRing E] [LieAlgebra ℝ E]

abbrev derived (E : Type*) [LieRing E] [LieAlgebra ℝ E] : LieIdeal ℝ E :=
  LieAlgebra.derivedSeries ℝ E 1

theorem bracket_mem_derived (x y : E) : ⁅x, y⁆ ∈ derived E := by
  have he : (derived E).toSubmodule = Submodule.span ℝ {⁅a,b⁆ | (a : E) (b : E)} :=
    LieAlgebra.coe_derivedSeries_one_eq ℝ E
  change ⁅x, y⁆ ∈ (derived E).toSubmodule
  rw [he]
  exact Submodule.subset_span ⟨x, y, rfl⟩

theorem derived_span : (derived E).toSubmodule =
    Submodule.span ℝ (Set.range (fun p : E × E => ⁅p.1, p.2⁆)) := by
  have he : (derived E).toSubmodule = Submodule.span ℝ {⁅a,b⁆ | (a : E) (b : E)} :=
    LieAlgebra.coe_derivedSeries_one_eq ℝ E
  rw [he]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists]

variable [FiniteDimensional ℝ E]
variable (Φ : LinearMap.BilinForm ℝ E)
    (hSymm : Φ.IsSymm)
    (hDef : ∀ x : E, Φ x x = 0 → x = 0)
    (hInv : Φ.lieInvariant E)

include hSymm hDef hInv

omit [FiniteDimensional ℝ E] in
/-- The orthogonal complement of the actual derived ideal is exactly the
ordinary Lie center. Positive definiteness is used only to detect zero. -/
theorem derived_orthogonal_eq_center :
    Φ.orthogonal (derived E).toSubmodule = (LieAlgebra.center ℝ E).toSubmodule := by
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  change (∀ y ∈ (derived E).toSubmodule, Φ y x = 0) ↔ ∀ y : E, ⁅y, x⁆ = 0
  constructor
  · intro hx y
    apply hDef
    rw [hInv, hSymm.eq]
    rw [hx _ (bracket_mem_derived y ⁅y, x⁆), neg_zero]
  · intro hx y hy
    rw [derived_span] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨⟨a,b⟩, rfl⟩ := hy
        rw [hInv, hx a, map_zero, neg_zero]
    | zero => simp
    | add y z _ _ hy hz => simp [map_add, hy, hz]
    | smul c y _ hy => simp [map_smul, hy]

/-- Finite dimensionality turns positive orthogonality into the actual
direct sum of the derived ideal and the center. -/
theorem derived_isCompl_center :
    IsCompl (derived E).toSubmodule (LieAlgebra.center ℝ E).toSubmodule := by
  rw [← derived_orthogonal_eq_center Φ hSymm hDef hInv]
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hSymm.isRefl).mpr
  rw [disjoint_iff]
  apply eq_bot_iff.mpr
  intro x hx
  exact hDef x ((LinearMap.BilinForm.mem_orthogonal_iff.mp hx.2) x hx.1)

theorem exists_derived_add_center (x : E) :
    ∃ d ∈ derived E, ∃ z ∈ LieAlgebra.center ℝ E, x = d + z := by
  have hx : x ∈ (derived E).toSubmodule ⊔ (LieAlgebra.center ℝ E).toSubmodule := by
    rw [(derived_isCompl_center Φ hSymm hDef hInv).sup_eq_top]
    trivial
  obtain ⟨d, hd, z, hz, he⟩ := Submodule.mem_sup.mp hx
  exact ⟨d, hd, z, hz, he.symm⟩

/-- The derived ideal equals its own bracket ideal, inside the original
algebra; this is proved from the center/derived decomposition. -/
theorem derived_lie_self : ⁅derived E, derived E⁆ = derived E := by
  apply le_antisymm (LieSubmodule.lie_le_left _ _)
  change (derived E).toSubmodule ≤ (⁅derived E, derived E⁆).toSubmodule
  rw [derived_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,y⟩, rfl⟩
  obtain ⟨dx, hdx, zx, hzx, rfl⟩ := exists_derived_add_center Φ hSymm hDef hInv x
  obtain ⟨dy, hdy, zy, hzy, rfl⟩ := exists_derived_add_center Φ hSymm hDef hInv y
  have hzx' : ∀ u : E, ⁅u, zx⁆ = 0 := hzx
  have hzy' : ∀ u : E, ⁅u, zy⁆ = 0 := hzy
  have hzleft : ∀ u : E, ⁅zx, u⁆ = 0 := fun u => by rw [← lie_skew, hzx' u, neg_zero]
  change ⁅dx + zx, dy + zy⁆ ∈ (⁅derived E, derived E⁆ : LieIdeal ℝ E)
  simpa only [add_lie, lie_add, hzleft, hzy', add_zero, zero_add]
    using LieSubmodule.lie_mem_lie hdx hdy

/-- Perfection as the standard mathlib derived-series equality on the
derived ideal itself. -/
theorem derived_perfect : LieAlgebra.derivedSeries ℝ (derived E) 1 = ⊤ := by
  rw [LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap,
    LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
    derived_lie_self Φ hSymm hDef hInv]
  exact LieIdeal.comap_incl_self (derived E)

/-- The span form consumed by fixed bracket-coordinate constructions. -/
theorem derived_perfect_span :
    Submodule.span ℝ (Set.range (fun p : derived E × derived E => ⁅p.1, p.2⁆)) = ⊤ := by
  rw [← derived_span]
  rw [show derived (derived E) = ⊤ from derived_perfect Φ hSymm hDef hInv]
  rfl

omit hSymm hDef hInv [FiniteDimensional ℝ E] in
theorem derived_ne_bot_of_noncommuting {x y : E} (h : ⁅x,y⁆ ≠ 0) : derived E ≠ ⊥ := by
  intro he
  have hm := bracket_mem_derived x y
  rw [he] at hm
  exact h hm

omit hSymm hDef hInv [FiniteDimensional ℝ E] in
theorem derived_ne_bot_of_not_abelian (h : ¬ IsLieAbelian E) : derived E ≠ ⊥ := by
  intro he
  apply h
  refine ⟨fun x y => ?_⟩
  have hm := bracket_mem_derived x y
  rwa [he] at hm

end
end AdditiveDichotomyRebuild.PositiveInvariantLieDecomposition
