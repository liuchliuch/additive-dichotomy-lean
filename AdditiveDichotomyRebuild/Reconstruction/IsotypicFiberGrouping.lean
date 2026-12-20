import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Grouping a dependent product by the fibers of a label map

Regrouping the coordinates gives a linear equivalence compatible with
coordinatewise actions. Projection onto the product over each fiber is
surjective.
-/
namespace AdditiveDichotomyRebuild.IsotypicFiberGrouping

variable {K I C G : Type*} [Field K]
variable (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Actual coordinate regrouping; empty fibers contribute a zero space. -/
def groupBy (label : I → C) :
    (∀ i, V i) ≃ₗ[K] (∀ c, ∀ i : {i // label i = c}, V i.val) where
  toFun f c i := f i.val
  invFun f i := f (label i) ⟨i, rfl⟩
  left_inv f := rfl
  right_inv f := by
    funext c i
    rcases i with ⟨i, hi⟩
    cases hi
    rfl
  map_add' f g := rfl
  map_smul' r f := rfl

/-- Original action is componentwise, not transported through groupBy. -/
def coordinateAction (a : ∀ i, G → Module.End K (V i)) (g : G) :
    Module.End K (∀ i, V i) where
  toFun f i := a i g (f i)
  map_add' f h := by funext i; exact map_add (a i g) (f i) (h i)
  map_smul' r f := by funext i; exact map_smul (a i g) r (f i)

/-- Fiber action is also defined directly on its literal coordinates. -/
def fiberAction (label : I → C)
    (a : ∀ i, G → Module.End K (V i)) (g : G) :
    Module.End K (∀ c, ∀ i : {i // label i = c}, V i.val) where
  toFun f c i := a i.val g (f c i)
  map_add' f h := by funext c i; exact map_add (a i.val g) (f c i) (h c i)
  map_smul' r f := by funext c i; exact map_smul (a i.val g) r (f c i)

theorem groupBy_equivariant (label : I → C)
    (a : ∀ i, G → Module.End K (V i)) (g : G) (f : ∀ i, V i) :
    groupBy (K := K) V label (coordinateAction (K := K) V a g f) =
      fiberAction (K := K) V label a g (groupBy (K := K) V label f) := rfl

/-- Coordinate projection into a given fiber is surjective. -/
theorem fiberProjection_surjective (label : I → C) (c : C) :
    Function.Surjective (fun f : ∀ i, V i => (groupBy (K := K) V label f) c) := by
  classical
  intro f
  let all : ∀ d, ∀ i : {i // label i = d}, V i.val :=
    fun d => if h : d = c then h.symm ▸ f else 0
  refine ⟨(groupBy (K := K) V label).symm all, ?_⟩
  simp [all]

end AdditiveDichotomyRebuild.IsotypicFiberGrouping
