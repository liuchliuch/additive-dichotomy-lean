import AdditiveDichotomyRebuild.Reconstruction.IntertwinerSimple
import AdditiveDichotomyRebuild.Reconstruction.IsotypicFiberGrouping

/-! A nonzero intertwiner from a simple action into a product of simple actions
has a nonzero coordinate projection. The resulting coordinate map identifies
the source with one of the factors by an equivariant linear equivalence. -/
namespace AdditiveDichotomyRebuild.IsotypicProjectionDetection
open IntertwinerTransport IsotypicFiberGrouping
variable {K G I U : Type*} [Field K]
  [AddCommGroup U] [Module K U]
variable (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
variable (a : G → Module.End K U) (b : ∀ i, G → Module.End K (V i))

def coordinateHom (f : homSpace a (coordinateAction V b)) (i : I) :
    homSpace a (b i) :=
  ⟨{
    toFun := fun x => f.val x i
    map_add' := by intro x y; exact congrFun (map_add f.val x y) i
    map_smul' := by intro c x; exact congrFun (map_smul f.val c x) i
  }, by
    intro g x
    exact congrFun (f.property g x) i⟩

theorem exists_nonzero_coordinate
    (f : homSpace a (coordinateAction V b)) (hf : f.val ≠ 0) :
    ∃ i, (coordinateHom V a b f i).val ≠ 0 := by
  classical
  by_contra h
  apply hf
  ext x i
  have hi : (coordinateHom V a b f i).val = 0 := by
    by_contra hi
    exact h ⟨i, hi⟩
  exact congrArg (fun l : U →ₗ[K] V i => l x) hi

/-- The coordinate is chosen by nonzero projection, not by a supplied
classification label. Schur injectivity and surjectivity construct the iso. -/
theorem exists_coordinate_iso
    (ha : invariantSimple a) (hb : ∀ i, invariantSimple (b i))
    (f : homSpace a (coordinateAction V b)) (hf : f.val ≠ 0) :
    ∃ i, ∃ e : U ≃ₗ[K] V i,
      ∀ g x, e (a g x) = b i g (e x) := by
  obtain ⟨i, hi⟩ := exists_nonzero_coordinate V a b f hf
  refine ⟨i, nonzeroIntertwinerEquiv a (b i) ha (hb i)
    (coordinateHom V a b f i) hi, ?_⟩
  exact nonzeroIntertwinerEquiv_equivariant a (b i) ha (hb i)
    (coordinateHom V a b f i) hi

end AdditiveDichotomyRebuild.IsotypicProjectionDetection
