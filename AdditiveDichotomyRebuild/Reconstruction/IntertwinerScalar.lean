import AdditiveDichotomyRebuild.Reconstruction.IntertwinerSimple

/-!
# Scalar endomorphisms of a simple action

A commuting endomorphism with an eigenvector acts by the corresponding scalar
on the whole space. Evaluation at any nonzero vector is injective on the
commutant.
-/
namespace AdditiveDichotomyRebuild.IntertwinerTransport

variable {K G U : Type*} [Field K] [AddCommGroup U] [Module K U]

/-- Subtracting a scalar identity preserves the actual commuting equations. -/
def subtractScalar (a : G → Module.End K U) (f : homSpace a a) (c : K) :
    homSpace a a :=
  ⟨f.val - c • LinearMap.id, by
    intro g x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul]
    rw [f.property]⟩

/-- A commuting endomorphism of a simple action with a genuine eigenvector
is scalar. The nonzero eigenvector is essential, including in zero dimension. -/
theorem scalar_of_eigenvector
    (a : G → Module.End K U) (ha : invariantSimple a)
    (f : homSpace a a) (c : K) (x : U) (hx : x ≠ 0)
    (hfx : f.val x = c • x) : f.val = c • LinearMap.id := by
  have hz : (subtractScalar a f c).val = 0 := by
    by_contra hn
    have hi := nonzero_intertwiner_injective a a ha (subtractScalar a f c) hn
    have hker : (subtractScalar a f c).val x =
        (subtractScalar a f c).val 0 := by
      simp [subtractScalar, hfx]
    exact hx (hi hker)
  exact sub_eq_zero.mp hz

/-- For a fixed nonzero vector, a commuting map is determined by its value.
This uses simplicity, not an assumed scalar-endomorphism theorem. -/
theorem intertwiner_eq_of_eval_eq
    (a : G → Module.End K U) (ha : invariantSimple a)
    (f h : homSpace a a) (x : U) (hx : x ≠ 0)
    (he : f.val x = h.val x) : f = h := by
  have hz : (f - h).val = 0 := by
    by_contra hn
    have hi := nonzero_intertwiner_injective a a ha (f - h) hn
    have hk : (f - h).val x = (f - h).val 0 := by
      simp [he]
    exact hx (hi hk)
  apply Subtype.ext
  exact sub_eq_zero.mp hz

/-- Evaluation embeds the commutant in the underlying simple module. -/
def commutantEvaluation (a : G → Module.End K U) (x : U) :
    homSpace a a →ₗ[K] U where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem commutantEvaluation_injective
    (a : G → Module.End K U) (ha : invariantSimple a)
    (x : U) (hx : x ≠ 0) :
    Function.Injective (commutantEvaluation a x) := by
  intro f h he
  exact intertwiner_eq_of_eval_eq a ha f h x hx he

end AdditiveDichotomyRebuild.IntertwinerTransport
