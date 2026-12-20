import AdditiveDichotomyRebuild.NativePauliRankThreeCoreReductionPrimitive
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Preservation of decomposable tensors is incompatible with the two
nonzero quadratic levels once two factor dimensions are at least two
and three. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.ClassicalGroups.Orthogonal
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open Module QuadraticMap TensorProduct
open scoped TensorProduct

noncomputable section

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  [Module (ZMod 2) X] [Module (ZMod 2) Y]

/-- The invariant of the tensor model is decomposability, which also
covers exchanging isomorphic factors. -/
def tensorDecomposable (t : X ⊗[ZMod 2] Y) : Prop :=
  ∃ x : X, ∃ y : Y, x ⊗ₜ[ZMod 2] y = t

private def evalTensorLeft (f : X →ₗ[ZMod 2] ZMod 2) : X ⊗[ZMod 2] Y →ₗ[ZMod 2] Y :=
  (TensorProduct.lid (ZMod 2) Y).toLinearMap.comp (TensorProduct.map f LinearMap.id)

@[simp] private theorem evalTensorLeft_tmul (f : X →ₗ[ZMod 2] ZMod 2) (x : X) (y : Y) :
    evalTensorLeft f (x ⊗ₜ[ZMod 2] y) = f x • y := by
  simp [evalTensorLeft]

/-- Two nonzero distinct coordinate rows prevent decomposability over
the binary field. -/
private theorem not_decomposable_of_distinct_rows
    {t : X ⊗[ZMod 2] Y} (l r : X →ₗ[ZMod 2] ZMod 2)
    (hl : evalTensorLeft l t ≠ 0) (hr : evalTensorLeft r t ≠ 0)
    (hne : evalTensorLeft l t ≠ evalTensorLeft r t) : ¬ tensorDecomposable t := by
  rintro ⟨x,y,rfl⟩
  simp only [evalTensorLeft_tmul] at hl hr hne
  have hl1 := (zero_or_one_zmod (l x)).resolve_left fun h => hl (by simp [h])
  have hr1 := (zero_or_one_zmod (r x)).resolve_left fun h => hr (by simp [h])
  exact hne (by rw [hl1,hr1])

/-- A nontrivial binary tensor system of dimension greater than four
cannot be invariant under a group transitive on both quadratic levels. -/
theorem no_tensor_decomposition_of_level_transitive
    {V G : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Group G]
    [FiniteDimensional (ZMod 2) X] [FiniteDimensional (ZMod 2) Y]
    (hX : 2 ≤ finrank (ZMod 2) X) (hY : 3 ≤ finrank (ZMod 2) Y)
    (A : QuadraticForm (ZMod 2) V) (ρ : G →* (V ≃ₗ[ZMod 2] V))
    (e : V ≃ₗ[ZMod 2] X ⊗[ZMod 2] Y)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : G, ρ g x = y)
    (hpres : ∀ (g : G) (x : V),
      tensorDecomposable (e (ρ g x)) ↔ tensorDecomposable (e x)) : False := by
  classical
  let q : QuadraticForm (ZMod 2) (X ⊗[ZMod 2] Y) := A.comp e.symm.toLinearMap
  have hsame {x y : X ⊗[ZMod 2] Y} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : q x = q y) :
      tensorDecomposable x ↔ tensorDecomposable y := by
    have hne (z : X ⊗[ZMod 2] Y) (hz : z ≠ 0) : e.symm z ≠ 0 :=
      fun h => hz (e.symm.injective (h.trans (map_zero e.symm).symm))
    obtain ⟨g,hg⟩ := htrans (e.symm x) (e.symm y) (hne x hx) (hne y hy) hxy
    simpa [hg] using (hpres g (e.symm x)).symm
  let b := Module.finBasis (ZMod 2) X
  let i : Fin (finrank (ZMod 2) X) := ⟨0,by omega⟩
  let j : Fin (finrank (ZMod 2) X) := ⟨1,by omega⟩
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; simp [i,j] at this
  let l := b.coord i
  let r := b.coord j
  let s := TensorProduct.mk (ZMod 2) X Y (b i)
  let t := TensorProduct.mk (ZMod 2) X Y (b j)
  have hls (y : Y) : evalTensorLeft l (s y) = y := by simp [s,l]
  have hlt (y : Y) : evalTensorLeft l (t y) = 0 := by simp [t,l,Basis.coord_apply,hij]
  have hrs (y : Y) : evalTensorLeft r (s y) = 0 := by simp [s,r,Basis.coord_apply,hij.symm]
  have hrt (y : Y) : evalTensorLeft r (t y) = y := by simp [t,r]
  have hs (y : Y) (hy : y ≠ 0) : s y ≠ 0 := by
    intro he
    apply hy
    rw [← hls y, he, map_zero]
  have ht (y : Y) (hy : y ≠ 0) : t y ≠ 0 := by
    intro he
    apply hy
    rw [← hrt y, he, map_zero]
  let c := Module.finBasis (ZMod 2) Y
  let i₀ : Fin (finrank (ZMod 2) Y) := ⟨0,by omega⟩
  let i₁ : Fin (finrank (ZMod 2) Y) := ⟨1,by omega⟩
  let i₂ : Fin (finrank (ZMod 2) Y) := ⟨2,by omega⟩
  have h01 : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [i₀,i₁] at this
  have h02 : i₀ ≠ i₂ := fun h => by have := congrArg Fin.val h; simp [i₀,i₂] at this
  have h12 : i₁ ≠ i₂ := fun h => by have := congrArg Fin.val h; simp [i₁,i₂] at this
  let a := s (c i₀)
  have ha : a ≠ 0 := hs _ (c.ne_zero i₀)
  have hsum (y : Y) (hy : y ≠ 0) (hne : c i₀ ≠ y) :
      ¬ tensorDecomposable (a + t y) := by
    apply not_decomposable_of_distinct_rows l r
    · simpa [a,hls,hlt] using c.ne_zero i₀
    · simpa [a,hrs,hrt] using hy
    · simpa [a,hls,hlt,hrs,hrt] using hne
  have hpsum (y : Y) (hy : y ≠ 0) (hne : c i₀ ≠ y) : a + t y ≠ 0 := by
    intro h
    exact hsum y hy hne ⟨0,0,by simp [h]⟩
  obtain ⟨w,hw,hwq⟩ := exists_ne_zero_map_eq_zero (Q := q.comp s) hY
  have hws : q (s w) = 0 := hwq
  have hwPure : tensorDecomposable (s w) := ⟨b i,w,rfl⟩
  have hnq {y : Y} (hy : y ≠ 0) (hne : c i₀ ≠ y) : q (a+t y) = 1 := by
    apply (zero_or_one_zmod _).resolve_left
    intro he
    exact hsum y hy hne
      ((hsame (hs _ hw) (hpsum y hy hne) (hws.trans he.symm)).mp hwPure)
  have hPzero {z : X ⊗[ZMod 2] Y} (hz : z ≠ 0) (hP : tensorDecomposable z) : q z = 0 := by
    apply (zero_or_one_zmod _).resolve_right
    intro he
    have hne : c i₀ ≠ c i₁ := c.injective.ne h01
    have hq := hnq (c.ne_zero i₁) hne
    exact hsum (c i₁) (c.ne_zero i₁) hne
      ((hsame hz (hpsum _ (c.ne_zero i₁) hne) (he.trans hq.symm)).mp hP)
  have haq : q a = 0 := hPzero ha ⟨b i,c i₀,rfl⟩
  have hpolar (y : Y) (hy : y ≠ 0) (hne : c i₀ ≠ y) : polar q a (t y) = 1 := by
    rw [polar,hnq hy hne,haq,hPzero (ht y hy) ⟨b j,y,rfl⟩]
    simp
  have hsum0 : c i₁ + c i₂ ≠ 0 := by
    intro h
    have h' := congrArg (c.coord i₁) h
    simp [Basis.coord_apply,h12] at h'
  have hn0sum : c i₀ ≠ c i₁ + c i₂ := by
    intro h
    have h' := congrArg (c.coord i₀) h
    simp [Basis.coord_apply,h01,h02] at h'
  have hh := hpolar _ hsum0 hn0sum
  rw [map_add,polar_add_right,hpolar _ (c.ne_zero i₁) (c.injective.ne h01),
    hpolar _ (c.ne_zero i₂) (c.injective.ne h02)] at hh
  exact (by decide : (1+1 : ZMod 2) ≠ 1) hh

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
