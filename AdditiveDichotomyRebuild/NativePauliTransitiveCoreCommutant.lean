import AdditiveDichotomyRebuild.NativePauliTransitiveCoreQuadratic
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-! The endomorphism field of a transitive binary symplectic action acts
self-adjointly. Thus the form descends to that field, and its degree
divides both the symplectic half-dimension and every displacement rank. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open CFSG.QuasithinUnique.Setup.Offender
open Module
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
variable [FiniteDimensional (ZMod 2) V]

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
  [Module F V] [IsScalarTower (ZMod 2) F V]

private def scalarOperator (c : F) : V →ₗ[ZMod 2] V where
  toFun v := c • v
  map_add' x y := smul_add c x y
  map_smul' a v := smul_comm c a v

omit [FiniteDimensional (ZMod 2) V] in
private theorem field_finrank_even
    (B : LinearMap.BilinForm (ZMod 2) V) (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (hdiag : ∀ (c : F) (v : V), B (c • v) v = 0)
    [FiniteDimensional F V] : Even (finrank F V) := by
  have : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  let T := Algebra.traceForm (ZMod 2) F
  have hT : T.Nondegenerate := traceForm_nondegenerate (ZMod 2) F
  let D := T.toDual hT
  let scalars (x : V) : F →ₗ[ZMod 2] V :=
    { toFun := fun c => c • x
      map_add' a c := add_smul a c x
      map_smul' a c := by
        change (a • c) • x = a • c • x
        exact smul_assoc a c x }
  let core (x y : V) : Module.Dual (ZMod 2) F :=
    (B.flip y).comp (scalars x)
  let form (x y : V) : F := D.symm (core x y)
  have hform (x y : V) (c : F) : T (form x y) c = B (c • x) y := by
    change D (D.symm (core x y)) c = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hdet {a c : F} (h : ∀ z, T a z = T c z) : a = c :=
    D.injective (LinearMap.ext h)
  have hbal (c : F) (x y : V) : B (c • x) y = B x (c • y) := by
    have h := hdiag c (x+y)
    simp only [smul_add,map_add,LinearMap.add_apply,hdiag,zero_add,add_zero] at h
    have hz : B (c • x) y = -B (c • y) x := by
      simpa only [add_comm (B (c • y) x),add_sub_cancel_right,zero_sub] using
        congrArg (· - B (c • y) x) h
    exact hz.trans (hAlt.neg_eq _ _)
  have hshift (a c b : F) : T (a*c) b = T c (b*a) := by
    change Algebra.trace (ZMod 2) F (a*c*b) = Algebra.trace (ZMod 2) F (c*(b*a))
    congr 1
    ring
  let lift : LinearMap.BilinForm F V :=
    { toFun := fun x =>
        { toFun := form x
          map_add' y z := by
            apply hdet
            intro c
            change T (form x (y+z)) c = T (form x y + form x z) c
            rw [hform,map_add T,LinearMap.add_apply,hform,hform,map_add]
          map_smul' a y := by
            apply hdet
            intro c
            change T (form x (a • y)) c = T (a * form x y) c
            rw [hform,hshift,hform,← hbal a,smul_smul,mul_comm a c] }
      map_add' x y := by
        ext z
        apply hdet
        intro c
        change T (form (x+y) z) c = T (form x z + form y z) c
        rw [hform,map_add,LinearMap.add_apply,hform,hform,smul_add,map_add,LinearMap.add_apply]
      map_smul' a x := by
        ext y
        apply hdet
        intro c
        change T (form (a • x) y) c = T (a * form x y) c
        rw [hform,hshift,hform,smul_smul] }
  have hLa : lift.IsAlt := by
    intro x
    change form x x = 0
    apply hdet
    intro c
    rw [hform,hdiag,map_zero,LinearMap.zero_apply]
  have hLn : lift.Nondegenerate := by
    constructor
    · intro x hx
      apply hB.1 x
      intro y
      have he : form x y = 0 := hx y
      have h := hform x y 1
      rw [he,map_zero,LinearMap.zero_apply,one_smul] at h
      exact h.symm
    · intro y hy
      apply hB.2 y
      intro x
      have he : form x y = 0 := hy x
      have h := hform x y 1
      rw [he,map_zero,LinearMap.zero_apply,one_smul] at h
      exact h.symm
  exact hLa.even_finrank hLn

/-- An extension-field action with alternating scalar diagonals has
field degree dividing the binary symplectic half-dimension. -/
theorem field_degree_dvd_half_of_alternating_scalars [FiniteDimensional F V]
    (B : LinearMap.BilinForm (ZMod 2) V) (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (hdiag : ∀ (c : F) (v : V), B (c • v) v = 0)
    {d : ℕ} (hd : finrank (ZMod 2) V = 2*d) : finrank (ZMod 2) F ∣ d := by
  have : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  obtain ⟨m,hm⟩ := field_finrank_even B hAlt hB hdiag
  refine ⟨m,?_⟩
  apply Nat.mul_left_cancel (by decide : 0 < 2)
  calc
    2*d = finrank (ZMod 2) V := hd.symm
    _ = finrank (ZMod 2) F * finrank F V := (Module.finrank_mul_finrank (ZMod 2) F V).symm
    _ = 2 * (finrank (ZMod 2) F * m) := by rw [hm]; ring

variable (X : Subgroup (V ≃ₗ[ZMod 2] V))
variable (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ X, g x = y)
include htrans

omit [FiniteDimensional (ZMod 2) V] in
private theorem transitive_irreducible : IsIrrAct X := by
  intro A hA
  by_cases h0 : A = ⊥
  · exact Or.inl h0
  obtain ⟨x,hx,hx0⟩ := A.ne_bot_iff.mp h0
  right
  rw [Submodule.eq_top_iff']
  intro y
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨g,hg,rfl⟩ := htrans x y hx0 hy
  exact hA g hg x hx

/-- Reuse the commutant-field and density theorem for the actual subgroup.
The transitive symplectic action forces the field degree to divide the
half-dimension, and restriction of scalars gives the displacement divisibility. -/
theorem exists_symplectic_commutant_field
    (B : LinearMap.BilinForm (ZMod 2) V) (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (hX : ∀ g ∈ X, ∀ x y, B (g x) (g y) = B x y)
    {d : ℕ} (hV : 2 < finrank (ZMod 2) V) (hd : finrank (ZMod 2) V = 2*d) :
    ∃ (F : Type u) (_ : Field F) (_ : Finite F) (_ : Algebra (ZMod 2) F) (_ : Module F V)
      (_ : IsScalarTower (ZMod 2) F V),
      (finrank (ZMod 2) F ∣ d) ∧
      (∀ g ∈ X, finrank (ZMod 2) F ∣ finrank (ZMod 2) ((g : V →ₗ[ZMod 2] V) - LinearMap.id).range) ∧
      (∀ f : Module.End (ZMod 2) V, (∀ g ∈ X, ∀ w, f (g w) = g (f w)) ↔
        ∃ c : F, ∀ w, f w = c • w) ∧
      (∀ f : Module.End (ZMod 2) V, f ∈ Submodule.span (ZMod 2) (Set.range (toEnd X)) ↔
        ∀ (c : F) (w : V), f (c • w) = c • f w) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  have : Finite V := Module.finite_of_finite (ZMod 2)
  obtain ⟨F, _, _, _, _, _, hcomm, hfinF, hspan, _⟩ :=
    finite_irreducible_endomorphism_field_core X (transitive_irreducible X htrans)
  have : FiniteDimensional F V := hfinF
  have : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  have hlin (g : V ≃ₗ[ZMod 2] V) (hg : g ∈ X) (c : F) (v : V) : g (c • v) = c • g v :=
    ((hcomm (scalarOperator c)).mpr ⟨c,fun _ => rfl⟩ g hg v).symm
  have hdiag (c : F) (x : V) : B (c • x) x = 0 := by
    let A : LinearMap.BilinForm (ZMod 2) V := LinearMap.comp B (scalarOperator c)
    have hA : A.IsAlt := diagonal_zero_of_constant_on_nonzero hV A (by
      intro u v hu hv
      obtain ⟨g,hg,rfl⟩ := htrans u v hu hv
      change B (c • u) u = B (c • g u) (g u)
      rw [← hlin g hg c u,hX g hg])
    exact hA x
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    field_degree_dvd_half_of_alternating_scalars B hAlt hB hdiag hd,?_,hcomm,hspan⟩
  · intro g hg
    let gF : V →ₗ[F] V :=
      { toFun := g
        map_add' := g.map_add
        map_smul' := hlin g hg }
    let D : V →ₗ[F] V := gF - LinearMap.id
    have hD : D.restrictScalars (ZMod 2) = (g : V →ₗ[ZMod 2] V) - LinearMap.id := by
      ext v
      rfl
    rw [← hD,LinearMap.range_restrictScalars]
    change finrank (ZMod 2) F ∣ finrank (ZMod 2) D.range
    exact ⟨finrank F D.range,(Module.finrank_mul_finrank (ZMod 2) F D.range).symm⟩

/-- At odd symplectic half-dimension, a genuine rank-two displacement
forces the commutant field of the transitive group to have binary degree one. -/
theorem span_eq_top_of_rank_two
    (B : LinearMap.BilinForm (ZMod 2) V) (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (hX : ∀ g ∈ X, ∀ x y, B (g x) (g y) = B x y)
    {d : ℕ} (hV : 2 < finrank (ZMod 2) V) (hd : finrank (ZMod 2) V = 2*d) (hodd : Odd d)
    (g : V ≃ₗ[ZMod 2] V) (hg : g ∈ X)
    (hr : finrank (ZMod 2) ((g : V →ₗ[ZMod 2] V) - LinearMap.id).range = 2) :
    Submodule.span (ZMod 2) (Set.range (toEnd X)) = ⊤ := by
  obtain ⟨F, _, _, _, _, _, hdeg, hdispl, _, hspan⟩ :=
    exists_symplectic_commutant_field X htrans B hAlt hB hX hV hd
  have : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  have h2 := hdispl g hg
  rw [hr] at h2
  have hone : finrank (ZMod 2) F = 1 := ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_right
    (fun h => hodd.not_two_dvd_nat (h ▸ hdeg))
  have hsurj := (Algebra.finrank_eq_one_iff_bijective_algebraMap (F := ZMod 2) (E := F)).mp hone
  rw [Submodule.eq_top_iff']
  intro f
  apply (hspan f).mpr
  intro c v
  obtain ⟨a,rfl⟩ := hsurj.surjective c
  simp only [algebraMap_smul,map_smul]

omit htrans in
/-- The same hypotheses give irreducibility over every extension field,
using the density and scalar extension theorems of the pinned library. -/
theorem absolutely_irreducible_of_rank_two {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] (Y : Subgroup (W ≃ₗ[ZMod 2] W))
    (htrans : ∀ x y : W, x ≠ 0 → y ≠ 0 → ∃ g ∈ Y, g x = y)
    (B : LinearMap.BilinForm (ZMod 2) W) (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (hY : ∀ g ∈ Y, ∀ x y, B (g x) (g y) = B x y)
    {d : ℕ} (hW : 2 < finrank (ZMod 2) W) (hd : finrank (ZMod 2) W = 2*d) (hodd : Odd d)
    (g : W ≃ₗ[ZMod 2] W) (hg : g ∈ Y)
    (hr : finrank (ZMod 2) ((g : W →ₗ[ZMod 2] W) - LinearMap.id).range = 2)
    {K : Type*} [Field K] [Algebra (ZMod 2) K] (U : Submodule K (K ⊗[ZMod 2] W))
    (hU : ∀ g ∈ Y, ∀ u ∈ U, (g : W →ₗ[ZMod 2] W).baseChange K u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  have hspan := span_eq_top_of_rank_two Y htrans B hAlt hB hY hW hd hodd g hg hr
  apply eq_bot_or_top_of_invariant (F := ZMod 2) (W := W) (E := K) U
  intro f
  refine absIrr_core (H := Y) (k := ZMod 2) (F := ZMod 2) (E := K) ?_ ?_ U ?_ f
  · intro a
    rw [hspan]
    exact Submodule.mem_top
  · intro a _
    exact ⟨a,fun _ => rfl⟩
  · intro a ha b hb u hu
    have he : b = (a : W →ₗ[ZMod 2] W) := LinearMap.ext hb
    rw [he]
    exact hU a ha u hu

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
