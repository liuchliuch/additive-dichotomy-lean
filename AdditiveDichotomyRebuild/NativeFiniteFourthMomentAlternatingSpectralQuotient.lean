import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingSpectralCommutant
import Mathlib.RepresentationTheory.Maschke
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! An irreducible quotient of a polynomial-commutant representation
is linearly equivalent to a whole eigenspace of its generating operator. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Representation FiniteMomentCommutant
open scoped MonoidAlgebra Polynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {G V W : Type*} [Group G] [Finite G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]

private theorem intertwiner_scalar_on_irreducible
    (σ : Representation ℂ G W) [IsIrreducible σ] (F : IntertwiningMap σ σ) :
    ∃ c : ℂ, ∀ x, F x = c • x := by
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue F.toLinearMap
  let U : Subrepresentation σ := ⟨Module.End.eigenspace F.toLinearMap c, by
    intro g x hx
    apply Module.End.mem_eigenspace_iff.mpr
    have he : F x = c • x := Module.End.mem_eigenspace_iff.mp hx
    change F (σ g x) = c • σ g x
    rw [F.isIntertwining, he, map_smul]⟩
  have hne : U ≠ ⊥ := by
    intro h
    apply hc
    change Module.End.eigenspace F.toLinearMap c = ⊥
    exact congrArg Subrepresentation.toSubmodule h
  have ht : U = ⊤ := (eq_bot_or_eq_top U).resolve_left hne
  refine ⟨c, fun x => Module.End.mem_eigenspace_iff.mp ?_⟩
  change x ∈ U
  rw [ht]
  trivial

/-- A faithful comparison of a quotient to an actual eigenspace, using
the invariant splitting of the quotient over the characteristic-zero
group algebra. -/
theorem irreducible_quotient_equiv_eigenspace_of_polynomial_commutant
    (σ : Representation ℂ G V) (τ : Representation ℂ G W) [IsIrreducible τ]
    (T : Module.End ℂ V) (hT : T ∈ commutant σ)
    (hp : ∀ S : Module.End ℂ V, S ∈ commutant σ → ∃ q : ℂ[X], Polynomial.aeval T q = S)
    (F : IntertwiningMap σ τ) (hF : Function.Surjective F) :
    ∃ c : ℂ, Nonempty (W ≃ₗ[ℂ] T.eigenspace c) := by
  let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let Q := IntertwiningMap.equivLinearMapAsModule σ τ F
  have hQ : Function.Surjective Q := hF
  obtain ⟨U,hU⟩ := MonoidAlgebra.Submodule.exists_isCompl Q.ker
  let Q' := Q.comp U.subtype
  have hQi : Function.Injective Q' := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    have hu₁ : u.val ∈ Q.ker := LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hu)
    have hu₂ : u.val ∈ Q.ker ⊓ U := ⟨hu₁,u.property⟩
    rw [hU.inf_eq_bot] at hu₂
    exact (show u = 0 from Subtype.ext (by simpa using hu₂)) ▸ Submodule.zero_mem _
  have hQs : Function.Surjective Q' := by
    intro y
    obtain ⟨x,hx⟩ := hQ y
    have ht : x ∈ Q.ker ⊔ U := by rw [hU.sup_eq_top]; trivial
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp ht
    refine ⟨⟨b,hb⟩, ?_⟩
    change Q b = y
    rw [← hab, map_add, LinearMap.mem_ker.mp ha, zero_add] at hx
    exact hx
  let e := LinearEquiv.ofBijective Q' ⟨hQi,hQs⟩
  let J := U.subtype.comp e.symm.toLinearMap
  have hJ : Q.comp J = LinearMap.id := by
    apply LinearMap.ext
    exact e.apply_symm_apply
  let S := (IntertwiningMap.equivLinearMapAsModule τ σ).symm J
  have hS (x : W) : F (S x) = x := by
    have he := LinearMap.congr_fun hJ x
    exact he
  have hSi : Function.Injective S := fun x y h => (hS x).symm.trans ((congrArg F h).trans (hS y))
  let P := S.comp F
  let L : IntertwiningMap σ σ := ⟨T,(mem_commutant_iff σ T).mp hT⟩
  obtain ⟨c,hc⟩ := intertwiner_scalar_on_irreducible τ (F.comp (L.comp S))
  have hP : P.toLinearMap ∈ commutant σ := by
    apply (mem_commutant_iff σ _).mpr
    intro g
    apply LinearMap.ext
    intro x
    exact IntertwiningMap.isIntertwining σ σ P g x
  obtain ⟨q,hq⟩ := hp P.toLinearMap hP
  have hComm : T * P.toLinearMap = P.toLinearMap * T := by
    rw [← hq]
    have h := congrArg (Polynomial.aeval T) (mul_comm (Polynomial.X : ℂ[X]) q)
    simpa only [map_mul, Polynomial.aeval_X] using h
  have hPT (x : W) : T (S x) = c • S x := by
    have h := LinearMap.congr_fun hComm (S x)
    change T (S (F (S x))) = S (F (T (S x))) at h
    rw [hS] at h
    have hc' : F (T (S x)) = c • x := hc x
    rw [h, hc', map_smul]
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  have hSx : S x ≠ 0 := fun h => hx (hSi (h.trans S.toLinearMap.map_zero.symm))
  have hqx : q.eval c = 1 := by
    have he := Module.End.aeval_apply_of_mem_apply_eq_smul (p := q) (hPT x)
    rw [hq] at he
    change S (F (S x)) = q.eval c • S x at he
    rw [hS] at he
    apply smul_left_injective ℂ hSx
    exact he.symm.trans (one_smul ℂ (S x)).symm
  let E := T.eigenspace c
  let f : W →ₗ[ℂ] E := S.toLinearMap.codRestrict E (fun x => Module.End.mem_eigenspace_iff.mpr (hPT x))
  let g : E →ₗ[ℂ] W := F.toLinearMap.comp E.subtype
  refine ⟨c, ⟨LinearEquiv.ofLinearMap f g ?_ ?_⟩⟩
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    change S (F v.val) = v.val
    have h := Module.End.aeval_apply_of_mem_apply_eq_smul (p := q)
      (Module.End.mem_eigenspace_iff.mp v.property)
    rw [hq, hqx, one_smul] at h
    exact h
  · apply LinearMap.ext
    intro x
    exact hS x

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
