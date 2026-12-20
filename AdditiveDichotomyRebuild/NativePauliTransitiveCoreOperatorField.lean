import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherAbelianNormalizer
import Mathlib.Data.Set.Card

/-! Transitivity of the ambient normalizer forces the commutative operator
algebra of an abelian normal subgroup to be a field, even when the
subgroup alone is reducible. Conjugation and the operator algebra are
imported from Axiom Math's abelian normalizer analysis. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open Module
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] [Nontrivial V]
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "GL₂" => LinearMap.GeneralLinearGroup (ZMod 2) V
local notation "End₂" => Module.End (ZMod 2) V

/-- A transitive normalizer makes every nonzero element of the abelian
operator algebra invertible. The kernels of evaluation at all nonzero
vectors have equal finite cardinality. -/
theorem transitive_normalizer_operatorAlgebra_isField
    {U T : Subgroup GL₂} (hTU : T ≤ U) (hTn : (T.subgroupOf U).Normal)
    (hcomm : ∀ g ∈ T, ∀ h ∈ T, g * h = h * g)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ U, (g : End₂) x = y) :
    IsField (operatorAlgebra T) := by
  let R := operatorAlgebra T
  have : Finite End₂ := Module.finite_of_finite (ZMod 2)
  have : Finite R := Subtype.finite
  let K (v : V) : Set R := {a | (a : End₂) v = 0}
  let conjugation := operatorConjHom (conj_mem_of_subgroupOf_normal hTU hTn)
  have hcard (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) : (K x).ncard = (K y).ncard := by
    obtain ⟨g,hg,hxy⟩ := htrans x y hx hy
    let g' : U := ⟨g,hg⟩
    let a := conjugation g'
    change Nat.card (K x) = Nat.card (K y)
    apply Nat.card_congr
    apply a.toEquiv.subtypeEquiv
    intro b
    change (b : End₂) x = 0 ↔ ((a b : R) : End₂) y = 0
    have hh := operatorConjHom_apply_apply (conj_mem_of_subgroupOf_normal hTU hTn) g' b x
    change (g : End₂) ((b : End₂) x) = ((a b : R) : End₂) ((g : End₂) x) at hh
    rw [← hxy,← hh]
    constructor
    · intro hb
      rw [hb,map_zero]
    · intro hb
      exact g.toLinearEquiv.injective (hb.trans (map_zero (g : End₂)).symm)
  have hsame (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (h : K x ⊆ K y) : K x = K y :=
    Set.eq_of_subset_of_ncard_le h (hcard x y hx hy).symm.le (Set.toFinite _)
  have hmul (a : R) (x : V) : K x ⊆ K ((a : End₂) x) := by
    intro b hb
    change (b : End₂) ((a : End₂) x) = 0
    change (b : End₂) x = 0 at hb
    have h := congrArg (fun f : End₂ => f x) (mul_comm_of_mem_operatorAlgebra hcomm b.2 a.2)
    change (b : End₂) ((a : End₂) x) = (a : End₂) ((b : End₂) x) at h
    rw [h,hb,map_zero]
  have hker (a : R) (ha : a ≠ 0) (v : V) (hv : (a : End₂) v = 0) : v = 0 := by
    by_contra hv0
    obtain ⟨w,hw⟩ : ∃ w : V, (a : End₂) w ≠ 0 := by
      by_contra! h
      exact ha (Subtype.ext (LinearMap.ext h))
    have hw0 : w ≠ 0 := fun h => hw (by rw [h,map_zero])
    have hwv : (a : End₂) (w+v) = (a : End₂) w := by rw [map_add,hv,add_zero]
    have hsum : w+v ≠ 0 := fun h => hw (by rw [← hwv,h,map_zero])
    have hwEq := hsame w ((a : End₂) w) hw0 hw (hmul a w)
    have hsumEq : K (w+v) = K ((a : End₂) w) :=
      hsame _ _ hsum hw (hwv ▸ hmul a (w+v))
    have hsubset : K w ⊆ K v := by
      intro b hb
      have h : b ∈ K (w+v) := (hsumEq.trans hwEq.symm).symm ▸ hb
      change (b : End₂) (w+v) = 0 at h
      change (b : End₂) w = 0 at hb
      change (b : End₂) v = 0
      rwa [map_add,hb,zero_add] at h
    have h : a ∈ K w := (hsame w v hw0 hv0 hsubset).symm ▸ (show a ∈ K v from hv)
    exact hw h
  refine ⟨⟨0,1,fun h => ?_⟩,fun {a b} => Subtype.ext
    (mul_comm_of_mem_operatorAlgebra hcomm a.2 b.2),fun {a} ha => ?_⟩
  · obtain ⟨v,hv⟩ := exists_ne (0 : V)
    have h' := congrArg (fun a : R => (a : End₂) v) h
    exact hv (by simpa using h'.symm)
  · have hm : Function.Injective (fun b : R => a*b) := by
      intro b c h
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      have he := congrArg (fun b : R => (b : End₂) v) h
      change (a : End₂) ((b : End₂) v) = (a : End₂) ((c : End₂) v) at he
      exact sub_eq_zero.mp (hker a ha ((b : End₂) v-(c : End₂) v) (by rw [map_sub,he,sub_self]))
    exact Finite.surjective_of_injective hm 1

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
