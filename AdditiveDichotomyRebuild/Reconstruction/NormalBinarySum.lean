import AdditiveDichotomyRebuild.Reconstruction.NormalFiniteOrbitChain
import Mathlib.LinearAlgebra.Prod

/-!
# The external direct sum of two disjoint subspaces

If two subspaces have zero intersection, addition gives a linear equivalence
from their product to their sum. This is the binary step in an
`OrbitDirectChain`.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Addition with codomain the actual supremum subspace. -/
def binarySumMap (Q S : Submodule K V) : Q × S →ₗ[K] (Q ⊔ S : Submodule K V) where
  toFun x := ⟨(x.1 : V) + (x.2 : V),
    (Q ⊔ S).add_mem ((show Q ≤ Q ⊔ S from le_sup_left) x.1.property)
      ((show S ≤ Q ⊔ S from le_sup_right) x.2.property)⟩
  map_add' x y := by ext; simp; abel
  map_smul' a x := by ext; simp [smul_add]

theorem binarySumMap_injective (Q S : Submodule K V) (h : S ⊓ Q = ⊥) :
    Function.Injective (binarySumMap Q S) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm
  · intro x hx
    have he : (x.1 : V) + (x.2 : V) = 0 := congrArg Subtype.val hx
    have hs : (x.2 : V) ∈ Q := by
      have heq : (x.2 : V) = -(x.1 : V) := eq_neg_of_add_eq_zero_right he
      rw [heq]
      exact Q.neg_mem x.1.property
    have hz : (x.2 : V) = 0 := by
      have hm : (x.2 : V) ∈ S ⊓ Q := ⟨x.2.property, hs⟩
      rwa [h] at hm
    have hz1 : (x.1 : V) = 0 := by simpa [hz] using he
    have hx0 : x = 0 := by
      apply Prod.ext <;> apply Subtype.ext
      · exact hz1
      · exact hz
    simpa [hx0]
  · exact bot_le

theorem binarySumMap_surjective (Q S : Submodule K V) :
    Function.Surjective (binarySumMap Q S) := by
  intro x
  obtain ⟨q, hq, s, hs, he⟩ := Submodule.mem_sup.mp x.property
  refine ⟨(⟨q, hq⟩, ⟨s, hs⟩), ?_⟩
  apply Subtype.ext
  exact he

noncomputable def binarySumEquiv (Q S : Submodule K V) (h : S ⊓ Q = ⊥) :
    (Q × S) ≃ₗ[K] (Q ⊔ S : Submodule K V) :=
  LinearEquiv.ofBijective (binarySumMap Q S)
    ⟨binarySumMap_injective Q S h, binarySumMap_surjective Q S⟩

@[simp] theorem binarySumEquiv_apply (Q S : Submodule K V) (h : S ⊓ Q = ⊥)
    (q : Q) (s : S) :
    ((binarySumEquiv Q S h (q, s) : (Q ⊔ S : Submodule K V)) : V) =
      (q : V) + (s : V) := rfl

end AdditiveDichotomyRebuild.NormalInvariantTransport
