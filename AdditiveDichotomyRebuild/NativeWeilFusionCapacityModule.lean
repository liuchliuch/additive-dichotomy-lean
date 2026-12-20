import AdditiveDichotomyRebuild.NativeCFSGModularSections
import AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees
import AdditiveDichotomyRebuild.NativeWeilFusionCapacityCenterless
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RepresentationTheory.Invariants

/-! Degree estimates for two commuting special unitary factors in the
defining characteristic, using actual invariant subspaces and quotients. -/
namespace AdditiveDichotomyRebuild.NativeWeilFusionCapacity

open Representation NativeCFSGUnitaryModularDegrees NativeCFSGModularSections
open scoped MonoidAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {k A B V : Type*} [Field k] [Group A] [Group B]
variable [AddCommGroup V] [Module k V]

/-- A perfect group acting by pairwise commuting operators acts trivially. -/
theorem perfect_eq_one_of_commute {D : Type*} [Monoid D] [Group.IsPerfect A]
    (f : A →* D) (h : ∀ a b, Commute (f a) (f b)) (a : A) : f a = 1 := by
  let φ := f.toHomUnits
  let : Group.IsPerfect φ.range := Group.IsPerfect.range φ
  let : IsMulCommutative φ.range := IsMulCommutative.of_comm (by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    apply Subtype.ext
    apply Units.ext
    exact (h x y).eq)
  have he : φ.rangeRestrict a = 1 := Group.IsPerfect.subsingleton_of_isMulCommutative.elim _ _
  exact congrArg (fun y : φ.range => (y.val : D)) he

/-- Detect a nontrivial perfect factor on an invariant subspace or its
quotient. If both actions were trivial, the original image would consist
of pairwise commuting block-upper-unitriangular operators. -/
theorem detects_sub_or_quotient [Group.IsPerfect A]
    (ρ : Representation k B V) (S : Subrepresentation ρ) (i : A →* B)
    (h : ∃ a, ρ (i a) ≠ 1) :
    (∃ a, S.toRepresentation (i a) ≠ 1) ∨ (∃ a, S.quotient (i a) ≠ 1) := by
  by_contra! ht
  obtain ⟨a, ha⟩ := h
  let δ (x : A) : Module.End k V := ρ (i x) - 1
  have hδ (x : A) (v : V) : δ x v ∈ S.toSubmodule := by
    have he := congrArg
      (fun f : Module.End k (V ⧸ S.toSubmodule) => f (Submodule.Quotient.mk v)) (ht.2 x)
    change Submodule.Quotient.mk (ρ (i x) v) = Submodule.Quotient.mk v at he
    exact (Submodule.Quotient.eq S.toSubmodule).mp he
  have hs (x : A) (w : V) (hw : w ∈ S.toSubmodule) : ρ (i x) w = w := by
    have he := congrArg (fun f : Module.End k S.toSubmodule => f ⟨w, hw⟩) (ht.1 x)
    exact congrArg Subtype.val he
  have hρδ (x : A) (v : V) : ρ (i x) v = v + δ x v := by
    change ρ (i x) v = v + (ρ (i x) v - v)
    abel
  apply ha
  apply perfect_eq_one_of_commute (ρ.comp i) _ a
  intro x y
  apply LinearMap.ext
  intro v
  have he (x y : A) : ρ (i x) (ρ (i y) v) = v + δ x v + δ y v := by
    rw [hρδ y v, map_add, hs x _ (hδ y v), hρδ x v]
  change ρ (i x) (ρ (i y) v) = ρ (i y) (ρ (i x) v)
  rw [he, he]
  abel

variable {K : Type} [Field K] [Finite K] [CharP K 2] {r : ℕ}

/-- The CFSG simple-module estimate gives a bound on every nontrivial
module of the actual binary special unitary group. -/
theorem unitary_module_finrank_ge [Module K V]
    [FiniteDimensional K V] (hK : Nat.card K = 4) (hr : 5 ≤ r)
    (ρ : Representation K (StandardSU K r) V)
    [Group.IsPerfect (StandardSU K r)]
    (hρ : ∃ a, ρ a ≠ 1) : r ≤ Module.finrank K V := by
  have hnt : ¬ ρ.IsTrivial := fun h => by
    obtain ⟨a, ha⟩ := hρ
    exact ha (isTrivial_def ρ a)
  obtain ⟨D⟩ := perfect_nontrivial_action_has_irreducible_section ρ hnt
  have := D.irreducible
  have hD : HasNontrivialAction D.action := by
    unfold HasNontrivialAction
    by_contra! hn
    apply D.nontrivial
    exact ⟨fun g => LinearMap.ext (hn g)⟩
  exact (irreducible_finrank_ge_n hK hr D.action hD).trans D.dimension_le

end

end AdditiveDichotomyRebuild.NativeWeilFusionCapacity
