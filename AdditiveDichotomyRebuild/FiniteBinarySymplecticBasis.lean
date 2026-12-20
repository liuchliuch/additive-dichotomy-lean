import Mathlib

/-! # Symplectic bases over F₂ from nondegeneracy and alternation

A partial canonical family is linearly independent. Explicit removal of its
symplectic coordinates splits off its orthogonal remainder. Whenever the
family does not span, nondegeneracy produces another hyperbolic pair in that
remainder. Finite dimension bounds the number of pairs, so a maximal family
is a basis. Even dimension is a conclusion.
-/
namespace AdditiveDichotomyRebuild.FiniteBinarySymplecticBasis
open Module LinearMap
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev F₂ := ZMod 2
variable {V : Type*} [AddCommGroup V] [Module F₂ V]
variable (B : LinearMap.BilinForm F₂ V)

structure Family (n : ℕ) where
  e : Fin n → V
  f : Fin n → V
  ee : ∀ i j, B (e i) (e j) = 0
  ff : ∀ i j, B (f i) (f j) = 0
  ef : ∀ i j, B (e i) (f j) = if i = j then 1 else 0
  fe : ∀ i j, B (f i) (e j) = if i = j then 1 else 0

namespace Family
variable {B} {n : ℕ} (S : Family B n)

def vectors : Fin n ⊕ Fin n → V := Sum.elim S.e S.f

def space : Submodule F₂ V := Submodule.span F₂ (Set.range S.vectors)

def projection (x : V) : V :=
  (∑ i, B (S.f i) x • S.e i) + (∑ i, B (S.e i) x • S.f i)

def remainder (x : V) : V := x - S.projection x

@[simp] theorem e_projection (i : Fin n) (x : V) :
    B (S.e i) (S.projection x) = B (S.e i) x := by
  simp [projection, map_sum, S.ee, S.ef]

@[simp] theorem f_projection (i : Fin n) (x : V) :
    B (S.f i) (S.projection x) = B (S.f i) x := by
  simp [projection, map_sum, S.ff, S.fe]

@[simp] theorem e_remainder (i : Fin n) (x : V) : B (S.e i) (S.remainder x) = 0 := by
  simp [remainder]

@[simp] theorem f_remainder (i : Fin n) (x : V) : B (S.f i) (S.remainder x) = 0 := by
  simp [remainder]

theorem projection_mem (x : V) : S.projection x ∈ S.space := by
  apply Submodule.add_mem
  · apply Submodule.sum_mem; intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  · apply Submodule.sum_mem; intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨Sum.inr i, rfl⟩

theorem remainder_ne_zero {x : V} (hx : x ∉ S.space) : S.remainder x ≠ 0 := by
  intro h
  have he : x = S.projection x := sub_eq_zero.mp h
  exact hx (he ▸ S.projection_mem x)

theorem linearIndependent : LinearIndependent F₂ S.vectors := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  cases i with
  | inl i =>
    have h := congrArg (B (S.f i)) hc
    simpa [vectors, Fintype.sum_sum_type, map_sum, S.fe, S.ff] using h
  | inr i =>
    have h := congrArg (B (S.e i)) hc
    simpa [vectors, Fintype.sum_sum_type, map_sum, S.ef, S.ee] using h

include S in
theorem pairs_bound [FiniteDimensional F₂ V] : 2 * n ≤ finrank F₂ V := by
  have h := S.linearIndependent.fintype_card_le_finrank
  simpa [Fintype.card_sum, two_mul] using h

/-- The orthogonal remainder removes exactly the previously chosen coordinates. -/
theorem left_remainder (x y : V)
    (he : ∀ i, B x (S.e i) = 0) (hf : ∀ i, B x (S.f i) = 0) :
    B x (S.remainder y) = B x y := by
  simp [remainder, projection, map_sum, he, hf]

end Family

theorem symmetric_of_alternating (hB : B.IsAlt) (x y : V) : B x y = B y x := by
  simpa only [ZMod.neg_eq_self_mod_two] using hB.neg_eq x y

def emptyFamily : Family B 0 where
  e := Fin.elim0
  f := Fin.elim0
  ee := fun i => Fin.elim0 i
  ff := fun i => Fin.elim0 i
  ef := fun i => Fin.elim0 i
  fe := fun i => Fin.elim0 i

/-- Add a hyperbolic plane inside the orthogonal remainder. -/
def extendFamily {n : ℕ} (S : Family B n) (hB : B.IsAlt) (x y : V)
    (hxe : ∀ i, B (S.e i) x = 0) (hxf : ∀ i, B (S.f i) x = 0)
    (hye : ∀ i, B (S.e i) y = 0) (hyf : ∀ i, B (S.f i) y = 0)
    (hxy : B x y = 1) : Family B (n + 1) := by
  have hex (i) : B x (S.e i) = 0 := (symmetric_of_alternating B hB _ _).trans (hxe i)
  have hfx (i) : B x (S.f i) = 0 := (symmetric_of_alternating B hB _ _).trans (hxf i)
  have hey (i) : B y (S.e i) = 0 := (symmetric_of_alternating B hB _ _).trans (hye i)
  have hfy (i) : B y (S.f i) = 0 := (symmetric_of_alternating B hB _ _).trans (hyf i)
  have hyx : B y x = 1 := (symmetric_of_alternating B hB _ _).trans hxy
  refine ⟨Fin.cons x S.e, Fin.cons y S.f, ?_, ?_, ?_, ?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [hB.self_eq_zero, hex, hxe, S.ee]
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [hB.self_eq_zero, hfy, hyf, S.ff]
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [hxy, hfx, hye, S.ef]; exact (Fin.succ_ne_zero _).symm
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [hyx, hey, hxf, S.fe]; exact (Fin.succ_ne_zero _).symm

/-- Nondegeneracy provides a new plane whenever the current family fails to span. -/
theorem extension_exists {n : ℕ} (S : Family B n) (hB : B.IsAlt)
    (hnd : B.Nondegenerate) (hsp : S.space ≠ ⊤) : Nonempty (Family B (n + 1)) := by
  have hx : ∃ x : V, x ∉ S.space := by
    by_contra! h
    apply hsp
    exact top_unique (fun x _ => h x)
  obtain ⟨u, hu⟩ := hx
  let x := S.remainder u
  have hxn : x ≠ 0 := S.remainder_ne_zero hu
  have hz : ∃ z : V, B x z ≠ 0 := by
    by_contra! h
    exact hxn (hnd.1 x h)
  obtain ⟨z, hz⟩ := hz
  let y := S.remainder ((B x z)⁻¹ • z)
  have he (i) : B x (S.e i) = 0 := by
    rw [symmetric_of_alternating B hB]
    exact S.e_remainder i u
  have hf (i) : B x (S.f i) = 0 := by
    rw [symmetric_of_alternating B hB]
    exact S.f_remainder i u
  have hxy : B x y = 1 := by
    rw [Family.left_remainder _ _ _ he hf]
    simp [hz]
  exact ⟨extendFamily B S hB x y
    (fun i => S.e_remainder i u) (fun i => S.f_remainder i u)
    (fun i => S.e_remainder i _) (fun i => S.f_remainder i _) hxy⟩

/-- Finite dimension forces the extension process to reach a spanning family. -/
theorem spanning_family_exists [FiniteDimensional F₂ V]
    (hB : B.IsAlt) (hnd : B.Nondegenerate) :
    ∃ n : ℕ, ∃ S : Family B n, S.space = ⊤ := by
  classical
  let Q : ℕ → Prop := fun n => Nonempty (Family B n)
  let n := Nat.findGreatest Q (finrank F₂ V)
  have hn : Q n := Nat.findGreatest_spec (Nat.zero_le _) ⟨emptyFamily B⟩
  obtain ⟨S⟩ := hn
  refine ⟨n, S, ?_⟩
  by_contra hsp
  obtain ⟨T⟩ := extension_exists B S hB hnd hsp
  have ht : n + 1 ≤ finrank F₂ V := by have hb := T.pairs_bound; omega
  have hm := Nat.le_findGreatest (P := Q) ht ⟨T⟩
  change n + 1 ≤ n at hm
  omega

/-- Existence of a genuine joint symplectic basis. Its even dimension is
proved internally and no coordinates or basis are supplied by the caller. -/
theorem symplectic_basis_exists [FiniteDimensional F₂ V]
    (hB : B.IsAlt) (hnd : B.Nondegenerate) :
    ∃ n : ℕ, ∃ b : Basis (Fin n ⊕ Fin n) F₂ V,
      finrank F₂ V = 2 * n ∧
      (∀ i j, B (b (Sum.inl i)) (b (Sum.inl j)) = 0) ∧
      (∀ i j, B (b (Sum.inr i)) (b (Sum.inr j)) = 0) ∧
      (∀ i j, B (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then 1 else 0) ∧
      (∀ i j, B (b (Sum.inr i)) (b (Sum.inl j)) = if i = j then 1 else 0) := by
  obtain ⟨n, S, hS⟩ := spanning_family_exists B hB hnd
  let b := Basis.mk S.linearIndependent (show ⊤ ≤ Submodule.span F₂ (Set.range S.vectors) by
    rw [← Family.space, hS])
  refine ⟨n, b, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Fintype.card_sum, two_mul] using Module.finrank_eq_card_basis b
  · simpa only [b, Basis.mk_apply, Family.vectors, Sum.elim_inl] using S.ee
  · simpa only [b, Basis.mk_apply, Family.vectors, Sum.elim_inr] using S.ff
  · simpa only [b, Basis.mk_apply, Family.vectors, Sum.elim_inl, Sum.elim_inr] using S.ef
  · simpa only [b, Basis.mk_apply, Family.vectors, Sum.elim_inl, Sum.elim_inr] using S.fe

end
end AdditiveDichotomyRebuild.FiniteBinarySymplecticBasis
