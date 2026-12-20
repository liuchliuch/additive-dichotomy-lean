import AdditiveDichotomyRebuild.NativePauliRankThreeCore
import CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.Bridge

/-! A rank-three binary quadratic action has at most four commuting
endomorphisms. The quadratic form itself recovers any nontrivial one
from the polar diagonal. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open NativeBinaryQuadraticLevels QuadraticMap Module
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.ClassicalGroups.Orthogonal

noncomputable section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
variable {A : QuadraticForm (ZMod 2) V} {Q : Subgroup (V ≃ₗ[ZMod 2] V)}
variable {k : ℕ} {ε : Bool}

private def level (A : QuadraticForm (ZMod 2) V) (t : ZMod 2) : Set V :=
  {x | x ≠ 0 ∧ A x = t}

private theorem distinct_level_cards (hstd : IsStdSpace ε A (k+1)) :
    Nat.card (level A 0) ≠ Nat.card (level A 1) := by
  have hbin : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by decide
  have h0 : level A 0 = (singular A : Set V) := by
    ext x
    simp [level,singular,and_comm]
  have h1 : level A 1 = (nonsingular A : Set V) := by
    ext x
    simp only [level,Set.mem_ofPred_eq,nonsingular,Finset.mem_coe,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,h⟩
      exact (hbin _).mpr h
    · intro h
      exact ⟨fun hx => h (hx ▸ map_zero A),(hbin _).mp h⟩
  rw [h0,h1,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_coe_finset,Set.ncard_coe_finset]
  intro h
  have he := congrArg (fun s : ℕ => (s:ℤ)) h
  obtain ⟨hs,hn⟩ := level_cardinalities hstd
  rw [hs,hn] at he
  have hp : (0:ℤ) < 2^k := by positivity
  cases ε <;> simp at he <;> omega

/-- The two sizes distinguish the actual quadratic levels, so a commuting
binary automorphism preserves the quadratic form. -/
theorem commuting_label_automorphism_preserves_quadratic
    (hstd : IsStdSpace ε A (k+1)) (hQ : ∀ (g : Q) x, A (g.val x) = A x)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (f : V ≃ₗ[ZMod 2] V) (hf : ∀ (g : Q) x, f (g.val x) = g.val (f x))
    (x : V) : A (f x) = A x := by
  by_cases hx : x = 0
  · rw [hx,map_zero]
  have hF (y : V) : f y ≠ 0 ↔ y ≠ 0 := by
    constructor
    · intro h hy
      exact h (hy ▸ f.map_zero)
    · intro h hy
      exact h (f.injective (hy.trans f.map_zero.symm))
  have hlevel (y : V) : y ∈ level A (A x) ↔ f y ∈ level A (A (f x)) := by
    constructor
    · rintro ⟨hy,hxy⟩
      obtain ⟨g,hg⟩ := htrans x y hx hy hxy.symm
      refine ⟨(hF y).mpr hy,?_⟩
      rw [← hg,hf,hQ]
    · rintro ⟨hy,hxy⟩
      have hy' := (hF y).mp hy
      obtain ⟨g,hg⟩ := htrans (f x) (f y) ((hF x).mpr hx) hy hxy.symm
      refine ⟨hy',?_⟩
      rw [← f.injective ((hf g x).trans hg),hQ]
  have hc := Nat.card_congr (f.toEquiv.subtypeEquiv hlevel)
  have hbin : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hbin (A x) with h₀ | h₁ <;> rcases hbin (A (f x)) with h'₀ | h'₁
  · exact h'₀.trans h₀.symm
  · exact (distinct_level_cards hstd (h₀ ▸ h'₁ ▸ hc)).elim
  · exact (distinct_level_cards hstd (h₁ ▸ h'₀ ▸ hc.symm)).elim
  · exact h'₁.trans h₁.symm

omit [Fintype V] [DecidableEq V] in
private theorem two_add_self (x : V) : x+x = 0 := by
  rw [← two_smul (ZMod 2) x,show (2:ZMod 2) = 0 by decide,zero_smul]

private theorem commuting_end_preserves (hk : 2 ≤ k) (hstd : IsStdSpace ε A (k+1))
    (hQ : ∀ (g : Q) x, A (g.val x) = A x)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (f : Module.End (ZMod 2) V) (h₀ : f ≠ 0) (hf : ∀ (g : Q) x, f (g.val x) = g.val (f x))
    (x : V) : A (f x) = A x := by
  obtain ⟨hfd,hd,hnd⟩ : FiniteDimensional (ZMod 2) V ∧
      finrank (ZMod 2) V = 2*(k+1) ∧ A.polarBilin.Nondegenerate := by
    cases ε
    · obtain ⟨e,he⟩ := hstd
      exact isometry_minus_facts (by omega) e he
    · obtain ⟨e,he⟩ := hstd
      exact isometry_plus_facts e he
  let _ := hfd
  let ρ : Representation (ZMod 2) Q V :=
    { toFun := fun g => g.val.toLinearMap
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hker : ∀ g : Q, ∀ v ∈ f.ker, ρ g v ∈ f.ker := by
    intro g v hv
    change f (g.val v) = 0
    rw [hf,LinearMap.mem_ker.mp hv,map_zero]
  have hb : f.ker = ⊥ := (invariant_eq_bot_or_top hnd (by omega) ρ htrans f.ker hker).resolve_right
    (fun h => h₀ (LinearMap.ker_eq_top.mp h))
  have hi := LinearMap.ker_eq_bot.mp hb
  let e := LinearEquiv.ofBijective f ⟨hi,(Finite.injective_iff_surjective).mp hi⟩
  exact commuting_label_automorphism_preserves_quadratic hstd hQ htrans e hf x

/-- A commuting endomorphism outside the binary scalars determines the
quadratic form by its polar diagonal. -/
theorem quadratic_eq_polar_of_commuting_end (hk : 2 ≤ k) (hstd : IsStdSpace ε A (k+1))
    (hQ : ∀ (g : Q) x, A (g.val x) = A x)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (f : Module.End (ZMod 2) V) (h₀ : f ≠ 0) (h₁ : f ≠ 1)
    (hf : ∀ (g : Q) x, f (g.val x) = g.val (f x)) (x : V) :
    A x = A.polarBilin (f x) x := by
  have hsum : f+1 ≠ 0 := fun h => h₁ (LinearMap.ext fun y => by
    have hy : f y + y = 0 := DFunLike.congr_fun h y
    exact add_right_cancel (hy.trans (two_add_self y).symm))
  have hcomm : ∀ (g : Q) y, (f+1) (g.val y) = g.val ((f+1) y) := by
    intro g y
    simp [hf]
  have hx : A (f x + x) = A x :=
    commuting_end_preserves hk hstd hQ htrans (f+1) hsum hcomm x
  have hy := commuting_end_preserves hk hstd hQ htrans f h₀ hf x
  calc
    A x = A (f x + x) := hx.symm
    _ = A.polarBilin (f x) x := by
      rw [QuadraticMap.map_add A (f x) x,hy]
      change A x + A x + A.polarBilin (f x) x = _
      have h2 : A x + A x = 0 := by
        have h : ∀ a : ZMod 2, a + a = 0 := by decide
        exact h (A x)
      rw [h2,zero_add]

/-- Any two commuting endomorphisms outside the binary scalars are
equal or add to the identity. -/
theorem rank_three_nonscalar_commuting_endo_unique (hk : 2 ≤ k)
    (hstd : IsStdSpace ε A (k+1))
    (hQ : ∀ (g : Q) x, A (g.val x) = A x)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (f g : Module.End (ZMod 2) V) (hf₀ : f ≠ 0) (hf₁ : f ≠ 1) (hg₀ : g ≠ 0) (hg₁ : g ≠ 1)
    (hf : ∀ (u : Q) x, f (u.val x) = u.val (f x))
    (hg : ∀ (u : Q) x, g (u.val x) = u.val (g x)) : f = g ∨ f+g = 1 := by
  by_cases h₀ : f+g = 0
  · exact Or.inl (LinearMap.ext fun x => by
      have hx : f x + g x = 0 := DFunLike.congr_fun h₀ x
      exact add_right_cancel (hx.trans (two_add_self (g x)).symm))
  by_cases h₁ : f+g = 1
  · exact Or.inr h₁
  have hsum : ∀ (u : Q) x, (f+g) (u.val x) = u.val ((f+g) x) := fun u x => by simp [hf,hg]
  obtain ⟨_,x,hx⟩ := exists_quadratic_level_witnesses (by omega) hstd
  have he := quadratic_eq_polar_of_commuting_end hk hstd hQ htrans (f+g) h₀ h₁ hsum x
  have hF := quadratic_eq_polar_of_commuting_end hk hstd hQ htrans f hf₀ hf₁ hf x
  have hG := quadratic_eq_polar_of_commuting_end hk hstd hQ htrans g hg₀ hg₁ hg x
  change A x = A.polarBilin (f x + g x) x at he
  rw [map_add,LinearMap.add_apply,← hF,← hG] at he
  have h2 : ∀ z : ZMod 2, z+z = 0 := by decide
  exact (hx (he.trans (h2 _))).elim

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
