import AdditiveDichotomyRebuild.NativeWeilFusionCapacityIrreducible

/-! The two-factor rank inequality for actual binary special unitary
groups, with no semisimplicity of the original module. -/
namespace AdditiveDichotomyRebuild.NativeWeilFusionCapacity

open Representation NativeCFSGUnitaryModularDegrees
open CFSG.LieType.Universal.Unitary
open scoped MonoidAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

variable {K : Type} [Field K] [Finite K] [CharP K 2]
variable {r : ℕ}

theorem standardSU_perfect (hK : Nat.card K = 4) (hr : 5 ≤ r) :
    Group.IsPerfect (StandardSU K r) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (isQuasisimple_SU (p := 2) (f := 1) (by simpa using hK) (by omega)
    (fun h => by have := congrArg Prod.fst h; simp at this; omega)).1

/-- Both unitary factors act on an actual module in characteristic two.
By analyzing proper invariant subspaces and their quotients, the action
uses at least twice the minimum nontrivial simple degree. -/
theorem unitary_product_finrank_ge
    (hK : Nat.card K = 4) (hr : 5 ≤ r)
    {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K (StandardSU K r × StandardSU K r) V)
    (hleft : ∃ a, ρ (a, 1) ≠ 1) (hright : ∃ a, ρ (1, a) ≠ 1) :
    2 * r ≤ Module.finrank K V := by
  let G := StandardSU K r
  let : Group.IsPerfect G := standardSU_perfect hK hr
  suffices main : ∀ d : ℕ, ∀ {W : Type u} [AddCommGroup W] [Module K W]
      [FiniteDimensional K W] (σ : Representation K (G × G) W),
      Module.finrank K W = d → (∃ a, σ (a, 1) ≠ 1) →
      (∃ b, σ (1, b) ≠ 1) → 2 * r ≤ d by
    exact main _ ρ rfl hleft hright
  intro d
  induction d using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ σ hn hL hR
    by_cases hs : σ.IsIrreducible
    · rw [← hn]
      exact irreducible_product_finrank_ge (m := r) (fun π _ h => by
        apply irreducible_finrank_ge_n hK hr π
        obtain ⟨a, ha⟩ := h
        exact ⟨a, DFunLike.ne_iff.mp ha⟩) σ hL hR
    have hW : Nontrivial W := by
      by_contra h
      have : Subsingleton W := not_nontrivial_iff_subsingleton.mp h
      obtain ⟨a, ha⟩ := hL
      exact ha (LinearMap.ext fun _ => Subsingleton.elim _ _)
    have hbt : (⊥ : Subrepresentation σ) ≠ ⊤ := by
      obtain ⟨x, hx⟩ := exists_ne (0 : W)
      intro h
      have he : (⊥ : Submodule K W) = ⊤ := congrArg Subrepresentation.toSubmodule h
      have hm : x ∈ (⊥ : Submodule K W) := by rw [he]; trivial
      exact hx (by simpa using hm)
    let : Nontrivial (Subrepresentation σ) := ⟨⊥, ⊤, hbt⟩
    obtain ⟨S, hSb, hSt⟩ : ∃ S : Subrepresentation σ, S ≠ ⊥ ∧ S ≠ ⊤ := by
      by_contra! hnone
      exact hs ⟨fun S => by
        by_cases hb : S = ⊥
        · exact Or.inl hb
        · exact Or.inr (hnone S hb)⟩
    have hdim := S.toSubmodule.finrank_quotient_add_finrank
    have hSlt : Module.finrank K S.toSubmodule < n := by
      rw [← hn]
      exact Submodule.finrank_lt (fun h => hSt (Subrepresentation.toSubmodule_injective h))
    have hQlt : Module.finrank K (W ⧸ S.toSubmodule) < n := by
      let : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr
        (fun h => hSb (Subrepresentation.toSubmodule_injective h))
      have hpos : 0 < Module.finrank K S.toSubmodule := Module.finrank_pos
      omega
    rcases detects_sub_or_quotient σ S (MonoidHom.inl G G) hL with hLs | hLq
    · rcases detects_sub_or_quotient σ S (MonoidHom.inr G G) hR with hRs | hRq
      · exact (ih _ hSlt S.toRepresentation rfl hLs hRs).trans hSlt.le
      · have hl := unitary_module_finrank_ge hK hr (S.toRepresentation.comp (MonoidHom.inl G G)) hLs
        have hq := unitary_module_finrank_ge hK hr (S.quotient.comp (MonoidHom.inr G G)) hRq
        omega
    · rcases detects_sub_or_quotient σ S (MonoidHom.inr G G) hR with hRs | hRq
      · have hq := unitary_module_finrank_ge hK hr (S.quotient.comp (MonoidHom.inl G G)) hLq
        have hl := unitary_module_finrank_ge hK hr (S.toRepresentation.comp (MonoidHom.inr G G)) hRs
        omega
      · exact (ih _ hQlt S.quotient rfl hLq hRq).trans hQlt.le

end

end AdditiveDichotomyRebuild.NativeWeilFusionCapacity
