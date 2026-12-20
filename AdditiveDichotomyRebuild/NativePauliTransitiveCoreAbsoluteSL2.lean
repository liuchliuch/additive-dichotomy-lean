import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSL2

/-! Steinberg's mod-two representation theory excludes `SL₂(2^s)` on the
absolutely irreducible binary module at an odd prime width. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module CFSG.QuasithinUnique.Setup.SL2Modules
open scoped MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

/-- In defining characteristic, an irreducible binary representation of
`SL₂(2^s)` whose commuting operators are binary scalars has degree a power of two. -/
theorem finrank_eq_power_of_two_of_binary_SL2_scalar_commutant
    {s : ℕ} (hs : 1 ≤ s) (hF : Fintype.card F = 2^s)
    (ρ : Representation (ZMod 2) SL(2,F) V) (hirr : ρ.IsIrreducible)
    (hnt : ∃ g, ρ g ≠ 1)
    (hcomm : ∀ f : Module.End (ZMod 2) V, (∀ g v, f (ρ g v) = ρ g (f v)) →
      ∃ c : ZMod 2, ∀ v, f v = c • v) : ∃ j : ℕ, finrank (ZMod 2) V = 2^j := by
  classical
  let : CharP F 2 := charP_two_of_card_eq hF
  let : Fact ρ.IsIrreducible := ⟨hirr⟩
  let : Finite (EndRing ρ) := finite_endRing ρ
  let : FiniteDimensional (ZMod 2) (EndRing ρ) := Module.Finite.of_finite
  let : FiniteDimensional (EndRing ρ) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  obtain ⟨e, he, hE, hdesc⟩ := binary_SL2_irreducible_Frobenius_descent hs hF ρ hnt
  let b := Module.finBasis (EndRing ρ) V
  obtain ⟨_,_,_,_,_,_,J,_,_,_,_,hW⟩ := hdesc b
  have h01 (a : EndRing ρ) : a = 0 ∨ a = 1 := by
    let f := a.restrictScalars (ZMod 2)
    obtain ⟨c, hc⟩ := hcomm f ((mem_endRing_iff ρ f).mp ⟨a, rfl⟩)
    have h : c = 0 ∨ c = 1 := (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c
    rcases h with rfl | rfl
    · exact Or.inl (LinearMap.ext fun v => (hc v).trans (zero_smul _ _))
    · exact Or.inr (LinearMap.ext fun v => (hc v).trans (one_smul _ _))
  let ψ : EndRing ρ → Bool := fun a => if a = 0 then false else true
  have hψ : Function.Injective ψ := by
    intro a b hab
    rcases h01 a with h0 | h1 <;> rcases h01 b with h0' | h1' <;> subst a <;> subst b
    · rfl
    · simp [ψ] at hab
    · simp [ψ] at hab
    · rfl
  have hcard := Nat.card_le_card_of_injective ψ hψ
  rw [hE, Nat.card_eq_fintype_card, Fintype.card_bool] at hcard
  have he1 : e = 1 := by
    by_contra h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ e)
    norm_num at hle
    omega
  have hEone : finrank (ZMod 2) (EndRing ρ) = 1 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := EndRing ρ)
    rw [hE, Nat.card_zmod] at h
    exact ((Nat.pow_right_injective (by decide : 2 ≤ 2) h).symm).trans he1
  refine ⟨J.card, ?_⟩
  rw [← Module.finrank_mul_finrank (ZMod 2) (EndRing ρ) V, hEone, one_mul, hW]

theorem no_absolute_SL2_at_odd_prime_half_dimension
    {s d : ℕ} (hs : 1 ≤ s) (hF : Fintype.card F = 2^s)
    (hp : d.Prime) (hd : 2 < d) (hdim : finrank (ZMod 2) V = 2*d)
    (ρ : Representation (ZMod 2) SL(2,F) V) (hirr : ρ.IsIrreducible)
    (hnt : ∃ g, ρ g ≠ 1)
    (hcomm : ∀ f : Module.End (ZMod 2) V, (∀ g v, f (ρ g v) = ρ g (f v)) →
      ∃ c : ZMod 2, ∀ v, f v = c • v) : False := by
  obtain ⟨j, hj⟩ := finrank_eq_power_of_two_of_binary_SL2_scalar_commutant hs hF ρ hirr hnt hcomm
  have hdvd : d ∣ 2^j := ⟨2, by rw [← hj, hdim, mul_comm]⟩
  exact (by omega : d ≠ 2) (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two hdvd)

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
