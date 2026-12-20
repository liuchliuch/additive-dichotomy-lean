import AdditiveDichotomyRebuild.NativeUnaryRotationOrbitCount
import AdditiveDichotomyRebuild.NativeUnaryOrderTwelve
import CFSG.Quasithin.EmptyFaithful.SBdK36Abs
import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-! The finite unary rotation group list from the fixed-point and stabilizer
properties of its projective action. -/
namespace AdditiveDichotomyRebuild.NativeUnaryRotationOrbitCount

noncomputable section

variable {G : Type*} [Group G] [Finite G]

private theorem cyclic_model_of_card {m : ℕ} (hm : Nat.card G = m) (hc : IsCyclic G) :
    Nonempty (G ≃* Multiplicative (ZMod m)) := by
  subst m
  exact ⟨(zmodCyclicMulEquiv hc).symm⟩

/-- A group of order four with no element of order four is Klein four. -/
theorem nonempty_mulEquiv_klein_four_of_order_four
    (hG : Nat.card G = 4) (horder : ∀ g : G, orderOf g ≤ 3) :
    Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hTwo : 2 ∣ Nat.card G := by rw [hG]; decide
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' 2 hTwo
  let : Nontrivial G := ⟨⟨a,1,fun h => by simp [h] at ha⟩⟩
  have hAll (g : G) (hg : g ≠ 1) : orderOf g = 2 := by
    have hdiv := orderOf_dvd_natCard g
    have hpos := orderOf_pos g
    have hone : orderOf g ≠ 1 := fun h => hg (orderOf_eq_one_iff.mp h)
    rcases (show orderOf g = 2 ∨ orderOf g = 3 by have := horder g; omega) with h | h
    · exact h
    · rw [h,hG] at hdiv
      exact ((by decide : ¬ 3 ∣ 4) hdiv).elim
  let : IsKleinFour G := ⟨hG,(Monoid.exponent_eq_prime_iff Nat.prime_two).mpr hAll⟩
  exact IsKleinFour.nonempty_mulEquiv

/-- At order six the small-order bound forces noncommutativity, so the
Axiom Math order-six classification applies. -/
theorem nonempty_mulEquiv_perm_three_of_order_six
    (hG : Nat.card G = 6) (horder : ∀ g : G, orderOf g ≤ 3) :
    Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  apply CFSG.Quasithin.SBd.nonempty_mulEquiv_perm_three_of_card_six hG
  by_contra! hcomm
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hTwo : 2 ∣ Nat.card G := by rw [hG]; decide
  have hThree : 3 ∣ Nat.card G := by rw [hG]; decide
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' 2 hTwo
  obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card' 3 hThree
  have hc : Commute a b := hcomm a b
  have h := hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha,hb]; decide)
  have hbnd := horder (a*b)
  rw [ha,hb] at h
  omega

/-- Finite groups with the unary projective fixed-point and cyclic-stabilizer
properties have one of the six explicit group models when all element
orders are at most three. -/
theorem rotation_group_models (G X : Type*) [Group G] [Finite G] [MulAction G X]
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy X g) = 2)
    (hcyc : ∀ x : X, IsCyclic (MulAction.stabilizer G x)) (horder : ∀ g : G, orderOf g ≤ 3) :
    Nonempty (G ≃* Multiplicative (ZMod 1)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 2)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 3)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2)) ∨
      Nonempty (G ≃* Equiv.Perm (Fin 3)) ∨
      Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := rotation_card_choices G X hfix hcyc horder
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h
  · left
    let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
    exact cyclic_model_of_card h inferInstance
  · exact Or.inr (Or.inl (cyclic_model_of_card h (isCyclic_of_prime_card h)))
  · exact Or.inr (Or.inr (Or.inl (cyclic_model_of_card h (isCyclic_of_prime_card h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (nonempty_mulEquiv_klein_four_of_order_four h horder))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (nonempty_mulEquiv_perm_three_of_order_six h horder)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (nonempty_mulEquiv_alternating_four_of_order_twelve h horder)))))

end
end AdditiveDichotomyRebuild.NativeUnaryRotationOrbitCount
