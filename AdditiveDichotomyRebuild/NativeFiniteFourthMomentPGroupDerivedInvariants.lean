import CFSG.FeitThompson.Representations.PGroupIrreducibleDegreePower
import CFSG.FeitThompson.Representations.TensorAndDualCharacters
import CFSG.FeitThompson.Representations.DirectSumOfSubrepresentations
import Mathlib.RepresentationTheory.Invariants

/-! An ordinary representation of a finite p-group in prime-to-p
degree has a nonzero vector fixed by the derived subgroup. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.FeitThompson Representation Module

noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

/-- Linear summands of a p-group representation are fixed by its
derived subgroup, and the degrees of every other irreducible summand
are multiples of the prime. -/
theorem pGroup_derived_invariants_ne_bot_of_not_dvd
    {P W : Type*} [Group P] [Finite P] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {p a : ℕ} (hp : p.Prime) (hcard : Nat.card P = p^a)
    (σ : Representation ℂ P W) (hnd : ¬ p ∣ finrank ℂ W) :
    Representation.invariants (σ.comp (commutator P).subtype) ≠ ⊥ := by
  classical
  intro hbot
  obtain ⟨m,S,hbij,hi⟩ := exists_bijective_coeLinearMap_isIrreducible
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') σ
  have hsum : (∑ i : Fin m, finrank ℂ (S i).toSubmodule) = finrank ℂ W := by
    have he := (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => (S i).toSubmodule) hbij).finrank_eq
    rwa [Module.finrank_directSum] at he
  apply hnd
  rw [← hsum]
  refine Finset.dvd_sum fun i _ => ?_
  let τ := (S i).toRepresentation
  let : IsIrreducible τ := hi i
  obtain ⟨b,_,hb⟩ := CFSG.FeitThompson.Representation.exists_finrank_eq_pow_of_card_eq_prime_pow
    hp hcard τ
  rw [hb]
  apply dvd_pow_self p
  rintro rfl
  have hb₁ : finrank ℂ (S i).toSubmodule = 1 := by simpa only [pow_zero] using hb
  obtain ⟨χ,hχ⟩ := CFSG.FeitThompson.Representation.exists_monoidHom_units_of_finrank_eq_one τ hb₁
  have : Nontrivial (S i).toSubmodule := CFSG.FeitThompson.Representation.nontrivial_of_isIrreducible τ (hi i)
  obtain ⟨v,hv⟩ := exists_ne (0 : (S i).toSubmodule)
  have hv' : v.val ∈ Representation.invariants (σ.comp (commutator P).subtype) := by
    intro z
    have hz : χ z.val = 1 := (MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker χ z.property))
    have he : τ z.val v = v := by simpa [hz] using hχ z.val v
    exact congrArg Subtype.val he
  rw [hbot] at hv'
  exact hv (Subtype.ext ((Submodule.mem_bot ℂ).mp hv'))

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
