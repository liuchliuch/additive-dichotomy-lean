import AdditiveDichotomyRebuild.NativeFiniteFourthMomentExtraspecialInvolutionSpace
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Invariants

/-! If an actual root group has exponent two and the ambient group
conjugates all its nonidentity represented elements, vanishing fixed
space forces the number of nonidentity roots to divide the degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Representation

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-- An ambient-conjugate exponent-two action has nonzero common
invariants unless the nonidentity-root count divides the degree. -/
theorem invariants_ne_bot_of_conjugate_involutions
    {C G V : Type*} [Group C] [Fintype C] [Nontrivial C] [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) (β : C →* G) (hp : ∀ c : C, c^2 = 1)
    (hconj : ∀ c d : C, c ≠ 1 → d ≠ 1 → ∃ g : G, g*β c*g⁻¹ = β d)
    (hnd : ¬ (Fintype.card C - 1) ∣ finrank ℂ V) :
    Representation.invariants (σ.comp β) ≠ ⊥ := by
  classical
  intro hbot
  let η : Representation ℂ C V := σ.comp β
  let : Invertible (Fintype.card C : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨z,hz⟩ := exists_ne (1 : C)
  have hconst (c : C) (hc : c ≠ 1) : η.character c = η.character z := by
    obtain ⟨t,ht⟩ := hconj z c hz hc
    change σ.character (β c) = σ.character (β z)
    rw [← ht,σ.char_conj]
  have hsum : ∑ c : C, η.character c = 0 := by
    have htrace := η.isProj_averageMap.trace
    change LinearMap.trace ℂ V η.averageMap = (finrank ℂ η.invariants : ℂ) at htrace
    change η.invariants = ⊥ at hbot
    rw [hbot,finrank_bot,Nat.cast_zero] at htrace
    simp only [Representation.averageMap,GroupAlgebra.average,map_smul,map_sum,
      Representation.asAlgebraHom_of,invOf_eq_inv,smul_eq_mul] at htrace
    exact (mul_eq_zero.mp htrace).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  have hrest : (∑ c ∈ Finset.univ.erase (1 : C), η.character c) =
      ((Fintype.card C - 1 : ℕ) : ℂ) * η.character z := by
    calc
      _ = ∑ _c ∈ Finset.univ.erase (1 : C), η.character z :=
        Finset.sum_congr rfl fun c hc => hconst c (Finset.mem_erase.mp hc).1
      _ = _ := by simp [Finset.card_erase_of_mem, nsmul_eq_mul]
  have he : ((Fintype.card C - 1 : ℕ) : ℂ) * η.character z + (finrank ℂ V : ℂ) = 0 := by
    rw [← hrest,← η.char_one,
      Finset.sum_erase_add Finset.univ η.character (Finset.mem_univ (1 : C))]
    exact hsum
  have hz₂ : η z ^ 2 = 1 := by rw [← map_pow,hp,map_one]
  let m := finrank ℂ (Module.End.eigenspace (η z) (-1))
  have htr : η.character z = (finrank ℂ V : ℂ) - 2*(m : ℂ) :=
    trace_sub_twice_finrank_negative hz₂
  rw [htr] at he
  have hzNat : ((Fintype.card C - 1 : ℕ) : ℤ) *
      ((finrank ℂ V : ℤ) - 2*(m : ℤ)) + (finrank ℂ V : ℤ) = 0 := by
    exact_mod_cast he
  apply hnd
  apply Int.natCast_dvd_natCast.mp
  refine ⟨2*(m:ℤ) - (finrank ℂ V : ℤ),?_⟩
  linear_combination hzNat

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
