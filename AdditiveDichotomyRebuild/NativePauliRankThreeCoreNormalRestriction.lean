import AdditiveDichotomyRebuild.Reconstruction.NormalOrbitSpan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Degree divisibility for simple constituents of a normal restriction. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module NormalInvariantTransport

noncomputable section

set_option maxHeartbeats 1000000

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- A simple constituent of the restriction to a normal subgroup has degree
 dividing the original irreducible degree, in any characteristic. -/
theorem normal_simple_invariant_finrank_dvd
    (ρ : G →* (V ≃ₗ[K] V))
    (hI : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule K V))
    (N : Subgroup G) [N.Normal]
    {P : Submodule K V} (hP : IsSimpleInvariant ρ N P) :
    finrank K P ∣ finrank K V := by
  have hnormal (a b : G) (hb : b ∈ N) : a * b * a⁻¹ ∈ N :=
    Subgroup.Normal.conj_mem inferInstance b hb a
  obtain ⟨hsimple,hspan⟩ := normal_simple_orbit_spans ρ N hnormal hI P hP
  have haux : ∀ m (W : Submodule K V), finrank K V - finrank K W = m →
      IsInvariant ρ N W → ∃ n, finrank K W + n * finrank K P = finrank K V := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro W hm hW
      by_cases ht : W = ⊤
      · subst W
        exact ⟨0, by simp⟩
      have hex : ∃ a : G, ¬ translate ρ a P ≤ W := by
        by_contra! hall
        exact ht (top_le_iff.mp (hspan ▸ iSup_le hall))
      obtain ⟨a,ha⟩ := hex
      let T := translate ρ a P
      have hInt : IsInvariant ρ N (W ⊓ T) :=
        fun n hn v hv => ⟨hW n hn v hv.1, (hsimple a).1 n hn v hv.2⟩
      have hzero : W ⊓ T = ⊥ := (hsimple a).2.2 _ hInt inf_le_right |>.resolve_right
        fun he => ha (he ▸ inf_le_left)
      have hSup : IsInvariant ρ N (W ⊔ T) := by
        intro n hn v hv
        obtain ⟨w,hw,t,ht,rfl⟩ := Submodule.mem_sup.mp hv
        exact map_add (ρ n) w t ▸ Submodule.mem_sup.mpr
          ⟨ρ n w,hW n hn w hw,ρ n t,(hsimple a).1 n hn t ht,rfl⟩
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq W T
      have hdimT : finrank K T = finrank K P := ((ρ a).submoduleMap P).finrank_eq.symm
      rw [hzero,finrank_bot,add_zero,hdimT] at hdim
      have hpos : 0 < finrank K P := by
        by_contra! hz
        exact hP.2.1 (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz))
      have hle := Submodule.finrank_le (W ⊔ T)
      have hlt : finrank K V - finrank K ↥(W ⊔ T) < m := by omega
      obtain ⟨n,hn⟩ := ih _ hlt _ rfl hSup
      refine ⟨n+1,?_⟩
      rw [Nat.add_mul, one_mul]
      omega
  obtain ⟨n,hn⟩ := haux _ ⊥ rfl (fun g _ x hx => by simpa using congrArg (ρ g) hx)
  exact ⟨n, by simpa only [finrank_bot, zero_add, Nat.mul_comm] using hn.symm⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
