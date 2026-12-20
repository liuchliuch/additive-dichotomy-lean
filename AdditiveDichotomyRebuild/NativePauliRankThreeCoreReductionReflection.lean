import AdditiveDichotomyRebuild.NativePauliRankThreeCoreAlternatives
import CFSG.ClassicalGroups.Orthogonal.CharTwoTransvection

/-! In a two-level transitive orthogonal action, one rank-one
displacement forces the full orthogonal group. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.ClassicalGroups.Orthogonal
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open Module QuadraticMap

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- A rank-one binary orthogonal displacement is the reflection in
its unique nonzero image vector. -/
theorem exists_reflection_of_rank_one_displacement
    [FiniteDimensional (ZMod 2) V]
    {A : QuadraticForm (ZMod 2) V} (hA : A.polarBilin.Nondegenerate)
    {g : V ≃ₗ[ZMod 2] V} (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup A)
    (hr : finrank (ZMod 2) (g.toLinearMap - LinearMap.id).range = 1) :
    ∃ c : V, A c = 1 ∧ g = reflect A c := by
  let d := g.toLinearMap - LinearMap.id
  have hrange : finrank (ZMod 2) d.range = 1 := hr
  let _ : Nontrivial d.range := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank (ZMod 2) d.range)
  obtain ⟨c', hc'⟩ := exists_ne (0 : d.range)
  let c : V := c'.val
  have hc : c ≠ 0 := fun hz => hc' (Subtype.ext hz)
  have hspan : d.range = Submodule.span (ZMod 2) {c} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ rfl
      exact c'.property
    · rw [finrank_span_singleton hc, hrange]
  have hdspan (v : V) : g v - v ∈ Submodule.span (ZMod 2) {c} := by
    rw [← hspan]
    exact LinearMap.mem_range_self d v
  choose lam hlam using fun v => Submodule.mem_span_singleton.mp (hdspan v)
  have hlin (v w : V) : lam (v+w) = lam v + lam w := by
    apply smul_left_injective (ZMod 2) hc
    change lam (v+w) • c = (lam v + lam w) • c
    rw [hlam, add_smul, hlam, hlam, map_add g]
    abel
  have hiso (v : V) (hv : lam v = 1) : polar A v c = A c := by
    have he := hlam v
    rw [hv, one_smul] at he
    have hgadd : g v = v+c := by rw [he]; abel
    have hq := TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp hg v
    rw [hgadd, QuadraticMap.map_add A v c] at hq
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination hq - A c * h2
  obtain ⟨u, hu⟩ : ∃ u, lam u = 1 := by
    obtain ⟨u, hu⟩ := c'.property
    have hcu : g u - u = c := hu
    refine ⟨u, (zero_or_one_zmod _).resolve_left fun hz => hc ?_⟩
    simpa [hz] using ((hlam u).trans hcu).symm
  have hpol (v : V) : polar A v c = lam v * A c := by
    rcases zero_or_one_zmod (lam v) with h0 | h1
    · have hh := hiso (v+u) (by rw [hlin, h0, hu, zero_add])
      rw [polar_add_left, hiso u hu] at hh
      rw [h0, zero_mul]
      exact add_right_cancel (hh.trans (zero_add _).symm)
    · rw [h1, one_mul, hiso v h1]
  have hAc : A c = 1 := (zero_or_one_zmod _).resolve_left fun hz => hc <| hA.1 c fun v => by
    rw [polarBilin_apply_apply, polar_comm, hpol, hz, mul_zero]
  refine ⟨c,hAc,LinearEquiv.ext fun v => ?_⟩
  rw [reflect_apply_of_map_eq_one hAc, hpol, hAc, mul_one, hlam]
  abel

/-- Nonsingular transitivity spreads one reflection to every reflection.
The binary reflection generation theorem identifies the subgroup. -/
theorem eq_orthogonalGroup_of_rank_one_displacement
    [FiniteDimensional (ZMod 2) V] {A : QuadraticForm (ZMod 2) V}
    (hA : A.polarBilin.Nondegenerate) (hd : 5 ≤ finrank (ZMod 2) V)
    {Q : Subgroup (V ≃ₗ[ZMod 2] V)} (hQ : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (htrans : ∀ x y : V, A x ≠ 0 → A y ≠ 0 → ∃ g : Q, g.val x = y)
    {g : V ≃ₗ[ZMod 2] V} (hg : g ∈ Q)
    (hr : finrank (ZMod 2) (g.toLinearMap - LinearMap.id).range = 1) :
    Q = TauCeti.QuadraticMap.orthogonalGroup A := by
  obtain ⟨c,hAc,rfl⟩ := exists_reflection_of_rank_one_displacement hA (hQ hg) hr
  refine le_antisymm hQ ?_
  rw [orthogonalGroup_eq_closure_reflect hA (by omega) (Or.inl hd),
    Subgroup.closure_le]
  rintro _ ⟨v,rfl⟩
  by_cases hAv : A v = 0
  · rw [reflect_of_map_eq_zero hAv]
    exact Q.one_mem
  · obtain ⟨k,hk⟩ := htrans c v (hAc.trans_ne one_ne_zero) hAv
    rw [← hk, ← reflect_conj (hQ k.property)]
    exact Q.mul_mem (Q.mul_mem k.property hg) (Q.inv_mem k.property)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
