import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpRestriction
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLineRadical
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpCenterWeights

/-! The odd-prime line radical remains faithful in the original action.
CFSG's extraspecial polarization identifies the degree of each
irreducible constituent on which its center acts nontrivially. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG CFSG.Open CFSG.Blueprint CFSG.FeitThompson
open NativeResidualAlmostSimple Representation Module
noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

private theorem extraspecial_faithful_degree_lower {P V : Type*}
    [Group P] [Finite P] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {p r : ℕ} [Fact p.Prime] (hP : CFSG.IsExtraspecialPGroup p P)
    (hcard : Nat.card P = p ^ (1 + 2 * r)) (σ : Representation ℂ P V)
    (hσ : Function.Injective σ) : p ^ r ≤ finrank ℂ V := by
  have : Nontrivial (Subgroup.center P) := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [hP.2.2.2]; exact (Fact.out : p.Prime).one_lt)
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center P)
  have hne : σ z.val ≠ 1 := fun h => hz (Subtype.ext (hσ (h.trans σ.map_one.symm)))
  obtain ⟨m, S, hbij, hS⟩ := exists_bijective_coeLinearMap_isIrreducible
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') σ
  have hdetect : ∃ i, (S i).toRepresentation z.val ≠ 1 := by
    by_contra! hn
    apply hne
    have hsup := DirectSum.IsInternal.submodule_iSup_eq_top (A := fun i => (S i).toSubmodule) hbij
    have hle : (⨆ i, (S i).toSubmodule) ≤ LinearMap.ker (σ z.val - 1) := by
      refine iSup_le fun i v hv => ?_
      change (σ z.val - 1) v = 0
      have h := congrArg Subtype.val (LinearMap.congr_fun (hn i) ⟨v, hv⟩)
      change σ z.val v = v at h
      simp [h, Module.End.one_apply]
    rw [hsup] at hle
    apply LinearMap.ext
    intro v
    have hv := hle (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V))
    change σ z.val v - v = 0 at hv
    exact sub_eq_zero.mp hv
  obtain ⟨i, hi⟩ := hdetect
  have he := extraspecial_irreducible_degree_of_nontrivial_center hP hcard
    (S i).toRepresentation (hS i) hi
  exact he ▸ Submodule.finrank_le (S i).toSubmodule

/-- A map with kernel of order dividing two stays injective on an
embedded odd-primary subgroup. -/
theorem injective_comp_odd_pGroup {P S U : Type*} [Group P] [Finite P]
    [Group S] [Finite S] [Group U] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hP : IsPGroup p P) (f : P →* S) (hf : Function.Injective f)
    (g : S →* U) (hker : Nat.card g.ker ∣ 2) : Function.Injective (g.comp f) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hne
  have hmem : f x ∈ g.ker := hx
  have hcard : orderOf (f x) ∣ Nat.card g.ker := by
    rw [← Subgroup.orderOf_mk (f x) hmem]
    exact orderOf_dvd_natCard _
  rw [orderOf_injective f hf] at hcard
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((hP.dvd_orderOf hne).trans (hcard.trans hker)))

/-- The original faithful action of any actual higher-rank PSp socle,
over the prime fields of orders three and five, has degree at least
that of a nontrivial central constituent of its extraspecial line radical. -/
theorem psp_higher_original_degree_lower {G ι : Type*} [Group G]
    [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hρ : Function.Injective ρ) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a)
    (hp : p = 3 ∨ p = 5) (hK : LieModel K .PSp a p 1) : p ^ (a - 1) ≤ Fintype.card ι := by
  classical
  have hp' : p.Prime := by rcases hp with rfl | rfl <;> decide
  have : Fact p.Prime := ⟨hp'⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨F, _, _, hF, -, b, -, -, -, hbcard⟩ := psp_higher_actual_perfect_lift A e ha hp hK
  obtain ⟨P, _, _, hP, hPcard, f, hf⟩ := statedSp_has_extraspecial_point_radical (a := a)
    (by omega) hp' hp2 hF
  let π := (representedSp ρ b).comp f
  have hker : Nat.card (representedSp ρ b).ker ∣ 2 := by
    rw [representedSp_ker ρ hρ]
    exact hbcard
  have hπ : Function.Injective π := injective_comp_odd_pGroup hp2 hP.1 f hf _ hker
  let σ := MultiplicityBellForms.representation π
  have hσ : Function.Injective σ := by
    intro x y he
    apply hπ
    apply Subtype.ext
    exact Matrix.toLin'.injective he
  have hbound := extraspecial_faithful_degree_lower hP hPcard σ hσ
  simpa only [Module.finrank_fintype_fun_eq_card] using hbound

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
