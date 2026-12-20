import AdditiveDichotomyRebuild.NativeCharacteristicPCore
import Mathlib.GroupTheory.Solvable

/-! If every actual prime core of a finite group is central, every normal
nilpotent and every normal solvable subgroup is central.  The proof uses
Sylow characteristicity and a descending argument on the actual derived
series, without a generalized Fitting or classification assumption. -/
namespace AdditiveDichotomyRebuild.NativeCentralFittingResidualSolvable
open NativeCharacteristicPCore
open scoped commutatorElement
noncomputable section
set_option maxHeartbeats 1000000

variable {G : Type*} [Group G] [Finite G]

/-- A subgroup containing a Sylow subgroup for each prime is the whole
finite group: otherwise a prime dividing its index gives a contradiction. -/
theorem eq_top_of_contains_sylows (H : Subgroup G)
    (h : ∀ (p : ℕ) (_hp : p.Prime), ∀ S : Sylow p G, (S : Subgroup G) ≤ H) : H = ⊤ := by
  apply H.index_eq_one.mp
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro p hp hdiv
  have : Fact p.Prime := ⟨hp⟩
  let S : Sylow p G := default
  exact S.not_dvd_index (hdiv.trans (Subgroup.index_dvd_of_le (h p hp S)))

variable (hcores : ∀ p : ℕ, p.Prime → pCore p G ≤ Subgroup.center G)
include hcores

/-- The Sylow subgroups of an actual normal nilpotent subgroup are
characteristic in it, so their original images lie in central prime cores. -/
theorem normal_nilpotent_le_center (N : Subgroup G) [N.Normal] [Group.IsNilpotent N] :
    N ≤ Subgroup.center G := by
  let H := (Subgroup.center G).comap N.subtype
  have hH : H = ⊤ := by
    apply eq_top_of_contains_sylows
    intro p hp S
    have : Fact p.Prime := ⟨hp⟩
    have : (S : Subgroup N).Characteristic := Sylow.characteristic_of_normal S inferInstance
    have hc : (S : Subgroup N).map N.subtype ≤ Subgroup.center G :=
      (normal_p_subgroup_le_pCore _ (S.isPGroup'.map N.subtype)).trans (hcores p hp)
    exact Subgroup.map_le_iff_le_comap.mp hc
  intro x hx
  have hm : (⟨x,hx⟩ : N) ∈ H := by rw [hH]; trivial
  exact hm

omit [Finite G] hcores in
/-- Central ambient commutators give an actual class-two, hence nilpotent,
subgroup. This helper applies to each term of a derived series. -/
theorem nilpotent_of_commutator_le_center (N : Subgroup G)
    (h : ⁅N,N⁆ ≤ Subgroup.center G) : Group.IsNilpotent N := by
  have hc : commutator N ≤ Subgroup.center N :=
    (Subgroup.map_le_iff_le_comap.mp (N.map_subtype_commutator.le.trans h)).trans
      (Subgroup.comap_center_le_center (f := N.subtype) Subtype.val_injective)
  apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
  refine ⟨2,?_⟩
  exact Subgroup.commutator_top_right_eq_bot_iff_le_center.mpr hc

/-- No noncentral normal solvable subgroup survives the central-prime-core
alternative. Derived-series centrality descends one term at a time. -/
theorem normal_solvable_le_center (R : Subgroup G) [R.Normal] [Group.IsSolvable R] :
    R ≤ Subgroup.center G := by
  have step (n : ℕ)
      (h : (derivedSeries R (n+1)).map R.subtype ≤ Subgroup.center G) :
      (derivedSeries R n).map R.subtype ≤ Subgroup.center G := by
    let N := (derivedSeries R n).map R.subtype
    have : N.Normal := inferInstance
    have hn : ⁅N,N⁆ ≤ Subgroup.center G := by
      change ⁅(derivedSeries R n).map R.subtype,(derivedSeries R n).map R.subtype⁆ ≤ _
      rw [← Subgroup.map_commutator, ← derivedSeries_succ]
      exact h
    have : Group.IsNilpotent N := nilpotent_of_commutator_le_center N hn
    exact normal_nilpotent_le_center hcores N
  have descend : ∀ n, (derivedSeries R n).map R.subtype ≤ Subgroup.center G →
      R ≤ Subgroup.center G := by
    intro n
    induction n with
    | zero => simpa only [derivedSeries_zero, Subgroup.map_top, Subgroup.range_subtype] using id
    | succ n ih => exact fun h => ih (step n h)
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := R)
  apply descend n
  rw [hn,Subgroup.map_bot]
  exact bot_le

/-- The actual Fitting subgroup defined from all actual normal nilpotent
subgroups. Its expected centrality is proved, not built into the definition. -/
def fitting : Subgroup G := sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}

/-- The actual solvable radical as the supremum of all normal solvable subgroups. -/
def solvableRadical : Subgroup G := sSup {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}

/-- In this residual alternative the whole Fitting subgroup is exactly the
ambient center. -/
theorem fitting_eq_center : fitting (G := G) = Subgroup.center G := by
  apply le_antisymm
  · apply sSup_le
    rintro N ⟨hN,hn⟩
    have := hN
    have := hn
    exact normal_nilpotent_le_center hcores N
  · exact le_sSup ⟨inferInstance,inferInstance⟩

/-- The stronger solvable-radical reduction follows without using the
self-centralizing Fitting theorem. -/
theorem solvableRadical_eq_center : solvableRadical (G := G) = Subgroup.center G := by
  apply le_antisymm
  · apply sSup_le
    rintro N ⟨hN,hn⟩
    have := hN
    have := hn
    exact normal_solvable_le_center hcores N
  · exact le_sSup ⟨inferInstance,inferInstance⟩

end
end AdditiveDichotomyRebuild.NativeCentralFittingResidualSolvable
