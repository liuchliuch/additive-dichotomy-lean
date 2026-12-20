import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic

/-! A nilpotent group whose characteristic abelian subgroups are central
has nilpotency class at most two. The proof descends the actual lower central
series using the three-subgroups lemma; no structural classification of
finite p-groups or additional class-two assumption is used. -/

namespace AdditiveDichotomyRebuild.NativeFiniteFittingSymplecticElementary

open Subgroup
open scoped commutatorElement

variable {P : Type*} [Group P]

/-- A subgroup of the derived group whose commutators with the whole group
are central is abelian. This is the relevant instance of Hall--Witt. -/
theorem isMulCommutative_of_le_commutator_of_double_commutator_eq_bot
    (H : Subgroup P) (hH : H ≤ commutator P)
    (hz : ⁅⁅H, (⊤ : Subgroup P)⁆, (⊤ : Subgroup P)⁆ = ⊥) :
    IsMulCommutative H := by
  have hderived : ⁅⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆, H⁆ = ⊥ := by
    apply Subgroup.commutator_commutator_eq_bot_of_rotate
    · simpa only [Subgroup.commutator_comm (⊤ : Subgroup P) H] using hz
    · exact hz
  change ⁅commutator P, H⁆ = ⊥ at hderived
  apply Subgroup.commutator_self_eq_bot_iff.mp
  apply le_bot_iff.mp
  exact (Subgroup.commutator_mono hH le_rfl).trans hderived.le

variable (hchar : ∀ H : Subgroup P, H.Characteristic →
  (∀ a b : H, a * b = b * a) → H ≤ Subgroup.center P)
include hchar

/-- Above degree two, a zero term forces the preceding lower-central term
to vanish: the preceding characteristic subgroup is internally abelian. -/
theorem lowerCentralSeries_descend (n : ℕ)
    (hz : (⊤ : Subgroup P).lowerCentralSeries (n+3) = ⊥) :
    (⊤ : Subgroup P).lowerCentralSeries (n+2) = ⊥ := by
  let H := (⊤ : Subgroup P).lowerCentralSeries (n+1)
  have hH : H ≤ commutator P := by
    change (⊤ : Subgroup P).lowerCentralSeries (n+1) ≤
      (⊤ : Subgroup P).lowerCentralSeries 1
    exact (⊤ : Subgroup P).lowerCentralSeries_antitone (by omega)
  have hdouble : ⁅⁅H, (⊤ : Subgroup P)⁆, (⊤ : Subgroup P)⁆ = ⊥ := hz
  have hab := isMulCommutative_of_le_commutator_of_double_commutator_eq_bot H hH hdouble
  have hc : H ≤ Subgroup.center P :=
    hchar H (by dsimp [H]; infer_instance) (isMulCommutative_iff.mp hab)
  exact Subgroup.commutator_top_right_eq_bot_iff_le_center.mpr hc

/-- Every terminating lower central series terminates by its second term
under the characteristic-abelian centrality hypothesis. -/
theorem lowerCentralSeries_two_eq_bot_of_terminates
    (hnil : ∃ n, (⊤ : Subgroup P).lowerCentralSeries n = ⊥) :
    (⊤ : Subgroup P).lowerCentralSeries 2 = ⊥ := by
  have hdesc : ∀ n, (⊤ : Subgroup P).lowerCentralSeries (n+2) = ⊥ →
      (⊤ : Subgroup P).lowerCentralSeries 2 = ⊥ := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih =>
      intro h
      exact ih (lowerCentralSeries_descend hchar n h)
  obtain ⟨n,hn⟩ := hnil
  apply hdesc n
  apply le_bot_iff.mp
  exact ((⊤ : Subgroup P).lowerCentralSeries_antitone (by omega)).trans hn.le

/-- The actual derived subgroup is central. This holds for every nilpotent
group, not just finite p-groups. -/
theorem commutator_le_center_of_characteristic_abelian [Group.IsNilpotent P] :
    commutator P ≤ Subgroup.center P := by
  apply Subgroup.commutator_top_right_eq_bot_iff_le_center.mp
  exact lowerCentralSeries_two_eq_bot_of_terminates hchar
    (Subgroup.nilpotent_iff_lowerCentralSeries.mp inferInstance)

/-- Literal elementwise class two, ready for an actual operator-system
construction. -/
theorem commutator_mem_center_of_characteristic_abelian [Group.IsNilpotent P]
    (a b : P) : ⁅a,b⁆ ∈ Subgroup.center P :=
  commutator_le_center_of_characteristic_abelian hchar
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))

end AdditiveDichotomyRebuild.NativeFiniteFittingSymplecticElementary
