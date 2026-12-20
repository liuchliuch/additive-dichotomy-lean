import AdditiveDichotomyRebuild.NativeCFSGSymplecticModularDegreesRank
import Mathlib.RepresentationTheory.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! Source module endpoints for actual symplectic cores.  Nontriviality on
each simple centerless factor forces joint faithfulness internally, after
which CFSG's binary p-rank formula supplies the sum of the 2bs bounds. -/
namespace AdditiveDichotomyRebuild.NativeCFSGSymplecticModularDegrees
open CFSG.Open Module
open scoped commutatorElement
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- Nontriviality on each simple centerless factor gives joint
faithfulness.  The statement is independent of the particular family. -/
theorem simple_pi_action_injective {G H : Type*} [Group G] [IsSimpleGroup G] [Group H]
    (hc : Subgroup.center G = ⊥) {ι : Type} [DecidableEq ι]
    (ρ : (ι → G) →* H)
    (hnt : ∀ i, ρ.comp (MonoidHom.mulSingle (fun _ : ι => G) i) ≠ 1) :
    Function.Injective ρ := by
  have hi (i : ι) : Function.Injective (ρ.comp (MonoidHom.mulSingle (fun _ : ι => G) i)) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
        (ρ.comp (MonoidHom.mulSingle (fun _ : ι => G) i)).ker with h | h
    · exact h
    · exact (hnt i ((MonoidHom.ker_eq_top_iff).mp h)).elim
  apply (MonoidHom.ker_eq_bot_iff ρ).mp
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 1
  change ρ x = 1 at hx
  funext i
  have hcenter : x i ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro a
    have hcomm : ρ ⁅x, Pi.mulSingle i a⁆ = 1 := by
      rw [map_commutatorElement, hx]
      simp
    have he : ⁅x, Pi.mulSingle (M := fun _ : ι => G) i a⁆ =
        Pi.mulSingle (M := fun _ : ι => G) i ⁅x i, a⁆ := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [commutatorElement_def]
      · simp [commutatorElement_def, hj]
    rw [he] at hcomm
    have hlocal : ⁅x i, a⁆ = 1 := by
      apply hi i
      simpa only [MonoidHom.comp_apply, MonoidHom.mulSingle_apply, map_one,
        Pi.mulSingle_one] using hcomm
    exact (commutatorElement_eq_one_iff_commute.mp hlocal).symm.eq
  exact Subgroup.mem_bot.mp (hc ▸ hcenter)

variable {F : Type} [Field F] [Finite F] [CharP F 2] {b s : ℕ}
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

omit [Finite F] [FiniteDimensional (ZMod 2) V] in
/-- Nontriviality on every actual simple symplectic factor automatically
gives faithfulness of the entire direct-product action. -/
theorem pi_action_injective_of_each_nontrivial {ι : Type} [DecidableEq ι]
    (hF : Nat.card F = 2 ^ s) (hbs : 4 ≤ b * s)
    (ρ : (ι → StatedSp b F) →* (V ≃ₗ[ZMod 2] V))
    (hnt : ∀ i, ρ.comp (MonoidHom.mulSingle (fun _ : ι => StatedSp b F) i) ≠ 1) :
    Function.Injective ρ := by
  have := statedSp_isSimple hF hbs
  exact simple_pi_action_injective statedSp_center_eq_bot ρ hnt

theorem nontrivial_pi_finrank_ge {ι : Type} [Fintype ι] [DecidableEq ι]
    (hF : Nat.card F = 2 ^ s) (hbs : 4 ≤ b * s)
    (ρ : (ι → StatedSp b F) →* (V ≃ₗ[ZMod 2] V))
    (hnt : ∀ i, ρ.comp (MonoidHom.mulSingle (fun _ : ι => StatedSp b F) i) ≠ 1) :
    Fintype.card ι * (2 * b * s) ≤ finrank (ZMod 2) V :=
  faithful_pi_finrank_ge hF hbs ρ (pi_action_injective_of_each_nontrivial hF hbs ρ hnt)

omit [FiniteDimensional (ZMod 2) V] in
/-- The ordinary representation's original invertible action. -/
def linearAction {G : Type*} [Group G] (ρ : Representation (ZMod 2) G V) :
    G →* (V ≃ₗ[ZMod 2] V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V).toMonoidHom.comp ρ.asGroupHom

omit [FiniteDimensional (ZMod 2) V] in
@[simp] theorem linearAction_apply {G : Type*} [Group G]
    (ρ : Representation (ZMod 2) G V) (g : G) (v : V) : linearAction ρ g v = ρ g v := rfl

/-- Every nontrivial binary module of the actual standard symplectic core
has dimension at least 2bs, with no irreducibility premise. -/
theorem module_finrank_ge_two_mul (hF : Nat.card F = 2 ^ s) (hbs : 4 ≤ b * s)
    (ρ : Representation (ZMod 2) (StatedSp b F) V)
    (hnt : ∃ (g : StatedSp b F) (v : V), ρ g v ≠ v) :
    2 * b * s ≤ finrank (ZMod 2) V := by
  apply nontrivial_finrank_ge_two_mul hF hbs (linearAction ρ)
  intro hz
  obtain ⟨g, v, hne⟩ := hnt
  apply hne
  have he := congrArg (fun f : StatedSp b F →* (V ≃ₗ[ZMod 2] V) => f g v) hz
  change ρ g v = v at he
  exact he

/-- The paper's many-factor bound for the original module, stated using
literal nontrivial actions on each factor rather than a faithful-action
certificate supplied by a caller. -/
theorem pi_module_finrank_ge {ι : Type} [Fintype ι] [DecidableEq ι]
    (hF : Nat.card F = 2 ^ s) (hbs : 4 ≤ b * s)
    (ρ : Representation (ZMod 2) (ι → StatedSp b F) V)
    (hnt : ∀ i, ∃ (g : StatedSp b F) (v : V), ρ (Pi.mulSingle i g) v ≠ v) :
    Fintype.card ι * (2 * b * s) ≤ finrank (ZMod 2) V := by
  apply nontrivial_pi_finrank_ge hF hbs (linearAction ρ)
  intro i hz
  obtain ⟨g, v, hne⟩ := hnt i
  apply hne
  have he := congrArg (fun f : StatedSp b F →* (V ≃ₗ[ZMod 2] V) => f g v) hz
  change ρ (Pi.mulSingle i g) v = v at he
  exact he

/-- Two core factors acting nontrivially on the original binary module
force the full 4bs lower bound. -/
theorem product_module_finrank_ge_four_mul
    (hF : Nat.card F = 2 ^ s) (hbs : 4 ≤ b * s)
    (ρ : Representation (ZMod 2) (StatedSp b F × StatedSp b F) V)
    (hleft : ∃ (g : StatedSp b F) (v : V), ρ (g, 1) v ≠ v)
    (hright : ∃ (g : StatedSp b F) (v : V), ρ (1, g) v ≠ v) :
    4 * b * s ≤ finrank (ZMod 2) V := by
  let e : (Fin 2 → StatedSp b F) ≃* StatedSp b F × StatedSp b F :=
    { toEquiv := piFinTwoEquiv (fun _ => StatedSp b F)
      map_mul' _ _ := rfl }
  have hnt : ∀ i : Fin 2, ∃ (g : StatedSp b F) (v : V),
      (ρ.comp e.toMonoidHom) (Pi.mulSingle i g) v ≠ v := by
    intro i
    fin_cases i
    · simpa [e] using hleft
    · simpa [e] using hright
  have hd := pi_module_finrank_ge hF hbs (ρ.comp e.toMonoidHom) hnt
  have he : Fintype.card (Fin 2) * (2 * b * s) = 4 * b * s := by
    rw [Fintype.card_fin]
    ring
  rwa [he] at hd

end
end AdditiveDichotomyRebuild.NativeCFSGSymplecticModularDegrees
