import AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionResidual
import Mathlib.GroupTheory.IsPerfect

/-! Actual derived lifts in a central extension. Different quotient factors
commute only modulo the center; their derived lifts commute literally. -/
namespace AdditiveDichotomyRebuild.NativeResidualTensorFactorsCentral
noncomputable section
open scoped commutatorElement
set_option maxHeartbeats 1500000
variable {M N : Type*} [Group M] [Group N]

/-- The literal full preimage of a quotient subgroup. -/
abbrev lift (f : M →* N) (S : Subgroup N) : Subgroup M := S.comap f

/-- Its actual derived subgroup, as a subgroup of the original extension. -/
def derivedLift (f : M →* N) (S : Subgroup N) : Subgroup M := ⁅lift f S,lift f S⁆

instance derivedLift_normal (f : M →* N) (S : Subgroup N) [S.Normal] :
    (derivedLift f S).Normal := by unfold derivedLift; infer_instance

/-- Nonabelian simple groups are perfect, with no classification input. -/
theorem simple_perfect (S : Type*) [Group S] [IsSimpleGroup S]
    (hn : ¬ IsMulCommutative S) : Group.IsPerfect S := by
  rcases Subgroup.Normal.eq_bot_or_eq_top (commutator S) with h | h
  · exact False.elim (hn ((commutator_eq_bot_iff S).mp h))
  · exact ⟨h⟩

/-- Commutation in the quotient places actual lifted commutators in the
actual kernel. -/
theorem lift_commutator_le_ker (f : M →* N) (hf : Function.Surjective f)
    (S T : Subgroup N) (hc : ⁅S,T⁆ = ⊥) : ⁅lift f S,lift f T⁆ ≤ f.ker := by
  apply (Subgroup.map_eq_bot_iff _).mp
  rw [Subgroup.map_commutator,Subgroup.map_comap_eq_self_of_surjective hf,
    Subgroup.map_comap_eq_self_of_surjective hf,hc]

/-- Hall-Witt kills the derived lifted commutators exactly, rather than
only modulo the center. -/
theorem derivedLift_centralizes_lift (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (S T : Subgroup N) (hc : ⁅S,T⁆ = ⊥) :
    derivedLift f S ≤ Subgroup.centralizer (lift f T : Set M) := by
  have hcentral : ⁅lift f S,lift f T⁆ ≤ Subgroup.center M :=
    (lift_commutator_le_ker f hf S T hc).trans hk
  have h₁ : ⁅⁅lift f S,lift f T⁆,lift f S⁆ = ⊥ :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
      (hcentral.trans (Subgroup.center_le_centralizer _))
  have h₂ : ⁅⁅lift f T,lift f S⁆,lift f S⁆ = ⊥ := by
    rw [Subgroup.commutator_comm (lift f T) (lift f S)]
    exact h₁
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    (Subgroup.commutator_commutator_eq_bot_of_rotate h₁ h₂)

theorem derivedLifts_centralize (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (S T : Subgroup N) (hc : ⁅S,T⁆ = ⊥) :
    derivedLift f S ≤ Subgroup.centralizer (derivedLift f T : Set M) :=
  (derivedLift_centralizes_lift f hf hk S T hc).trans
    (Subgroup.centralizer_le (Subgroup.commutator_le_self (lift f T)))

/-- The derived lift surjects onto a perfect quotient factor. -/
theorem map_derivedLift (f : M →* N) (hf : Function.Surjective f)
    (S : Subgroup N) [Group.IsPerfect S] : (derivedLift f S).map f = S := by
  rw [derivedLift,Subgroup.map_commutator,Subgroup.map_comap_eq_self_of_surjective hf,
    Subgroup.commutator_eq_self]

/-- A perfect quotient makes the full lift the product of its derived
subgroup with the central kernel. -/
theorem lift_eq_derivedLift_sup_ker (f : M →* N) (hf : Function.Surjective f)
    (S : Subgroup N) [Group.IsPerfect S] : lift f S = derivedLift f S ⊔ f.ker := by
  rw [← Subgroup.comap_map_eq, map_derivedLift f hf S]

/-- The derived lift of a perfect normal factor is itself perfect. -/
theorem derivedLift_perfect (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (S : Subgroup N) [S.Normal] [Group.IsPerfect S] :
    Group.IsPerfect (derivedLift f S) := by
  have hKD : ⁅f.ker,derivedLift f S⁆ = ⊥ :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
      (hk.trans (Subgroup.center_le_centralizer _))
  have hDK : ⁅derivedLift f S,f.ker⁆ = ⊥ := by rw [Subgroup.commutator_comm]; exact hKD
  have hKK : ⁅f.ker,f.ker⁆ = ⊥ :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
      (hk.trans (Subgroup.center_le_centralizer _))
  apply Subgroup.isPerfect_iff.mpr
  have he : ⁅lift f S,lift f S⁆ = ⁅derivedLift f S,derivedLift f S⁆ := by
    rw [lift_eq_derivedLift_sup_ker f hf S,Subgroup.commutator_sup_right,
      Subgroup.commutator_sup_left,Subgroup.commutator_sup_left,hDK,hKD,hKK]
    simp
  exact he.symm

/-- All derived factors together with the kernel generate the original
central extension, not merely its quotient. -/
theorem derivedLifts_sup_ker_eq_top {I : Type*} (f : M →* N) (hf : Function.Surjective f)
    (S : I → Subgroup N) [∀ i, Group.IsPerfect (S i)] (hgen : (⨆ i, S i) = ⊤) :
    (⨆ i, derivedLift f (S i)) ⊔ f.ker = ⊤ := by
  rw [← Subgroup.comap_map_eq,Subgroup.map_iSup]
  simp only [map_derivedLift f hf,hgen,Subgroup.comap_top]

end
end AdditiveDichotomyRebuild.NativeResidualTensorFactorsCentral
