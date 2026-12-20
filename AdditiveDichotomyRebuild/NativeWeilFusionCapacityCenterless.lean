import AdditiveDichotomyRebuild.NativeWeilFusionCapacity
import AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees
import CFSG.LinearAlgebra.LinearGroups.UnitaryScalarKernel
import CFSG.LieType.Universal.Unitary.Clause0

/-! The specialization of fusion where the ambient special unitary group
is centerless. Its scalar quotient acts on the actual natural module. -/
namespace AdditiveDichotomyRebuild.NativeWeilFusionCapacity

open Representation NativeFusionVisibility
open CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits
open CFSG.LieType.Universal.Unitary NativeCFSGUnitaryModularDegrees
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The scalar subgroup of the linear group on a multiplicity. -/
def multiplicityScalars (M : Type*) [AddCommGroup M] [Module ℂ M] :
    Subgroup (Module.End ℂ M)ˣ :=
  (Units.map (algebraMap ℂ (Module.End ℂ M)).toMonoidHom).range

instance multiplicityScalarsNormal :
    (multiplicityScalars M).Normal := by
  apply Subgroup.normal_of_le_center
  rintro u ⟨z, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro v
  apply Units.ext
  exact (Algebra.commutes (z : ℂ) (v : Module.End ℂ M)).symm

/-- Projective multiplicity operators modulo the scalar operators. -/
abbrev MultiplicityProjective (M : Type*) [AddCommGroup M] [Module ℂ M] :=
  (Module.End ℂ M)ˣ ⧸ multiplicityScalars M

variable {F G P : Type*} [Group F] [Group G] [Group P]

def projectivize (η : Representation ℂ F M) : F →* MultiplicityProjective M :=
  (QuotientGroup.mk' (multiplicityScalars M)).comp η.toHomUnits

theorem projectivize_ne_one (η : Representation ℂ F M) (a : F)
    (ha : ∀ z : ℂ, η a ≠ z • 1) : projectivize η a ≠ 1 := by
  intro h
  change QuotientGroup.mk' (multiplicityScalars M) (η.toHomUnits a) = 1 at h
  obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff _).mp h
  apply ha (z : ℂ)
  have he := congrArg (fun q : (Module.End ℂ M)ˣ => (q : Module.End ℂ M)) hz
  change algebraMap ℂ (Module.End ℂ M) (z : ℂ) = η a at he
  rw [Algebra.algebraMap_eq_smul_one] at he
  exact he.symm

theorem perfect_prod [Group.IsPerfect F] [Group.IsPerfect G] : Group.IsPerfect (F × G) := by
  constructor
  rw [commutator_def, ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod,
    ← commutator_def, ← commutator_def]
  simp

/-- The image of a perfect group is contained in any normal subgroup
whose quotient is solvable. -/
theorem mem_normal_of_isPerfect [Group.IsPerfect F]
    (N : Subgroup P) [N.Normal] [Group.IsSolvable (P ⧸ N)] (β : F →* P) (a : F) :
    β a ∈ N := by
  let q := (QuotientGroup.mk' N).comp β
  let : Group.IsPerfect q.range := Group.IsPerfect.range q
  have h : Subsingleton q.range := by
    by_contra hn
    have : Nontrivial q.range := not_subsingleton_iff_nontrivial.mp hn
    exact Group.IsPerfect.not_isSolvable q.range inferInstance
  have he : q.rangeRestrict a = 1 := h.elim _ _
  apply (QuotientGroup.eq_one_iff _).mp
  exact congrArg Subtype.val he

variable {K : Type} [Field K] [Finite K] {R : ℕ}

/-- At ranks coprime to three the CFSG scalar kernel is trivial. -/
theorem statedSU_scalar_eq_bot (hK : Nat.card K = 4) (hR : 1 ≤ R)
    (hc : Nat.gcd R 3 = 1) :
    (StatedScalars (Fin R) K).subgroupOf (StatedSU R 2 K) = ⊥ := by
  have hcard := (CFSG.LinearGroups.unitary_scalar_kernel (n := R) (f := 1)
    Nat.prime_two (by simpa using hK) hR).2.2
  have he : Nat.card ((StatedScalars (Fin R) K).subgroupOf (StatedSU R 2 K)) = 1 := by
    simpa [hc] using hcard
  have hsub : Subsingleton ((StatedScalars (Fin R) K).subgroupOf (StatedSU R 2 K)) :=
    Finite.card_le_one_iff_subsingleton.mp he.le
  apply le_antisymm ?_ bot_le
  intro g hg
  apply Subgroup.mem_bot.mpr
  exact congrArg Subtype.val
    (hsub.elim (⟨g, hg⟩ : (StatedScalars (Fin R) K).subgroupOf (StatedSU R 2 K)) 1)

/-- In centerless rank the projective group is isomorphic to the
standard special unitary matrix group. -/
def centerlessProjectiveToSU (hK : Nat.card K = 4) (hR : 1 ≤ R)
    (hc : Nat.gcd R 3 = 1) :
    StatedProj (StatedSU R 2 K) ≃* StatedSU R 2 K :=
  (QuotientGroup.quotientMulEquivOfEq (statedSU_scalar_eq_bot hK hR hc)).trans
    (QuotientGroup.quotientBot (G := StatedSU R 2 K))

/-- The degree R natural representation by the standard matrices. -/
def statedSUNatural (K : Type) [Field K] (R : ℕ) :
    Representation K (StatedSU R 2 K) (Fin R → K) :=
  (Units.coeHom (Module.End K (Fin R → K))).comp
    (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp (StatedSU R 2 K).subtype)

omit [Finite K] in
theorem statedSUNatural_injective :
    Function.Injective (statedSUNatural K R) :=
  Units.val_injective.comp
    (Matrix.GeneralLinearGroup.toLin.injective.comp Subtype.val_injective)

section TensorSquare

variable {L : Type*} [Group L] [Finite L] {H U : Type}
variable [AddCommGroup H] [Module ℂ H] [AddCommGroup U] [Module ℂ U]
variable {ρ : Representation ℂ L H} {τ : Representation ℂ L U} [τ.IsIrreducible]
variable {Z : Subgroup L} {χ : Z →* ℂˣ}

/-- Fusion and perfectness give an actual characteristic-two action
when the ambient normal unitary core is centerless. Each of the two
input factors acts nontrivially on this natural module. -/
theorem two_block_natural_action [Group.IsPerfect F]
    (hρ : HasCharacter Z χ ρ) (hcomplete : ContainsAll Z χ ρ)
    (η : Representation ℂ F H) (hcomm : ∀ a l, Commute (η a) (ρ l))
    (hnt : ∃ a : F, η a ≠ 1) (g : τ.IntertwiningMap (ρ.tprod ρ)) (hg : g ≠ 0)
    (hK : Nat.card K = 4) (hR : 1 ≤ R) (hc : Nat.gcd R 3 = 1)
    (N : Subgroup P) [N.Normal] [Group.IsSolvable (P ⧸ N)]
    (eN : N ≃* StatedProj (StatedSU R 2 K))
    (j : P →* MultiplicityProjective (τ.IntertwiningMap (ρ.tprod ρ)))
    (β : F × F →* P)
    (hβ : j.comp β = projectivize (multiplicityAction (twoBlockAction
      (commutingAction η hcomm)) τ)) :
    ∃ σ : Representation K (F × F) (Fin R → K), ∃ a : F,
      σ (a, 1) ≠ 1 ∧ σ (1, a) ≠ 1 := by
  let : Group.IsPerfect (F × F) := perfect_prod
  let b := β.codRestrict N (mem_normal_of_isPerfect N β)
  let e := eN.trans (centerlessProjectiveToSU hK hR hc)
  let σ := (statedSUNatural K R).comp (e.toMonoidHom.comp b)
  obtain ⟨a, ha⟩ := two_block_visibility hρ hcomplete η hcomm hnt g hg
  have test (x : F × F)
      (hx : ∀ z : ℂ, multiplicityAction (twoBlockAction (commutingAction η hcomm)) τ x ≠ z • 1) :
      σ x ≠ 1 := by
    intro hs
    have hb : b x = 1 := e.injective (statedSUNatural_injective (by
      change σ x = statedSUNatural K R (e 1)
      simpa only [map_one] using hs))
    have hp := congrArg (fun p : N => j p.val) hb
    change (j.comp β) x = j 1 at hp
    rw [hβ, map_one] at hp
    exact projectivize_ne_one _ _ hx hp
  exact ⟨σ, a, test (a, 1) (fun z => (ha z).1), test (1, a) (fun z => (ha z).2)⟩

end TensorSquare

end

end AdditiveDichotomyRebuild.NativeWeilFusionCapacity
