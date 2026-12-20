import AdditiveDichotomyRebuild.NativeResidualTensorFactorsCentral

/-! The actual derived lifts of all simple factors form a central product.
For every factor, that factor and its actual centralizer generate the
whole original extension; no individual ambient normality is assumed. -/
namespace AdditiveDichotomyRebuild.NativeResidualTensorFactorsLifts
open NativeResidualTensorFactorsCentral NativeSocleSimpleFactorsBasic
open NativeSocleSimpleFactorsProduct NativeCentralFittingResidualSocle
open NativePrimitiveNormalRestrictionPreimage
noncomputable section
set_option maxHeartbeats 1500000
variable {M N : Type*} [Group M] [Group N]

abbrev factorLift (f : M →* N) (i : Factor N) : Subgroup M := derivedLift f i.val

theorem factor_commutator_eq_bot (i j : Factor N) (hne : i ≠ j) : ⁅i.val,j.val⁆ = ⊥ :=
  Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
    (minimalNormal_centralizes i.val j.val i.property j.property
      (fun h => hne (Subtype.ext h)))

/-- Actual lifted factors commute even before characteristic simplicity
is used to prove that they generate the entire quotient. -/
theorem factorLifts_centralize (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (i j : Factor N) (hne : i ≠ j) :
    factorLift f i ≤ Subgroup.centralizer (factorLift f j : Set M) :=
  derivedLifts_centralize f hf hk _ _ (factor_commutator_eq_bot i j hne)

variable [Finite N] [Nontrivial N]
variable (hchar : ∀ S : Subgroup N, S.Characteristic → S = ⊥ ∨ S = ⊤)
variable (hz : Subgroup.center N = ⊥)
include hchar hz

theorem factor_perfect (i : Factor N) : Group.IsPerfect i.val := by
  have : IsSimpleGroup i.val := minimalNormal_isSimpleGroup (socle_eq_top hchar) i.val i.property
  exact simple_perfect i.val (minimalNormal_nonabelian (socle_eq_top hchar) hz i.val i.property)

theorem factorLift_perfect (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (i : Factor N) : Group.IsPerfect (factorLift f i) := by
  have := i.property.1
  have := factor_perfect hchar hz i
  exact derivedLift_perfect f hf hk i.val

theorem factorLift_image (f : M →* N) (hf : Function.Surjective f) (i : Factor N) :
    (factorLift f i).map f = i.val := by
  have := factor_perfect hchar hz i
  exact map_derivedLift f hf i.val

theorem factorLift_nonabelian (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (i : Factor N) : ¬ IsMulCommutative (factorLift f i) := by
  have : Group.IsPerfect (factorLift f i) := factorLift_perfect hchar hz f hf hk i
  have hn : factorLift f i ≠ ⊥ := by
    intro hb
    have he := factorLift_image hchar hz f hf i
    rw [hb,Subgroup.map_bot] at he
    exact i.property.2.1 he.symm
  have : Nontrivial (factorLift f i) := (Subgroup.nontrivial_iff_ne_bot _).mpr hn
  exact Group.IsPerfect.not_isMulCommutative _

/-- All actual derived factors plus the central kernel generate M. -/
theorem factorLifts_generate (f : M →* N) (hf : Function.Surjective f) :
    (⨆ i : Factor N, factorLift f i) ⊔ f.ker = ⊤ := by
  let (i : Factor N) : Group.IsPerfect i.val := factor_perfect hchar hz i
  apply derivedLifts_sup_ker_eq_top f hf
  rw [factor_iSup_eq_socle,socle_eq_top hchar]

/-- Fixing one actual factor gives a literal commuting two-factor split,
with the entire complementary action in its actual centralizer. -/
theorem factor_sup_centralizer_eq_top (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (i : Factor N) :
    factorLift f i ⊔ Subgroup.centralizer (factorLift f i : Set M) = ⊤ := by
  apply top_le_iff.mp
  rw [← factorLifts_generate hchar hz f hf]
  apply sup_le
  · apply iSup_le
    intro j
    by_cases he : j = i
    · subst j; exact le_sup_left
    · exact (factorLifts_centralize f hf hk j i he).trans le_sup_right
  · exact (hk.trans (Subgroup.center_le_centralizer _)).trans le_sup_right

omit hchar hz
section Source
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Source-facing actual split in the original full preimage M of a
projective minimal normal subgroup. The central-kernel identity and
characteristic simplicity are all derived from the existing source. -/
theorem moment_two_factor_split
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (N : Subgroup (G ⧸ Subgroup.center G)) (hN : MinimalNormal N)
    (hsol : ∀ R : Subgroup (G ⧸ Subgroup.center G), R.Normal → Group.IsSolvable R → R = ⊥)
    (i : Factor N) :
    factorLift (preimageProjection N) i ⊔
      Subgroup.centralizer (factorLift (preimageProjection N) i : Set (fullPreimage N)) = ⊤ := by
  have := hN.1
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN.2.1
  apply factor_sup_centralizer_eq_top
    (fun S hS => by have := hS; exact minimal_normal_characteristic_simple N hN S)
    (minimal_normal_center_eq_bot hsol N hN)
    (preimageProjection N) (preimageProjection_surjective N)
  exact (moment_two_preimage_center_eq_ker ρ hf hd hm N).ge

end Source
end
end AdditiveDichotomyRebuild.NativeResidualTensorFactorsLifts
