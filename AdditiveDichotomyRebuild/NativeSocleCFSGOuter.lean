import AdditiveDichotomyRebuild.NativeSocleCFSGPerfectLifts
import AdditiveDichotomyRebuild.NativeResidualTensorFactors
import CFSG.Adapters.LieModelUnitaryOuter
import CFSG.Assembly.Defs

/-! Existing CFSG perfect-central-quotient and outer-automorphism theorems
applied to the actual perfect lifts of the actual source socle factors.
A PSU model hypothesis identifies an actual group; the numerical outer
conclusion and the lift's outer embedding are proved internally. -/
namespace AdditiveDichotomyRebuild.NativeSocleCFSGOuter
open NativeSocleSimpleFactors NativeSocleSimpleFactorsProduct NativeSocleCFSGUniverse
open NativeSocleCFSGPerfectLifts NativeResidualTensorFactorsLifts
open NativePrimitiveNormalRestrictionPreimage NativeResidualTensorFactors
open NativeCentralFittingResidual NativeCentralFittingResidualSocle
open CFSG.Blueprint
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {M N : Type*} [Group M] [Group N]

/-- CFSG's perfect-central-quotient theorem identifies the actual lift's
central quotient with the actual simple factor. -/
def factorLift_centerQuotientEquiv (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (h : Factorization N) (i : Factor N) :
    factorLift f i ⧸ Subgroup.center (factorLift f i) ≃* i.val := by
  letI : Group.IsPerfect (factorLift f i) := factorLift_perfect_of_factorization f hf hk h i
  exact (CFSG.ComponentClassification.PerfectCentralQuotient.equivalence
    (factorProjection f hf h i) (factorProjection_surjective f hf h i)
    (factorProjection_ker_central f hf hk h i)).trans
      ((QuotientGroup.quotientMulEquivOfEq (factor_center_eq_bot h i)).trans QuotientGroup.quotientBot)

/-- The actual derived lift is quasisimple in CFSG's existing vocabulary:
its perfectness and simplicity of its central quotient are both derived. -/
theorem factorLift_quasisimple (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (h : Factorization N) (i : Factor N) :
    CFSG.Assembly.IsQuasisimple (factorLift f i) := by
  letI : Group.IsPerfect (factorLift f i) := factorLift_perfect_of_factorization f hf hk h i
  letI : IsSimpleGroup i.val := (h.2.1 i).2.1
  exact ⟨Group.IsPerfect.commutator_eq_top,
    (factorLift_centerQuotientEquiv f hf hk h i).isSimpleGroup⟩

/-- The actual perfect lift's full outer group maps into that of the
actual simple factor using CFSG's existing center-quotient construction. -/
def factorLift_outerHom (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (h : Factorization N) (i : Factor N) :
    Outer (factorLift f i) →* Outer i.val :=
  (CFSG.ComponentClassification.OuterAutomorphisms.equivalence
    (factorLift_centerQuotientEquiv f hf hk h i)).toMonoidHom.comp
      (CFSG.ComponentClassification.OuterAutomorphisms.centerQuotientOuterHom (factorLift f i))

/-- Injectivity is supplied by CFSG for perfect central extensions,
using the internally proved perfectness of the actual derived lift. -/
theorem factorLift_outerHom_injective (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (h : Factorization N) (i : Factor N) :
    Function.Injective (factorLift_outerHom f hf hk h i) := by
  letI : Group.IsPerfect (factorLift f i) := factorLift_perfect_of_factorization f hf hk h i
  exact (CFSG.ComponentClassification.OuterAutomorphisms.equivalence
    (factorLift_centerQuotientEquiv f hf hk h i)).injective.comp
      (CFSG.ComponentClassification.OuterAutomorphisms.centerQuotient_outer_injective (factorLift f i))

/-- The full outer order of an actual lift divides that of its actual
simple quotient factor, without a separate extension-order certificate. -/
theorem factorLift_outer_card_dvd (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (h : Factorization N) (i : Factor N) :
    Nat.card (Outer (factorLift f i)) ∣ Nat.card (Outer i.val) :=
  Subgroup.card_dvd_of_injective (factorLift_outerHom f hf hk h i)
    (factorLift_outerHom_injective f hf hk h i)

/-- Transport the actual PSU outer formula across an actual group
equivalence, allowing arbitrary universes on the source group. -/
theorem outer_card_of_psu_model {H : Type*} [Group H] {K : Type} [Group K]
    (e : H ≃* K) {n p a : ℕ} (hK : LieModel K .PSU n p a)
    (hn : 3 ≤ n) (hex : ¬ (n = 3 ∧ p ^ a = 2)) :
    Nat.card (Outer H) = 2 * a * Nat.gcd n (p ^ a + 1) := by
  rw [Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv]
  exact hK.card_outer_psu hn hex

/-- Homogeneity transports one actual PSU identification to every actual
simple factor, with their full outer orders computed by CFSG. -/
theorem factorization_psu_outer {H : Type*} [Group H] (h : Factorization H)
    (i₀ : Factor H) {K : Type} [Group K] (e₀ : i₀.val ≃* K)
    {n p a : ℕ} (hK : LieModel K .PSU n p a)
    (hn : 3 ≤ n) (hex : ¬ (n = 3 ∧ p ^ a = 2)) :
    (∀ i : Factor H, Nonempty (i.val ≃* K)) ∧
      Nonempty ((Factor H → K) ≃* H) ∧
      ∀ i : Factor H, Nat.card (Outer i.val) = 2 * a * Nat.gcd n (p ^ a + 1) := by
  have hi (i : Factor H) : Nonempty (i.val ≃* K) :=
    (h.2.2.1 i i₀).map (fun e => e.trans e₀)
  refine ⟨hi,common_factor_power h hi,fun i => ?_⟩
  exact outer_card_of_psu_model (Classical.choice (hi i)) hK hn hex

variable {G : Type*} [Group G] [Fintype G]

/-- Every actual source factor lift is quasisimple in CFSG's vocabulary,
without a quasisimplicity or quotient-identification premise. -/
theorem residual_factorLift_quasisimple (hR : ResidualStructure (G := G))
    (N : Subgroup (G ⧸ Subgroup.center G)) (hN : MinimalNormal N) (i : Factor N) :
    CFSG.Assembly.IsQuasisimple (factorLift (preimageProjection N) i) :=
  factorLift_quasisimple (preimageProjection N) (preimageProjection_surjective N)
    (preimageProjection_ker_central N) (residual_minimal_normal_factorization hR N hN) i

/-- Source-facing outer restriction for the actual perfect lift inside
the original group's actual full preimage of a projective minimal normal
subgroup. Factorization, centrality, and perfectness come from the source. -/
theorem residual_factorLift_outer_card_dvd_psu (hR : ResidualStructure (G := G))
    (N : Subgroup (G ⧸ Subgroup.center G)) (hN : MinimalNormal N)
    (i₀ : Factor N) {K : Type} [Group K] (e₀ : i₀.val ≃* K)
    {n p a : ℕ} (hK : LieModel K .PSU n p a)
    (hn : 3 ≤ n) (hex : ¬ (n = 3 ∧ p ^ a = 2)) :
    ∀ i : Factor N,
      Nat.card (Outer (factorLift (preimageProjection N) i)) ∣
        2 * a * Nat.gcd n (p ^ a + 1) := by
  let hF := residual_minimal_normal_factorization hR N hN
  have ho := (factorization_psu_outer hF i₀ e₀ hK hn hex).2.2
  intro i
  rw [← ho i]
  exact factorLift_outer_card_dvd (preimageProjection N) (preimageProjection_surjective N)
    (preimageProjection_ker_central N) hF i

end
end AdditiveDichotomyRebuild.NativeSocleCFSGOuter
