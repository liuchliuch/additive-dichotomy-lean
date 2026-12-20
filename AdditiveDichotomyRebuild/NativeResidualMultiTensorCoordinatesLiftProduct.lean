import AdditiveDichotomyRebuild.NativeResidualTensorFactors
import AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesBinary
import Mathlib.GroupTheory.NoncommPiCoprod

/-! The actual external product of the derived simple lifts.  Its action
is irreducible because those lifts generate the original extension up to
its scalar center. No irreducibility assumption on any lift restriction
or a tensor coordinate certificate is used. -/
namespace AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesLiftProduct
open Representation NativeResidualTensorFactorsLifts NativeSocleSimpleFactorsProduct
open NativeResidualTensorFactors NativePrimitiveNormalRestrictionPreimage
open NativeNormalPRestrictionIsotypic NativeCentralFittingResidualSocle
open NativePrimitiveNormalRestrictionResidual NativeSocleSimpleFactors
open scoped MonoidAlgebra
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {M H V : Type*} [Group M] [Group H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The center of an actual irreducible complex representation acts by
scalars, directly from Mathlib's Schur theorem. -/
theorem irreducible_center_scalar (ρ : Representation ℂ M V) [IsIrreducible ρ]
    (z : Subgroup.center M) : ∃ c : ℂ, ρ z.val = c • (1 : Module.End ℂ V) := by
  let F : IntertwiningMap ρ ρ :=
    { toLinearMap := ρ z.val
      isIntertwining' g := by
        change ρ z.val * ρ g = ρ g * ρ z.val
        rw [← map_mul,← map_mul]
        exact congrArg ρ ((Subgroup.mem_center_iff.mp z.property g).symm) }
  obtain ⟨c,hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective F
  refine ⟨c,?_⟩
  exact (congrArg IntertwiningMap.toLinearMap hc).symm

/-- Generating up to the actual center preserves irreducibility after
pullback. The scalar center and the subgroup generation are used inside
the proof, rather than supplied as a representation-level certificate. -/
theorem irreducible_comp_of_range_sup_center
    (ρ : Representation ℂ M V) [IsIrreducible ρ] (a : H →* M)
    (hgen : a.range ⊔ Subgroup.center M = ⊤) : IsIrreducible (ρ.comp a) := by
  classical
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[M] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  have hbt : (⊥ : Subrepresentation (ρ.comp a)) ≠ ⊤ := by
    intro hz
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    have hh : v ∈ (⊥ : Subrepresentation (ρ.comp a)) := by rw [hz]; trivial
    exact hv hh
  have : Nontrivial (Subrepresentation (ρ.comp a)) := ⟨⟨⊥,⊤,hbt⟩⟩
  refine ⟨?_⟩
  intro S
  let T : Subrepresentation ρ :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := by
        intro g v hv
        have hg : g ∈ a.range ⊔ Subgroup.center M := by rw [hgen]; trivial
        obtain ⟨x,⟨h,rfl⟩,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
        obtain ⟨c,hc⟩ := irreducible_center_scalar ρ ⟨z,hz⟩
        rw [map_mul]
        change ρ (a h) (ρ z v) ∈ S.toSubmodule
        rw [hc]
        change ρ (a h) (c • v) ∈ S.toSubmodule
        exact S.apply_mem_toSubmodule h (S.toSubmodule.smul_mem c hv) }
  rcases eq_bot_or_eq_top T with ht | ht
  · left
    apply Subrepresentation.toSubmodule_injective
    exact congrArg (fun U : Subrepresentation ρ => U.toSubmodule) ht
  · right
    apply Subrepresentation.toSubmodule_injective
    exact congrArg (fun U : Subrepresentation ρ => U.toSubmodule) ht

variable {N : Type*} [Group N] [Finite N]
variable (f : M →* N) (hf : Function.Surjective f) (hk : f.ker ≤ Subgroup.center M)
attribute [local instance] Classical.propDecidable
include hf hk

/-- Literal pairwise commutation of the actual derived lifts. -/
theorem factorLift_pairwise_commute :
    Pairwise fun i j : Factor N => ∀ x y : M,
      x ∈ factorLift f i → y ∈ factorLift f j → Commute x y := by
  intro i j hij x y hx hy
  exact (Subgroup.mem_centralizer_iff.mp (factorLifts_centralize f hf hk i j hij hx) y hy).symm

/-- The actual multiplication homomorphism of all derived simple lifts. -/
def factorProduct : (∀ i : Factor N, factorLift f i) →* M :=
  Subgroup.noncommPiCoprod (factorLift_pairwise_commute f hf hk)

@[simp] theorem factorProduct_single [DecidableEq (Factor N)] (i : Factor N) (x : factorLift f i) :
    factorProduct f hf hk (Pi.mulSingle i x) = x :=
  Subgroup.noncommPiCoprod_mulSingle i x

@[simp] theorem factorProduct_range :
    (factorProduct f hf hk).range = ⨆ i : Factor N, factorLift f i :=
  Subgroup.noncommPiCoprod_range

variable [Nontrivial N]
variable (hchar : ∀ S : Subgroup N, S.Characteristic → S = ⊥ ∨ S = ⊤)
variable (hz : Subgroup.center N = ⊥)
include hchar hz

/-- The actual lift product generates the extension up to its own center. -/
theorem factorProduct_range_sup_center :
    (factorProduct f hf hk).range ⊔ Subgroup.center M = ⊤ := by
  apply top_le_iff.mp
  rw [← factorLifts_generate hchar hz f hf]
  exact sup_le_sup (by rw [factorProduct_range]) hk

/-- Irreducibility of the external lift product is derived from the
original extension action and the proved generation theorem. -/
theorem factorProduct_irreducible (ρ : Representation ℂ M V) [IsIrreducible ρ] :
    IsIrreducible (ρ.comp (factorProduct f hf hk)) :=
  irreducible_comp_of_range_sup_center ρ (factorProduct f hf hk)
    (factorProduct_range_sup_center f hf hk hchar hz)

omit hchar hz [Nontrivial N] [FiniteDimensional ℂ V] in
/-- The simple-factor restrictions of the actual external product remain
faithful even though central relations can give the product a kernel. -/
theorem factorProduct_single_injective [DecidableEq (Factor N)] (ρ : Representation ℂ M V)
    (hρ : Function.Injective ρ) (i : Factor N) :
    Function.Injective (fun x : factorLift f i =>
      (ρ.comp (factorProduct f hf hk)) (Pi.mulSingle i x)) := by
  intro x y he
  apply Subtype.val_injective
  apply hρ
  simpa using he

omit hf hk hchar hz
section Source
variable {G : Type*} [Group G] [Fintype G] {n : ℕ}
open GateSemantics

/-- The genuine residual source supplies the entire irreducible external
product action internally, including each faithful simple-factor action. -/
theorem residual_external_product
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hρ : Function.Injective ρ)
    (hR : ResidualRestriction ρ) :
    ∃ N : Subgroup (G ⧸ Subgroup.center G), MinimalNormal N ∧ Factorization N ∧
      ¬ IsMulCommutative N ∧
      IsIrreducible ((restriction ρ (fullPreimage N)).comp
        (factorProduct (preimageProjection N) (preimageProjection_surjective N)
          (preimageProjection_ker_central N))) ∧
      (∀ i : Factor N, Function.Injective (fun x : factorLift (preimageProjection N) i =>
        ((restriction ρ (fullPreimage N)).comp
          (factorProduct (preimageProjection N) (preimageProjection_surjective N)
            (preimageProjection_ker_central N))) (Pi.mulSingle i x))) := by
  classical
  obtain ⟨hR,N,hN,hfactor,hn,hi,hquot⟩ := hR
  have := hN.1
  have := hi
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN.2.1
  have hchar : ∀ S : Subgroup N, S.Characteristic → S = ⊥ ∨ S = ⊤ := by
    intro S hS
    have := hS
    exact minimal_normal_characteristic_simple N hN S
  have hz : Subgroup.center N = ⊥ := minimal_normal_center_eq_bot hR.1.2.2.2.1 N hN
  refine ⟨N,hN,hfactor,hn,?_,?_⟩
  · exact factorProduct_irreducible (preimageProjection N) (preimageProjection_surjective N)
      (preimageProjection_ker_central N) hchar hz (restriction ρ (fullPreimage N))
  · intro i
    exact factorProduct_single_injective (preimageProjection N)
      (preimageProjection_surjective N) (preimageProjection_ker_central N)
      (restriction ρ (fullPreimage N)) (restriction_injective ρ hρ (fullPreimage N)) i
end Source
end
end AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesLiftProduct
