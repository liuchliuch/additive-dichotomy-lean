import AdditiveDichotomyRebuild.NativeResidualTensorFactorsCentral
import AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesLiftProduct

/-! A perfect projective subgroup with irreducible full preimage is
self-centralizing in the actual quotient by the ambient center. -/
namespace AdditiveDichotomyRebuild.NativeResidualAlmostSimpleCentralizer
open Representation NativePrimitiveNormalRestrictionPreimage
open NativeResidualTensorFactorsCentral
open scoped MonoidAlgebra
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {G V : Type*} [Group G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Schur scalarity and faithfulness place the whole actual centralizer
of an irreducibly acting subgroup in the original ambient center. -/
theorem centralizer_le_center_of_irreducible_restriction
    (ρ : Representation ℂ G V) (hf : Function.Injective ρ) (P : Subgroup G)
    [IsIrreducible (ρ.comp P.subtype)] :
    Subgroup.centralizer (P : Set G) ≤ Subgroup.center G := by
  intro x hx
  let σ : Representation ℂ P V := ρ.comp P.subtype
  let F : IntertwiningMap σ σ :=
    { toLinearMap := ρ x
      isIntertwining' p := by
        change ρ x * ρ p.val = ρ p.val * ρ x
        rw [← map_mul,← map_mul]
        exact congrArg ρ (Subgroup.mem_centralizer_iff.mp hx p.val p.property).symm }
  obtain ⟨c,hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective F
  have hs : ρ x = c • (1 : Module.End ℂ V) :=
    (congrArg IntertwiningMap.toLinearMap hc).symm
  rw [Subgroup.mem_center_iff]
  intro g
  apply hf
  rw [map_mul,map_mul,hs]
  simp

/-- In a central extension, the full lift of the centralizer of a perfect
subgroup commutes with its entire full lift. Hall--Witt first gives exact
commutation with the derived lift; the central kernel supplies the rest. -/
theorem centralizer_lift_le_centralizer_fullPreimage
    (T : Subgroup (G ⧸ Subgroup.center G)) [Group.IsPerfect T] :
    fullPreimage (Subgroup.centralizer (T : Set (G ⧸ Subgroup.center G))) ≤
      Subgroup.centralizer (fullPreimage T : Set G) := by
  let f := QuotientGroup.mk' (Subgroup.center G)
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hk : f.ker ≤ Subgroup.center G := by simp [f]
  let C := Subgroup.centralizer (T : Set (G ⧸ Subgroup.center G))
  have hTC : ⁅T,C⁆ = ⊥ := by
    rw [Subgroup.commutator_comm]
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.mpr le_rfl
  have hD := derivedLift_centralizes_lift f hf hk T C hTC
  intro x hx
  have hxC : x ∈ lift f C := hx
  have hfull : fullPreimage T ≤ Subgroup.centralizer ({x} : Set G) := by
    change lift f T ≤ _
    rw [lift_eq_derivedLift_sup_ker f hf T]
    apply sup_le
    · intro y hy
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      have hz' : z = x := Set.mem_singleton_iff.mp hz
      subst z
      exact Subgroup.mem_centralizer_iff.mp (hD hy) x hxC
    · exact hk.trans (Subgroup.center_le_centralizer _)
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  exact (Subgroup.mem_centralizer_iff.mp (hfull hy) x (Set.mem_singleton x)).symm

/-- The actual projective centralizer is trivial. The conclusion concerns
the original quotient G/Z(G), not an abstract isomorphic copy. -/
theorem projective_centralizer_eq_bot
    (ρ : Representation ℂ G V) (hf : Function.Injective ρ)
    (T : Subgroup (G ⧸ Subgroup.center G)) [Group.IsPerfect T]
    [IsIrreducible (ρ.comp (fullPreimage T).subtype)] :
    Subgroup.centralizer (T : Set (G ⧸ Subgroup.center G)) = ⊥ := by
  have hle : fullPreimage (Subgroup.centralizer (T : Set (G ⧸ Subgroup.center G))) ≤
      Subgroup.center G :=
    (centralizer_lift_le_centralizer_fullPreimage T).trans
      (centralizer_le_center_of_irreducible_restriction ρ hf (fullPreimage T))
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro q hq
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
  exact (QuotientGroup.eq_one_iff x).mpr (hle hq)
end
end AdditiveDichotomyRebuild.NativeResidualAlmostSimpleCentralizer
