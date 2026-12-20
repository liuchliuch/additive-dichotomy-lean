import AdditiveDichotomyRebuild.NativeFiniteFittingScalars
import AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionIrreducible
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Full preimages of actual normal subgroups of G/Z(G). The source moment
conditions identify their actual center with the projection kernel, giving
the literal central-quotient equivalence without a quotient-identification
premise. -/
namespace AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionPreimage
open NativeFiniteFittingScalars
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G]

/-- The full preimage under the original quotient by the ambient center. -/
abbrev fullPreimage (N : Subgroup (G ⧸ Subgroup.center G)) : Subgroup G :=
  N.comap (QuotientGroup.mk' (Subgroup.center G))

/-- The actual restricted quotient map, with its codomain restricted to N. -/
def preimageProjection (N : Subgroup (G ⧸ Subgroup.center G)) : fullPreimage N →* N :=
  (QuotientGroup.mk' (Subgroup.center G)).subgroupComap N

theorem preimageProjection_surjective (N : Subgroup (G ⧸ Subgroup.center G)) :
    Function.Surjective (preimageProjection N) :=
  (QuotientGroup.mk' (Subgroup.center G)).subgroupComap_surjective N
    (QuotientGroup.mk'_surjective _)

/-- A nonabelian quotient cannot have an abelian full preimage. -/
theorem fullPreimage_nonabelian (N : Subgroup (G ⧸ Subgroup.center G))
    (hn : ¬ IsMulCommutative N) : ¬ IsMulCommutative (fullPreimage N) := by
  intro hM
  let := hM
  apply hn
  refine ⟨⟨?_⟩⟩
  intro a b
  obtain ⟨x, rfl⟩ := preimageProjection_surjective N a
  obtain ⟨y, rfl⟩ := preimageProjection_surjective N b
  rw [← map_mul, ← map_mul, mul_comm' x y]

/-- The projection kills exactly those full-preimage elements lying in the
original ambient center. -/
theorem mem_preimageProjection_ker (N : Subgroup (G ⧸ Subgroup.center G))
    (x : fullPreimage N) : x ∈ (preimageProjection N).ker ↔ x.val ∈ Subgroup.center G := by
  change preimageProjection N x = 1 ↔ x.val ∈ Subgroup.center G
  rw [Subtype.ext_iff]
  exact QuotientGroup.eq_one_iff x.val

/-- An actual ambient-center description of the subgroup center suffices to
identify the actual projection kernel. -/
theorem center_eq_ker_of_center_map (N : Subgroup (G ⧸ Subgroup.center G))
    (hc : (Subgroup.center (fullPreimage N)).map (fullPreimage N).subtype =
      fullPreimage N ⊓ Subgroup.center G) :
    Subgroup.center (fullPreimage N) = (preimageProjection N).ker := by
  ext x
  constructor
  · intro hx
    have hm : x.val ∈ (Subgroup.center (fullPreimage N)).map (fullPreimage N).subtype :=
      ⟨x, hx, rfl⟩
    rw [hc] at hm
    exact (mem_preimageProjection_ker N x).mpr hm.2
  · intro hx
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp ((mem_preimageProjection_ker N x).mp hx) y.val

section Source
variable {ι : Type*} [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Original moment two gives the kernel-center identity internally for
every actual normal full preimage. -/
theorem moment_two_preimage_center_eq_ker
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (N : Subgroup (G ⧸ Subgroup.center G)) [N.Normal] :
    Subgroup.center (fullPreimage N) = (preimageProjection N).ker := by
  obtain ⟨χ, hi, hs, hc, hcyclic⟩ := moment_two_normal_center ρ hf hd hm (fullPreimage N)
  exact center_eq_ker_of_center_map N hc

theorem moment_three_preimage_center_eq_ker
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (N : Subgroup (G ⧸ Subgroup.center G)) [N.Normal] :
    Subgroup.center (fullPreimage N) = (preimageProjection N).ker := by
  obtain ⟨χ, hi, hs, hc, hcyclic⟩ := moment_three_normal_center ρ hf hd B hBn hB hm (fullPreimage N)
  exact center_eq_ker_of_center_map N hc

/-- The actual central quotient of the full preimage is canonically N.
Its kernel identity is proved from the original source conditions. -/
def moment_two_preimage_center_quotientEquiv
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (N : Subgroup (G ⧸ Subgroup.center G)) [N.Normal] :
    fullPreimage N ⧸ Subgroup.center (fullPreimage N) ≃* N :=
  (QuotientGroup.quotientMulEquivOfEq (moment_two_preimage_center_eq_ker ρ hf hd hm N)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (preimageProjection N) (preimageProjection_surjective N))

def moment_three_preimage_center_quotientEquiv
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (N : Subgroup (G ⧸ Subgroup.center G)) [N.Normal] :
    fullPreimage N ⧸ Subgroup.center (fullPreimage N) ≃* N :=
  (QuotientGroup.quotientMulEquivOfEq
    (moment_three_preimage_center_eq_ker ρ hf hd B hBn hB hm N)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (preimageProjection N) (preimageProjection_surjective N))

/-- Nonabelianity of the actual quotient subgroup yields irreducibility of
the original representation restricted to its full preimage. -/
theorem moment_two_preimage_restriction_irreducible
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (N : Subgroup (G ⧸ Subgroup.center G)) [N.Normal] (hn : ¬ IsMulCommutative N) :
    Representation.IsIrreducible (NativeNormalPRestrictionIsotypic.restriction ρ (fullPreimage N)) :=
  NativePrimitiveNormalRestrictionIrreducible.moment_two_nonabelian_normal_restriction_irreducible
    ρ hf hd hm (fullPreimage N) (fullPreimage_nonabelian N hn)

theorem moment_three_preimage_restriction_irreducible
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (N : Subgroup (G ⧸ Subgroup.center G)) [N.Normal] (hn : ¬ IsMulCommutative N) :
    Representation.IsIrreducible (NativeNormalPRestrictionIsotypic.restriction ρ (fullPreimage N)) :=
  NativePrimitiveNormalRestrictionIrreducible.moment_three_nonabelian_normal_restriction_irreducible
    ρ hf hd B hBn hB hm (fullPreimage N) (fullPreimage_nonabelian N hn)

end Source
end
end AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionPreimage
