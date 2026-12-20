import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeVisibility
import AdditiveDichotomyRebuild.NativeCanonicalWeilOrdinaryRecognition

/-! The fused projective graph lifts onto the entire original ordinary
terminal derived group. This includes centerful local ranks. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower
open NativeWeilFusionCapacity NativeDihedralSocleExtraction
open NativeCyclicWeilFusion NativeCyclicChargeNormalizer
open NativeCFSGUnitaryModularDegrees CFSG.LieType.Universal.Unitary
open CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [Finite F] [CharP F 2]

/-- Exact ordinary residual range and all three charge projections
come from the even-rank universal cover. -/
theorem exists_oddCharge_ordinary_cover (hF : Nat.card F = 4)
    (G : GateLibrary) {k : ℕ} (hk : 9 ≤ k) (hn : Odd k) (he : Even (k-1))
    (hG : ∀ g, Fixed (G.matrix g)) (w : ℂ) (hw : IsPrimitiveRoot w 3)
    [Finite (widthGroup G k)]
    (C : ∀ i : Fin 3, ClassifiedSector F (chargeMap G hn hG (w^i.val)) (k-1))
    (E : Fin 3 → MulAut (BinaryProjectiveSU F (k-1)))
    (hE : ∀ i x, E i ((C 0).residualMap x) = (C i).residualMap x) :
    ∃ u : StandardSU F (k-1) →* WidthResidual (widthGroup G k),
      Function.Surjective u ∧
      ∀ i a, (C i).residualMap (u a) = E i (binaryUnitaryCover hF (k-1) a) := by
  let D := WidthResidual (widthGroup G k)
  let p := (C 0).residualMap
  have hp := (C 0).residualMap_surjective hF (by omega : 5 ≤ k-1)
  have hc : p.ker ≤ Subgroup.center D := by
    intro x hx
    have hP : x.val ∈ Subgroup.center (widthGroup G k) := by
      apply oddCharge_projective_kernel_central G hn hG w hw x.val
      intro i
      apply ((C i).residualMap_eq_one_iff x).mp
      rw [←hE i x,show (C 0).residualMap x = 1 from MonoidHom.mem_ker.mp hx,map_one]
    exact Subgroup.mem_center_iff.mpr (fun y => Subtype.ext (Subgroup.mem_center_iff.mp hP y.val))
  let q := binaryUnitaryCover hF (k-1)
  obtain ⟨u,hu⟩ := standardSU_lift_even hF he (by omega : 8 ≤ k-1) p hp hc q
  letI : Group.IsPerfect (StandardSU F (k-1)) := standardSU_perfect hF (by omega)
  letI : Group.IsPerfect u.range := Group.IsPerfect.range u
  letI : Group.IsPerfect (⊤ : Subgroup D) := Group.IsPerfect.ofSurjective
    (f := (Subgroup.topEquiv (G := D)).symm.toMonoidHom) (Subgroup.topEquiv (G := D)).symm.surjective
  have huTop : u.range = ⊤ := by
    apply perfect_subgroups_eq_of_same_central_image p hc
    rw [←MonoidHom.range_comp,hu,MonoidHom.range_eq_top.mpr (binaryUnitaryCover_surjective hF (k-1)),
      Subgroup.map_top_of_surjective p hp]
  refine ⟨u,MonoidHom.range_eq_top.mp huTop,fun i a => ?_⟩
  rw [←hE i (u a)]
  exact congrArg (E i) (DFunLike.congr_fun hu a)

/-- At the centerless ambient rank the same actual ordinary residual
is isomorphic to the full special unitary group. -/
theorem exists_oddCharge_ordinary_equiv_of_centerless (hF : Nat.card F = 4)
    (G : GateLibrary) {k : ℕ} (hk : 9 ≤ k) (hn : Odd k) (he : Even (k-1))
    (hCoprime : Nat.gcd (k-1) 3 = 1)
    (hG : ∀ g, Fixed (G.matrix g)) (w : ℂ) (hw : IsPrimitiveRoot w 3)
    [Finite (widthGroup G k)]
    (C : ∀ i : Fin 3, ClassifiedSector F (chargeMap G hn hG (w^i.val)) (k-1))
    (E : Fin 3 → MulAut (BinaryProjectiveSU F (k-1)))
    (hE : ∀ i x, E i ((C 0).residualMap x) = (C i).residualMap x) :
    ∃ u : StandardSU F (k-1) ≃* WidthResidual (widthGroup G k),
      ∀ i a, (C i).residualMap (u a) = E i (binaryUnitaryCover hF (k-1) a) := by
  obtain ⟨u,hu,hproj⟩ := exists_oddCharge_ordinary_cover hF G hk hn he hG w hw C E hE
  let q : StatedSU (k-1) 2 F →* BinaryProjectiveSU F (k-1) := QuotientGroup.mk' _
  have hq : Function.Injective q := by
    apply (MonoidHom.ker_eq_bot_iff q).mp
    rw [QuotientGroup.ker_mk',statedSU_scalar_eq_bot hF (by omega) hCoprime]
  have hcover : Function.Injective (binaryUnitaryCover hF (k-1)) :=
    hq.comp (equivStatedSU (p := 2) (f := 1) (by simpa using hF) (k-1)).injective
  have hu' : Function.Injective u := by
    intro x y h
    apply hcover
    apply (E 0).injective
    rw [←hproj 0 x,←hproj 0 y,h]
  exact ⟨MulEquiv.ofBijective u ⟨hu',hu⟩,hproj⟩

end
end AdditiveDichotomyRebuild.NativeTetrahedral
