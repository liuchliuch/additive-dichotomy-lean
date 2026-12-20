import AdditiveDichotomyRebuild.NativeTetrahedralPermutationProjection
import AdditiveDichotomyRebuild.NativeWeilFusionCentralSupports
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreScalarTransvection

/-! A projected physical swap centralizes the placed perfect spectator
core. Its involution therefore fixes that core's cubic moving space
and has rank one on the whole natural module. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open Module Representation Module.End
open NativeCFSGUnitaryModularDegrees NativeWeilFusionCapacity NativeWeilFusionCentralSupports
open NativeCyclicChargeNormalizer NativePauliRankThreeCore
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {F V : Type} [Field F] [Finite F] [CharP F 2]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private theorem displacement_sq_zero (T : Module.End F V) (hT : T^2 = 1) (x : V) :
    (T-1) ((T-1) x) = 0 := by
  have hi : T (T x) = x := by
    have h := congrArg (fun A : Module.End F V => A x) hT
    simpa only [pow_two,Module.End.mul_apply,Module.End.one_apply] using h
  have hz (y : V) : y+y = 0 := by
    rw [← two_smul F,CharTwo.two_eq_zero,zero_smul]
  change T (T x-x)-(T x-x)=0
  rw [map_sub,hi]
  calc
    _ = (x+x)-(T x+T x) := by abel
    _ = 0 := by rw [hz,hz,sub_zero]

/-- A commuting involution on a nontrivial binary special unitary
module of the minimum degree is the identity. This uses the minimum
bound on the fixed submodule and its quotient. -/
theorem involution_eq_one_of_commutes_minimum_unitary_action {r : ℕ}
    (hF : Nat.card F = 4) (hr : 5 ≤ r) (hd : finrank F V = r)
    (ρ : Representation F (StandardSU F r) V) (hVisible : ∃ g, ρ g ≠ 1)
    (T : Module.End F V) (hT : T^2=1) (hComm : ∀ g, Commute T (ρ g)) : T = 1 := by
  letI : Group.IsPerfect (StandardSU F r) := standardSU_perfect hF hr
  by_contra hn
  let N : Module.End F V := T-1
  let S : Subrepresentation ρ :=
    { toSubmodule := N.ker
      apply_mem_toSubmodule := by
        intro g x hx
        have h := ((hComm g).sub_left (Commute.one_left (ρ g))).eq
        have he := congrArg (fun A : Module.End F V => A x) h
        change N (ρ g x) = ρ g (N x) at he
        apply LinearMap.mem_ker.mpr
        rw [he,LinearMap.mem_ker.mp hx,map_zero] }
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp (show N ≠ 0 from sub_ne_zero.mpr hn)
  have hx₀ : N x ≠ 0 := by simpa only [LinearMap.zero_apply] using hx
  have hSContains : N x ∈ S.toSubmodule :=
    LinearMap.mem_ker.mpr (displacement_sq_zero T hT x)
  have hSBot : S.toSubmodule ≠ ⊥ := by
    intro h
    exact hx₀ (by simpa [h] using hSContains)
  have hSTop : S.toSubmodule ≠ ⊤ := by
    intro h
    apply hx₀
    apply LinearMap.mem_ker.mp
    change x ∈ S.toSubmodule
    rw [h]
    trivial
  have hSmallS : finrank F S.toSubmodule < r := by
    calc
      finrank F S.toSubmodule < finrank F V := Submodule.finrank_lt hSTop
      _ = r := hd
  have hSmallQ : finrank F (V ⧸ S.toSubmodule) < r := by
    letI : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hSBot
    have hpos : 0 < finrank F S.toSubmodule := Module.finrank_pos
    have h := S.toSubmodule.finrank_quotient_add_finrank
    omega
  have hVis : ∃ g, ρ ((MonoidHom.id (StandardSU F r)) g) ≠ 1 := hVisible
  rcases detects_sub_or_quotient ρ S (MonoidHom.id (StandardSU F r)) hVis with h | h
  · exact hSmallS.not_ge (unitary_module_finrank_ge hF hr S.toRepresentation h)
  · exact hSmallQ.not_ge (unitary_module_finrank_ge hF hr S.quotient h)

/-- A nonidentity involution centralizing the centerful spectator core
has displacement rank one in the original natural module. -/
theorem rank_one_of_involution_centralizing_cubic_spectator {r : ℕ}
    (hF : Nat.card F = 4) (hr : 5 ≤ r) (h₃ : 3 ∣ r) (w : Fˣ) (hw : w ≠ 1)
    (ρ : Representation F (StandardSU F r) V)
    (hd : finrank F V = r+2) (hSmall : finrank F V < r.choose 2)
    (hVisible : ρ (cubicScalarSU hF h₃ w) ≠ 1)
    (T : Module.End F V) (hT : T^2=1) (hTne : T ≠ 1) (hTComm : ∀ g, Commute T (ρ g)) :
    finrank F (T-1).range = 1 := by
  let z := cubicScalarSU hF h₃ w
  let D : Module.End F V := ρ z
  let X := cubicMoving D
  let e : (Unit → StandardSU F r) →* StandardSU F r :=
    { toFun := fun f => f ()
      map_one' := rfl
      map_mul' _ _ := rfl }
  have he (g : StandardSU F r) : e (coreCoordinate (I:=Unit) () g) = g := by
    simp [e,coreCoordinate,MonoidHom.mulSingle_apply]
  have hVis (i : Unit) : (ρ.comp e) (coreCoordinate i z) ≠ 1 := by
    cases i
    change ρ (e (coreCoordinate () z)) ≠ 1
    simpa only [he] using hVisible
  have hCap : finrank F V < (Fintype.card Unit+1)*r := by
    rw [hd,Fintype.card_unit]
    omega
  have hX : finrank F X = r := by
    have h := (cubic_centers_split_actual_supports hF hr h₃ w hw (ρ.comp e) hSmall hCap hVis ()).1
    change finrank F (cubicMoving (ρ (e (coreCoordinate () z))))=r at h
    rw [he] at h
    exact h
  have hD : D^3=1 := by rw [← map_pow,cubicScalarSU_cube,map_one]
  have hComm (g : StandardSU F r) : Commute (ρ g) D :=
    (show Commute g z from Subgroup.mem_center_iff.mp (cubicScalarSU_central hF h₃ w) g).map ρ
  have hTStable (x : V) (hx : x ∈ X) : T x ∈ X := by
    obtain ⟨y,rfl⟩ := hx
    refine ⟨T y,?_⟩
    change D (T y)-T y = T (D y-y)
    rw [map_sub]
    rw [show T (D y)=D (T y) from congrArg (fun A : Module.End F V => A y) (hTComm z).eq]
  let σ : Representation F (StandardSU F r) X :=
    ρ.subrepresentation X (fun g _ hx => moving_stable ρ hComm hx g)
  let R : Module.End F X := (T.comp X.subtype).codRestrict X (fun x => hTStable x.val x.property)
  have hR : R^2=1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change T (T x.val) = x.val
    have h := congrArg (fun A : Module.End F V => A x.val) hT
    simpa only [pow_two,Module.End.mul_apply,Module.End.one_apply] using h
  have hRComm (g : StandardSU F r) : Commute R (σ g) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun A : Module.End F V => A x.val) (hTComm g).eq
  have hNontriv : ∃ g, σ g ≠ 1 := by
    refine ⟨z,fun h => ?_⟩
    letI : Nontrivial X := Module.nontrivial_of_finrank_pos (by rw [hX]; omega)
    obtain ⟨x,hx⟩ := exists_ne (0:X)
    apply hx
    apply Subtype.ext
    have hh : D x.val = x.val := congrArg Subtype.val (DFunLike.congr_fun h x)
    have hfix : x.val ∈ Module.End.eigenspace D 1 :=
      Module.End.mem_eigenspace_iff.mpr (by simpa only [one_smul] using hh)
    exact Submodule.disjoint_def.mp (fixed_and_moving_cubic_disjoint D hD) _ hfix x.property
  have hR₁ := involution_eq_one_of_commutes_minimum_unitary_action hF hr hX σ hNontriv R hR hRComm
  let N : Module.End F V := T-1
  have hFixX : X ≤ N.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    change T x - x = 0
    have hxR := congrArg Subtype.val (DFunLike.congr_fun hR₁ (⟨x,hx⟩ : X))
    change T x = x at hxR
    exact sub_eq_zero.mpr hxR
  have hRangeFix : N.range ≤ Module.End.eigenspace D 1 := by
    rintro _ ⟨x,rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    rw [one_smul]
    have h := LinearMap.mem_ker.mp (hFixX (show D x-x ∈ X from ⟨x,rfl⟩))
    rw [map_sub,sub_eq_zero] at h
    exact (congrArg (fun A : Module.End F V => A x) ((hTComm z).sub_left (Commute.one_left D)).symm.eq).trans h
  have hDisj : Disjoint (N.range) X :=
    (fixed_and_moving_cubic_disjoint D hD).mono_left hRangeFix
  have hBoth : N.range ⊔ X ≤ N.ker := sup_le (by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (displacement_sq_zero T hT x)) hFixX
  have hSum := Submodule.finrank_sup_add_finrank_inf_eq N.range X
  rw [hDisj.eq_bot,finrank_bot,add_zero,hX] at hSum
  have hLe := Submodule.finrank_mono hBoth
  rw [hSum] at hLe
  have hRankNull := N.finrank_range_add_finrank_ker
  rw [hd] at hRankNull
  have hRangeNe : N.range ≠ ⊥ := by
    intro hbot
    exact (sub_ne_zero.mpr hTne) ((LinearMap.range_eq_bot (f := N)).mp hbot)
  letI : Nontrivial N.range := Submodule.nontrivial_iff_ne_bot.mpr hRangeNe
  have hPos : 0 < finrank F N.range := by
    exact Module.finrank_pos
  change finrank F N.range = 1
  omega

/-- The original rank-one displacement is the literal Hermitian
transvection, with coefficient one in the four-element field. -/
theorem transvection_of_involution_centralizing_cubic_spectator {r : ℕ}
    (hF : Nat.card F = 4) (hr : 5 ≤ r) (h₃ : 3 ∣ r) (w : Fˣ) (hw : w ≠ 1)
    (ρ : Representation F (StandardSU F r) V)
    (hd : finrank F V = r+2) (hSmall : finrank F V < r.choose 2)
    (hVisible : ρ (cubicScalarSU hF h₃ w) ≠ 1)
    (B : V →ₛₗ[(sigmaFour F).toRingHom] V →ₗ[F] F) (hB : B.IsSymm) (hnd : B.SeparatingLeft)
    (g : V ≃ₗ[F] V) (hi : Function.Involutive g) (hne : g ≠ 1)
    (hg : ∀ x y, B (g x) (g y) = B x y) (hComm : ∀ a, Commute g.toLinearMap (ρ a)) :
    ∃ v : V, v ≠ 0 ∧ B v v = 0 ∧ ∀ x, g x = x+B v x • v := by
  have hInv : g.toLinearMap^2=1 := by
    apply LinearMap.ext
    intro x
    exact hi x
  have hNe : g.toLinearMap ≠ 1 := by
    intro h
    apply hne
    apply LinearEquiv.ext
    intro x
    exact DFunLike.congr_fun h x
  exact hermitian_rank_one_involution_formula B hB hnd g hi hg
    (rank_one_of_involution_centralizing_cubic_spectator hF hr h₃ w hw ρ hd hSmall hVisible
      g.toLinearMap hInv hNe hComm)

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
