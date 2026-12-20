import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeRootOrbit
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUCover
import AdditiveDichotomyRebuild.NativeCoprimeCentralRootLift
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherOuterNormalizer

/-! The original group acts on the actual isotropic points of its
unitary rank-one socle. The canonical roots in its ordinary linear
extension transform under the very same point action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag NativeResidualAlmostSimple NativeCoprimeCentralRootLift
open CFSG.LocalAnalysis.ComponentInitial.StabilizerNormalizer

noncomputable section
set_option maxHeartbeats 2000000

variable {G K : Type} [Group G] [Field K] {p f : ℕ}
variable (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (h : UnitaryFieldData p f K)
variable (e : A.simpleSubgroup ≃* hypPSU h 1 1)

theorem nonempty_psu_three_hyp_model (hM : LieModel A.simpleSubgroup .PSU 3 p f) :
    ∃ (F : Type) (_ : Field F) (U : UnitaryFieldData p f F),
      Nonempty (A.simpleSubgroup ≃* hypPSU U 1 1) := by
  obtain ⟨⟨F,hF,U,⟨e₀⟩⟩,_⟩ :=
    unitary_classical_model_outer_normalizer (hM.statedClassicalModel (by decide))
  let : Field F := hF
  obtain ⟨R,hR⟩ := exists_isHypTransport (r := 1) (ε := 1) U
  exact ⟨F,hF,U,⟨e₀.trans (hypProjTransport U hR).symm⟩⟩

private abbrev π : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)

def unitaryThreeAutomorphism : G →* MulAut (hypPSU h 1 1) :=
  letI : A.simpleSubgroup.Normal := A.minimalNormal.1
  (MulAut.congr e).toMonoidHom.comp ((MulAut.conjNormal (H := A.simpleSubgroup)).comp π)

/-- The permutation action of the actual ambient group. -/
def unitaryThreePermutation : G →* Equiv.Perm (UnitaryThreePoint h) :=
  (linePerm h (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)).comp (unitaryThreeAutomorphism A h e)

theorem unitaryThreePermutation_mem_normalizer (g : G) :
    unitaryThreePermutation A h e g ∈ lineNormalizer h 1 1 := by
  rw [← range_linePerm h (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)]
  exact ⟨unitaryThreeAutomorphism A h e g,rfl⟩

private abbrev modelPermEquiv : hypPSU h 1 1 ≃* rkOneG h :=
  MonoidHom.ofInjective (hypProjLineAction_injective h (by decide : 2 ≤ 2 * 1 + 1))

/-- The projection of the literal perfect layer to the rank-one action. -/
def unitaryThreeSocleProjection : socleLift A →* rkOneG h :=
  ((modelPermEquiv h).toMonoidHom.comp e.toMonoidHom).comp (socleLiftProjection A)

theorem unitaryThreeSocleProjection_surjective :
    Function.Surjective (unitaryThreeSocleProjection A h e) :=
  (modelPermEquiv h).surjective.comp (e.surjective.comp (socleLiftProjection_surjective A))

theorem unitaryThreeSocleProjection_ker :
    (unitaryThreeSocleProjection A h e).ker = (socleLiftProjection A).ker := by
  ext z
  exact ((e.trans (modelPermEquiv h)).map_eq_one_iff)

private theorem unitaryThreeAutomorphism_lift (z : socleLift A) :
    unitaryThreeAutomorphism A h e z.val = MulAut.conj (e (socleLiftProjection A z)) := by
  let : A.simpleSubgroup.Normal := A.minimalNormal.1
  apply MulEquiv.ext
  intro k
  let s := socleLiftProjection A z
  change e (MulAut.conjNormal (H := A.simpleSubgroup) s.val (e.symm k)) =
    MulAut.conj (e s) k
  rw [MulAut.conjNormal_val, MulAut.conj_apply, MulAut.conj_apply,
    map_mul,map_mul,map_inv,e.apply_symm_apply]

theorem unitaryThreePermutation_lift (z : socleLift A) :
    unitaryThreePermutation A h e z.val = (unitaryThreeSocleProjection A h e z).val := by
  let : MulAction (hypPSU h 1 1) (UnitaryThreePoint h) := hypProjLineMulAction h
  change linePerm h (by decide : 1 ≤ 1) (by decide : 1 ≤ 1) (unitaryThreeAutomorphism A h e z.val) =
    hypProjLineAction h 1 1 (e (socleLiftProjection A z))
  rw [unitaryThreeAutomorphism_lift,linePerm,stabPerm_conj_eq,toPermHom_hypProjLine]

/-- Both the source socle and the full ambient action are doubly
transitive on the literal unitary points. -/
theorem unitaryThree_actual_two_transitive :
    letI : MulAction G (UnitaryThreePoint h) := MulAction.compHom _ (unitaryThreePermutation A h e)
    MulAction.IsMultiplyPretransitive G (UnitaryThreePoint h) 2 := by
  let : MulAction G (UnitaryThreePoint h) := MulAction.compHom _ (unitaryThreePermutation A h e)
  rw [MulAction.is_two_pretransitive_iff]
  intro x y x' y' hxy hx'y'
  obtain ⟨g,hg,h1,h2⟩ := rkOneG_two_transitive h x y x' y' hxy hx'y'
  obtain ⟨z,hz⟩ := unitaryThreeSocleProjection_surjective A h e ⟨g,hg⟩
  refine ⟨z.val,?_,?_⟩
  · change unitaryThreePermutation A h e z.val x = x'
    rw [unitaryThreePermutation_lift,hz]
    exact h1
  · change unitaryThreePermutation A h e z.val y = y'
    rw [unitaryThreePermutation_lift,hz]
    exact h2

private def unitaryThree_root_center_equiv :
    Multiplicative h.traceZero ≃* rkOneC h := by
  let φ := (hypProjLineAction h 1 1).comp ((hypProj h 1 1).comp (rkOneCHomSU h))
  have hi : Function.Injective φ := by
    intro x y he
    change rkOneU h 0 x.toAdd.val (norm_zero_add_trace x.toAdd.property) =
      rkOneU h 0 y.toAdd.val (norm_zero_add_trace y.toAdd.property) at he
    exact congrArg Multiplicative.ofAdd (Subtype.ext (rkOneU_injective he).2)
  exact MonoidHom.ofInjective hi

/-- The characteristic root over a point is literally the additive
trace-zero line, in multiplicative notation. -/
def unitaryThree_root_equiv (x : UnitaryThreePoint h) :
    Multiplicative h.traceZero ≃* unitaryThreePointRoot h x :=
  (unitaryThree_root_center_equiv h).trans (Subgroup.equivMapOfInjective _ _ (MulAut.conj _).injective)

private theorem unitaryThreeRoot_pow [CharP K p] (c : Multiplicative h.traceZero) : c ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change p • (c.toAdd : K) = 0
  rw [nsmul_eq_mul,CharP.cast_eq_zero K p,zero_mul]

private def unitaryThreeRootInclusion (x : UnitaryThreePoint h) :
    Multiplicative h.traceZero →* rkOneG h :=
  (Subgroup.inclusion (unitaryThreePointRoot_le h x)).comp (unitaryThree_root_equiv h x).toMonoidHom

variable [CharP K p]
variable (hc : Nat.Coprime p (Nat.card (socleLiftProjection A).ker))

/-- The actual exponent-p lift over each point in the perfect layer. -/
def unitaryThreeRootLift (x : UnitaryThreePoint h) : Multiplicative h.traceZero →* socleLift A :=
  liftRootHom (unitaryThreeSocleProjection_surjective A h e)
    (unitaryThreeSocleProjection_ker A h e ▸ socleLiftProjection_ker_central A)
    h.prime (unitaryThreeSocleProjection_ker A h e ▸ hc)
    (unitaryThreeRootInclusion h x) (unitaryThreeRoot_pow h)

theorem unitaryThreeRootLift_spec (x : UnitaryThreePoint h) (c : Multiplicative h.traceZero) :
    unitaryThreeSocleProjection A h e (unitaryThreeRootLift A h e hc x c) = unitaryThreeRootInclusion h x c ∧
      unitaryThreeRootLift A h e hc x c ^ p = 1 :=
  liftRootHom_spec _ _ _ _ _ _ c

theorem unitaryThreeRootLift_injective (x : UnitaryThreePoint h) :
    Function.Injective (unitaryThreeRootLift A h e hc x) := by
  intro s t he
  apply (unitaryThree_root_equiv h x).injective
  apply Subtype.ext
  exact congrArg (fun y : rkOneG h => y.val) ((unitaryThreeRootLift_spec A h e hc x s).1.symm.trans
    ((congrArg (unitaryThreeSocleProjection A h e) he).trans (unitaryThreeRootLift_spec A h e hc x t).1))

omit [CharP K p] in
private theorem unitaryThreeSocleProjection_conj (g : G) (z : socleLift A) :
    letI : A.simpleSubgroup.Normal := A.minimalNormal.1
    (unitaryThreeSocleProjection A h e (MulAut.conjNormal g z)).val =
    unitaryThreePermutation A h e g * (unitaryThreeSocleProjection A h e z).val *
      (unitaryThreePermutation A h e g)⁻¹ := by
  let : A.simpleSubgroup.Normal := A.minimalNormal.1
  have hEq : e (socleLiftProjection A (MulAut.conjNormal g z)) =
      unitaryThreeAutomorphism A h e g (e (socleLiftProjection A z)) := by
    change e (socleLiftProjection A (MulAut.conjNormal g z)) =
      e (MulAut.conjNormal (H := A.simpleSubgroup) (π g) (e.symm (e (socleLiftProjection A z))))
    rw [e.symm_apply_apply]
    apply congrArg e
    apply Subtype.ext
    change π (g * z.val * g⁻¹) = π g * π z.val * (π g)⁻¹
    rw [map_mul,map_mul,map_inv]
  change hypProjLineAction h 1 1 (e (socleLiftProjection A (MulAut.conjNormal g z))) = _
  rw [hEq]
  exact (linePerm_conj h (by decide) (by decide)
    (unitaryThreeAutomorphism A h e g) (e (socleLiftProjection A z))).symm

/-- Conjugation by the original ambient element gives an exact relabeling
of the locally lifted root elements. -/
theorem exists_unitaryThreeRootLift_conj (g : G) (x : UnitaryThreePoint h) :
    ∃ θ : Multiplicative h.traceZero ≃* Multiplicative h.traceZero,
      ∀ c, g * (unitaryThreeRootLift A h e hc x c).val * g⁻¹ =
        (unitaryThreeRootLift A h e hc (unitaryThreePermutation A h e g x) (θ c)).val := by
  let : A.simpleSubgroup.Normal := A.minimalNormal.1
  let s := unitaryThreePermutation A h e g
  let y := s x
  let m := MulAut.conj s
  have hmap : (unitaryThreePointRoot h x).map m.toMonoidHom = unitaryThreePointRoot h y :=
    (unitaryThreePointRoot_conjugate h (unitaryThreePermutation_mem_normalizer A h e g) x).symm
  let θ₀ := (Subgroup.equivMapOfInjective (unitaryThreePointRoot h x) m.toMonoidHom m.injective).trans
    (MulEquiv.subgroupCongr hmap)
  let θ := ((unitaryThree_root_equiv h x).trans θ₀).trans (unitaryThree_root_equiv h y).symm
  refine ⟨θ,fun c => ?_⟩
  let a := unitaryThreeRootLift A h e hc x c
  let b := unitaryThreeRootLift A h e hc y (θ c)
  have ha := unitaryThreeRootLift_spec A h e hc x c
  have hb := unitaryThreeRootLift_spec A h e hc y (θ c)
  have he : unitaryThreeSocleProjection A h e (MulAut.conjNormal g a) =
      unitaryThreeSocleProjection A h e b := by
    apply Subtype.ext
    rw [unitaryThreeSocleProjection_conj,ha.1,hb.1]
    change s * ((unitaryThree_root_equiv h x) c).val * s⁻¹ =
      ((unitaryThree_root_equiv h y) (θ c)).val
    simp only [θ,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
    rfl
  have hap : (MulAut.conjNormal g a)^p = 1 := by
    rw [← map_pow,ha.2,map_one]
  exact congrArg Subtype.val (unique_pow_lift
    (unitaryThreeSocleProjection_ker A h e ▸ socleLiftProjection_ker_central A)
    (unitaryThreeSocleProjection_ker A h e ▸ hc) he hap hb.2)

/-- A genuine element of the original group inverts the lifted base
root subgroup. Its existence only needs the local coprime kernel. -/
theorem exists_unitaryThreeRootLift_inverter :
    ∃ g : G, ∀ c : Multiplicative h.traceZero,
      g * (unitaryThreeRootLift A h e hc (infL h) c).val * g⁻¹ =
        (unitaryThreeRootLift A h e hc (infL h) c⁻¹).val := by
  let : A.simpleSubgroup.Normal := A.minimalNormal.1
  obtain ⟨t,ht⟩ := unitary_three_root_center_inversion h
  obtain ⟨g,hg⟩ := unitaryThreeSocleProjection_surjective A h e t
  refine ⟨g.val,fun c => ?_⟩
  let a := unitaryThreeRootLift A h e hc (infL h) c
  let b := unitaryThreeRootLift A h e hc (infL h) c⁻¹
  have ha := unitaryThreeRootLift_spec A h e hc (infL h) c
  have hb := unitaryThreeRootLift_spec A h e hc (infL h) c⁻¹
  have haC : ((unitaryThreeRootInclusion h (infL h)) c).val ∈ rkOneC h := by
    rw [← unitaryThreePointRoot_inf h]
    exact ((unitaryThree_root_equiv h (infL h)) c).property
  have he : unitaryThreeSocleProjection A h e (MulAut.conjNormal g.val a) =
      unitaryThreeSocleProjection A h e b := by
    apply Subtype.ext
    rw [unitaryThreeSocleProjection_conj,unitaryThreePermutation_lift,hg,ha.1,hb.1,map_inv]
    exact ht _ haC
  have hap : (MulAut.conjNormal g.val a)^p = 1 := by
    rw [← map_pow,ha.2,map_one]
  exact congrArg Subtype.val (unique_pow_lift
    (unitaryThreeSocleProjection_ker A h e ▸ socleLiftProjection_ker_central A)
    (unitaryThreeSocleProjection_ker A h e ▸ hc) he hap hb.2)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
