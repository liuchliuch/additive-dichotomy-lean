import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUInvolutionLift
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSULineEquivariance

/-! The actual group over the simple unitary socle permutes the unique
involutory lifts of the isotropic transvections in its matrix source. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple CFSG.Blueprint CFSG.Assembly.LowTwoRank
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

attribute [local instance] hypProjLineMulAction

private theorem unitaryLinePerm_inner {K : Type} [Field K]
    {r ε : ℕ} (h : UnitaryFieldData 2 1 K) (hr : 1 ≤ r) (hε : ε ≤ 1)
    (q : hypPSU h r ε) :
    linePerm h hr hε (MulAut.conj q) = hypProjLineAction h r ε q := by
  symm
  apply (eq_linePerm_iff h hr hε _ _).mpr
  intro L
  rw [← stabilizer_hypProjLine, ← stabilizer_hypProjLine]
  exact (MulAction.stabilizer_smul_eq_stabilizer_map_conj q L).symm

private def modelConj {Q S : Type*} [Group Q] [Group S]
    (N : Subgroup Q) [N.Normal] (u : N ≃* S) : Q →* MulAut S where
  toFun g := u.symm.trans ((MulAut.conjNormal (H := N) g).trans u)
  map_one' := by
    apply MulEquiv.ext
    intro x
    rw [map_one]
    simp
  map_mul' g k := by
    apply MulEquiv.ext
    intro x
    rw [map_mul]
    simp only [MulEquiv.trans_apply,MulAut.mul_apply,MulEquiv.symm_apply_apply]

/-- Over any supplied four-field realization of the same simple socle,
choose the actual involutions and their exact inner line action. -/
theorem psu_two_actual_line_transvections_for_unitary_model {G : Type*} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {r ε : ℕ} (hr : 1 ≤ r) (hε : ε ≤ 1)
    (hdim : 8 ≤ 2*r+ε) (hK : LieModel K .PSU (2*r+ε) 2 1)
    {F : Type} [Field F] (h : UnitaryFieldData 2 1 F) (u : A.simpleSubgroup ≃* hypPSU h r ε) :
    ∃ (T : hypIsotropicLines h r ε→socleLift A) (η : G→*Equiv.Perm (hypIsotropicLines h r ε)),
        (∀ L, T L ^ 2 = 1 ∧ (T L).val ∉ Subgroup.center G ∧
          u (socleLiftProjection A (T L)) = hypProjectiveLineTransvection h (by omega : 3 ≤ 2*r+ε) L) ∧
        (∀ g L, g * (T L).val * g⁻¹ = (T (η g L)).val) ∧
        (∀ q : hypPSU h r ε, ∃ g : G, η g = hypProjLineAction h r ε q) ∧
        ∀ L, η (T L).val=hypProjLineAction h r ε (hypProjectiveLineTransvection h (by omega) L) := by
  letI : Finite F := h.finite
  let π := QuotientGroup.mk' (Subgroup.center G)
  let E := socleLift A
  let f := socleLiftProjection A
  let : A.simpleSubgroup.Normal := A.minimalNormal.1
  let : E.Normal := inferInstanceAs ((socleLift A).Normal)
  let α := (modelConj A.simpleSubgroup u).comp π
  let η := (linePerm h hr hε).comp α
  have hc := socleLiftProjection_kernel_coprime_psu_two A e hdim hK
  let q (L : hypIsotropicLines h r ε) :=
    u.symm (hypProjectiveLineTransvection h (by omega) L)
  have hq (L) : q L ^ 2 = 1 := by
    dsimp only [q]
    rw [← map_pow,hypProjectiveLineTransvection_sq,map_one]
  let ex (L) := ExistsUnique.exists (existsUnique_involution_preimage_of_central_odd_kernel f
    (socleLiftProjection_surjective A) (socleLiftProjection_ker_central A) hc (q L) (hq L))
  let t (L) : E := Classical.choose (ex L)
  have ht (L) : f (t L) = q L ∧ t L ^ 2 = 1 := Classical.choose_spec (ex L)
  have hπ (z : E) : (f z : G ⧸ Subgroup.center G) = π z.val := rfl
  have inner (z : E) : η z.val=hypProjLineAction h r ε (u (f z)) := by
    have hy : α z.val = MulAut.conj (u (f z)) := by
      apply MulEquiv.ext
      intro s
      change u (MulAut.conjNormal (H := A.simpleSubgroup) (π z.val) (u.symm s)) =
        (u (f z))*s*(u (f z))⁻¹
      rw [←hπ]
      have he : MulAut.conjNormal (H := A.simpleSubgroup) ((f z : A.simpleSubgroup) :
          G ⧸ Subgroup.center G) (u.symm s) = f z * u.symm s * (f z)⁻¹ := Subtype.ext rfl
      rw [he,map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply]
    change linePerm h hr hε (α z.val) = _
    rw [hy,unitaryLinePerm_inner]
  refine ⟨t,η,?_,?_,?_,?_⟩
  · intro L
    refine ⟨(ht L).2, fun hz => ?_, ?_⟩
    · have hq₁ : f (t L) = 1 := Subtype.ext ((hπ _).trans ((QuotientGroup.eq_one_iff _).mpr hz))
      have hu := congrArg u ((ht L).1.symm.trans hq₁)
      simp only [q,MulEquiv.apply_symm_apply,map_one] at hu
      exact hypProjectiveLineTransvection_ne_one h (by omega) L hu
    · change u (f (t L)) = _
      rw [(ht L).1]
      exact u.apply_symm_apply _
  · intro g L
    let z := MulAut.conjNormal (H := E) g (t L)
    have hz : z ^ 2 = 1 := by dsimp only [z]; rw [← map_pow,(ht L).2,map_one]
    have hact : u (f z) = α g (u (f (t L))) := by
      simp only [z, α, MonoidHom.comp_apply, modelConj, MonoidHom.coe_mk, OneHom.coe_mk,
        MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
      congr 1
    have hfz : f z = f (t (η g L)) := u.injective (by
      rw [hact,(ht L).1,(ht _).1]
      simp only [q,MulEquiv.apply_symm_apply]
      exact hypProjectiveLineTransvection_equivariant hr hε (by omega) (α g) L)
    exact congrArg Subtype.val (involution_preimage_unique_of_central_odd_kernel f
      (socleLiftProjection_ker_central A) hc hz (ht _).2 hfz)
  · intro y
    obtain ⟨z,hz⟩ := socleLiftProjection_surjective A (u.symm y)
    refine ⟨z.val,?_⟩
    rw [inner,hz,MulEquiv.apply_symm_apply]
  · intro L
    rw [inner,(ht L).1]
    simp [q]

theorem psu_two_actual_line_transvections_with_inner_action {G : Type*} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {r ε : ℕ} (hr : 1 ≤ r) (hε : ε ≤ 1)
    (hdim : 8 ≤ 2*r+ε) (hK : LieModel K .PSU (2*r+ε) 2 1) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (h : UnitaryFieldData 2 1 F),
      ∃ (u : A.simpleSubgroup ≃* hypPSU h r ε) (T : hypIsotropicLines h r ε → socleLift A)
        (η : G →* Equiv.Perm (hypIsotropicLines h r ε)),
        (∀ L, T L ^ 2 = 1 ∧ (T L).val ∉ Subgroup.center G ∧
          u (socleLiftProjection A (T L)) = hypProjectiveLineTransvection h (by omega : 3 ≤ 2*r+ε) L) ∧
        (∀ g L, g * (T L).val * g⁻¹ = (T (η g L)).val) ∧
        (∀ q : hypPSU h r ε, ∃ g : G, η g = hypProjLineAction h r ε q) ∧
        ∀ L, η (T L).val=hypProjLineAction h r ε (hypProjectiveLineTransvection h (by omega) L) := by
  obtain ⟨-,F,_,_,hF,⟨eK⟩⟩ := hK.statedClassicalModel (by decide)
  let h : UnitaryFieldData 2 1 F := ⟨Nat.prime_two,le_rfl,by rw [hF]; norm_num⟩
  obtain ⟨R,hR⟩ := exists_isHypTransport (r := r) (ε := ε) h
  let u := e.trans (eK.trans (hypPSUEquivStatedProj h hR (by omega)).symm)
  obtain ⟨T,η,hT,hη,hinner,hroot⟩ :=
    psu_two_actual_line_transvections_for_unitary_model A e hr hε hdim hK h u
  exact ⟨F,inferInstance,inferInstance,h,u,T,η,hT,hη,hinner,hroot⟩

theorem psu_two_actual_line_transvections_with_lift {G : Type*} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {r ε : ℕ} (hr : 1 ≤ r) (hε : ε ≤ 1)
    (hdim : 8 ≤ 2*r+ε) (hK : LieModel K .PSU (2*r+ε) 2 1) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (h : UnitaryFieldData 2 1 F),
      ∃ (u : A.simpleSubgroup ≃* hypPSU h r ε) (T : hypIsotropicLines h r ε → socleLift A)
        (η : G →* Equiv.Perm (hypIsotropicLines h r ε)),
        (∀ L, T L ^ 2 = 1 ∧ (T L).val ∉ Subgroup.center G ∧
          u (socleLiftProjection A (T L)) = hypProjectiveLineTransvection h (by omega : 3 ≤ 2*r+ε) L) ∧
        (∀ g L, g * (T L).val * g⁻¹ = (T (η g L)).val) ∧
        ∀ q : hypPSU h r ε, ∃ g : G, η g = hypProjLineAction h r ε q := by
  obtain ⟨F,_,_,h,u,T,η,hT,hη,hinner,_⟩ :=
    psu_two_actual_line_transvections_with_inner_action A e hr hε hdim hK
  exact ⟨F,inferInstance,inferInstance,h,u,T,η,hT,hη,hinner⟩

theorem psu_two_actual_line_transvections {G : Type*} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {r ε : ℕ} (hr : 1 ≤ r) (hε : ε ≤ 1)
    (hdim : 8 ≤ 2*r+ε) (hK : LieModel K .PSU (2*r+ε) 2 1) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (h : UnitaryFieldData 2 1 F),
      ∃ (T : hypIsotropicLines h r ε → G) (η : G →* Equiv.Perm (hypIsotropicLines h r ε)),
        (∀ L, T L ^ 2 = 1 ∧ T L ∉ Subgroup.center G) ∧
        (∀ g L, g * T L * g⁻¹ = T (η g L)) ∧
        ∀ q : hypPSU h r ε, ∃ g : G, η g = hypProjLineAction h r ε q := by
  obtain ⟨F,_,_,h,u,T,η,hT,hG,hinner⟩ :=
    psu_two_actual_line_transvections_with_lift A e hr hε hdim hK
  exact ⟨F,inferInstance,inferInstance,h,fun L => (T L).val,η,
    fun L => ⟨congrArg Subtype.val (hT L).1,(hT L).2.1⟩,hG,hinner⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
