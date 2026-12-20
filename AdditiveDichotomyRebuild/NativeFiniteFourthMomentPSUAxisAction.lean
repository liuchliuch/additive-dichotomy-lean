import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryOppositionGeometry
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUPairTrace

/-! The central shift on the unitary axis chart is the literal
conjugation by the original lifted line transvection. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module NativeResidualAlmostSimple CFSG.Blueprint CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LocalAnalysis.GorensteinLyons CFSG.LocalAnalysis.GorensteinLyons.FourUnitary
open CFSG.LocalAnalysis.GorensteinLyons.FourUnitary.AxisFlag
open scoped Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] hypProjLineMulAction

variable {F : Type} [Field F] {r ε : ℕ} (h : UnitaryFieldData 2 1 F)
local notation "V" => HypIndex r ε → F
local notation "B" => hypForm h r ε
local notation "X" => UnitaryLines h r ε

/-- The regular chart associates each axis-kernel element with the
corresponding opposite projective line. -/
def unitaryAxisChart {e f : V} (L : X) (hL : (L : Submodule F V)=F ∙ e)
    (he : B e e=0) (hf : B f f=0) (hef : B e f=1) :
    axisKernel B e ≃ {M : X // ¬LineOrth h L M} :=
  (axisNormalizedOrbitEquiv (hypForm_isSymm h) he hf hef).trans (hypNormalizedOppositeLines h L hL)

/-- The axial transvection acts on the chart by its central shift. -/
theorem unitaryAxisChart_shift {e f : V} (hn : 3 ≤ 2*r+ε) (he₀ : e ≠ 0)
    (L : X) (hL : (L : Submodule F V)=F ∙ e)
    (he : B e e=0) (hf : B f f=0) (hef : B e f=1) (g : axisKernel B e) :
    let E := unitaryAxisChart h L hL he hf hef
    let z : axisKernel B e :=
      ⟨hermTransvectionGL B he 1,transvectionGL_mem_axisKernel (hypForm_isSymm h) he⟩
    hypUnitaryLineTransvection h hn L • (E g).val = (E (z*g)).val := by
  intro E z
  let u := hypUnitaryLineTransvection h hn L
  apply Subtype.ext
  change u.val • (F ∙ axisApply g f) = F ∙ axisApply (z*g) f
  rw [gl_smul_span]
  apply congrArg (fun v : V => F ∙ v)
  change u • axisApply g f = axisApply (z*g) f
  rw [show u=hypUnitaryVectorTransvection h hn e he₀ he from
      hypUnitaryLineTransvection_eq h hn L e he₀ he hL,hypUnitaryVectorTransvection_action]
  change _ = (hermTransvectionGL B he 1 : V →ₗ[F] V) (axisApply g f)
  rw [coe_hermTransvectionGL,transvection_one_apply]

private theorem linePerm_inner_apply (hr : 1 ≤ r) (hε : ε ≤ 1)
    (q : hypPSU h r ε) (L : X) :
    linePerm h hr hε (MulAut.conj q) L = q • L := by
  have heq : hypProjLineAction h r ε q = linePerm h hr hε (MulAut.conj q) := by
    apply (eq_linePerm_iff h hr hε _ _).mpr
    intro M
    rw [←stabilizer_hypProjLine,←stabilizer_hypProjLine]
    exact (MulAction.stabilizer_smul_eq_stabilizer_map_conj q M).symm
  exact congrArg (fun p : Equiv.Perm X => p L) heq.symm

/-- The conjugation relation is transported through the actual odd
central kernel to the originally given group elements. -/
theorem psu_two_lifted_axis_chart_shift {G : Type*} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (eK : A.simpleSubgroup ≃* K) (hr : 1 ≤ r) (hε : ε ≤ 1)
    (hn : 8 ≤ 2*r+ε) (hK : LieModel K .PSU (2*r+ε) 2 1)
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (T : X→socleLift A)
    (hT₂ : ∀ L, T L^2=1)
    (hT : ∀ L, u (socleLiftProjection A (T L))=hypProjectiveLineTransvection h (by omega) L)
    {e f : V} (he₀ : e ≠ 0) (L : X) (hL : (L : Submodule F V)=F ∙ e)
    (he : B e e=0) (hf : B f f=0) (hef : B e f=1) (g : axisKernel B e) :
    let E := unitaryAxisChart h L hL he hf hef
    let z : axisKernel B e :=
      ⟨hermTransvectionGL B he 1,transvectionGL_mem_axisKernel (hypForm_isSymm h) he⟩
    T L * T (E g).val * T L = T (E (z*g)).val := by
  intro E z
  let φ := socleLiftProjection A
  let q := T L * T (E g).val * (T L)⁻¹
  have hq : q^2=1 := by
    change (MulAut.conj (T L) (T (E g).val))^2=1
    rw [←map_pow,hT₂,map_one]
  let p := hypProjectiveLineTransvection h (by omega : 3 ≤ 2*r+ε) L
  have hE : hypUnitaryLineTransvection h (by omega) L • (E g).val=(E (z*g)).val :=
    unitaryAxisChart_shift h (by omega) he₀ L hL he hf hef g
  have hproj : u (φ q)=u (φ (T (E (z*g)).val)) := by
    simp only [q,φ,map_mul,map_inv,hT]
    change MulAut.conj p (hypProjectiveLineTransvection h (by omega) (E g).val) = _
    rw [hypProjectiveLineTransvection_equivariant hr hε (by omega),linePerm_inner_apply,
      show p • (E g).val = hypUnitaryLineTransvection h (by omega) L • (E g).val from
        hypProjLineAction_hypProj_apply h _ _,hE]
  have hc := socleLiftProjection_kernel_coprime_psu_two A eK hn hK
  have hEq := involution_preimage_unique_of_central_odd_kernel φ
    (socleLiftProjection_ker_central A) hc hq (hT₂ _) (u.injective hproj)
  have hInv : (T L)⁻¹=T L := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [pow_two] using hT₂ L
  simpa only [q,hInv] using hEq

/-- Conjugacy of natural transvections already holds in the literal
special unitary cover. -/
theorem hypUnitaryLineTransvection_inner (hn : 3≤2*r+ε)
    (g : hypSU h r ε) (L : X) :
    g*hypUnitaryLineTransvection h hn L*g⁻¹=hypUnitaryLineTransvection h hn (g • L) := by
  obtain ⟨v,hv₀,hv,hL⟩ := exists_eq_span_of_mem_hypIsotropicLines h L.property
  let w := g • v
  let a := Matrix.GeneralLinearGroup.toLin g.val
  have hi (x y : V) : B (g • x) (g • y)=B x y := hypForm_smul_smul h g x y
  have hw₀ : w≠0 := fun hw => hv₀ (by
    have hz := congrArg (fun y : V => g⁻¹ • y) hw
    simpa [w,smul_smul] using hz)
  have hw : B w w=0 := (hi v v).trans hv
  have hW : ((g • L : X):Submodule F V)=F ∙ w := by
    change g.val • (L : Submodule F V)=_
    rw [hL,gl_smul_span]
    rfl
  rw [hypUnitaryLineTransvection_eq h hn L v hv₀ hv hL,
    hypUnitaryLineTransvection_eq h hn _ w hw₀ hw hW]
  have hAction (x : V) :
      g • (hypUnitaryVectorTransvection h hn v hv₀ hv • x) =
        hypUnitaryVectorTransvection h hn w hw₀ hw • (g • x) := by
    rw [hypUnitaryVectorTransvection_action,hypUnitaryVectorTransvection_action,
      show B w (g • x)=B v x from hi v x]
    change (a : V →ₗ[F] V) (x + B v x • v) =
      (a : V →ₗ[F] V) x + B v x • (a : V →ₗ[F] V) v
    rw [LinearMap.map_add,LinearMap.map_smul]
  apply hypUnitary_eq_of_action h
  intro y
  rw [mul_smul,mul_smul,hAction,smul_inv_smul]

/-- The relation with the third root holds on the original perfect
layer, using uniqueness of involutory lifts through its odd kernel. -/
theorem psu_two_lifted_line_inner {G : Type*} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (eK : A.simpleSubgroup ≃* K) (hn : 8≤2*r+ε) (hK : LieModel K .PSU (2*r+ε) 2 1)
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (T : X→socleLift A)
    (hT₂ : ∀ L, T L^2=1)
    (hT : ∀ L, u (socleLiftProjection A (T L))=hypProjectiveLineTransvection h (by omega) L)
    (L M : X) :
    T L*T M*T L=T (hypUnitaryLineTransvection h (by omega) L • M) := by
  let t := hypUnitaryLineTransvection h (by omega : 3≤2*r+ε) L
  let f := socleLiftProjection A
  let a := T L*T M*(T L)⁻¹
  have ha : a^2=1 := by
    change (MulAut.conj (T L) (T M))^2=1
    rw [←map_pow,hT₂,map_one]
  have he : u (f a)=u (f (T (t • M))) := by
    simp only [a,f,map_mul,map_inv,hT,hypProjectiveLineTransvection]
    rw [←map_inv,←map_mul,←map_mul,hypUnitaryLineTransvection_inner]
  have hc := socleLiftProjection_kernel_coprime_psu_two A eK hn hK
  have he' := involution_preimage_unique_of_central_odd_kernel f
    (socleLiftProjection_ker_central A) hc ha (hT₂ _) (u.injective he)
  have hInv : (T L)⁻¹=T L := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hT₂ L)
  simpa only [a,hInv] using he'

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
