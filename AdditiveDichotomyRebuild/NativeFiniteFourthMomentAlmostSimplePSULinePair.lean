import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUWeilLocal

/-! The relation of two nonorthogonal isotropic-line transvections,
transported to their literal central lifts. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module CFSG.LinearGroups CFSG.Blueprint NativeResidualAlmostSimple
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem hypUnitaryVectorPair_cube {F : Type} [Field F] {r ε : ℕ}
    (h : UnitaryFieldData 2 1 F) (hn : 3 ≤ 2*r+ε)
    {v w : HypIndex r ε → F} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvv : hypForm h r ε v v=0) (hww : hypForm h r ε w w=0)
    (hvw : hypForm h r ε v w=1) :
    (hypUnitaryVectorTransvection h hn v hv hvv *
      hypUnitaryVectorTransvection h hn w hw hww)^3 = 1 := by
  let _ : CharP F 2 := h.charP
  let B := hypForm h r ε
  have hBvw : B v w = 1 := hvw
  have hBvv : B v v = 0 := hvv
  have hBww : B w w = 0 := hww
  have hwv : B w v = 1 := by
    rw [← (hypForm_isSymm h).eq v w,hvw,map_one]
  let a := B v
  let b := B w
  let g := hypUnitaryVectorTransvection h hn v hv hvv *
    hypUnitaryVectorTransvection h hn w hw hww
  have htwo : (2:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 2
  have hc (x : F) : x+x=0 := by rw [←two_mul,htwo,zero_mul]
  have hg (x : HypIndex r ε → F) : g • x = x+b x • w+(a x+b x) • v := by
    dsimp only [g, a, b, B]
    rw [mul_smul,hypUnitaryVectorTransvection_action,hypUnitaryVectorTransvection_action,
      map_add,map_smul,hvw,smul_eq_mul,mul_one]
  have ha (x : HypIndex r ε → F) : a (g • x) = a x+b x := by
    rw [hg]
    change B v (x + b x • w + (a x+b x) • v) = _
    simp only [map_add,map_smul,hBvw,hBvv,smul_eq_mul,mul_one,mul_zero,add_zero]
    rfl
  have hb (x : HypIndex r ε → F) : b (g • x) = a x := by
    rw [hg]
    change B w (x + b x • w + (a x+b x) • v) = _
    simp only [map_add,map_smul,hBww,hwv,smul_eq_mul,mul_one,mul_zero,add_zero]
    change b x+(a x+b x)=a x
    rw [← add_assoc,add_comm (b x) (a x),add_assoc,hc,add_zero]
  have h₂ (x : HypIndex r ε → F) :
      g • (g • x) = x + (a x+b x) • w + a x • v := by
    calc
      g • (g • x) = (x+b x • w+(a x+b x) • v)+a x • w+((a x+b x)+a x) • v := by
        rw [hg (g • x),ha,hb,hg x]
      _ = x+(a x+b x) • w+((a x+b x)+b x) • v := by
        rw [add_right_comm (a x) (b x) (a x),hc,zero_add]
        module
      _ = _ := by rw [show a x+b x+b x = a x by rw [add_assoc,hc,add_zero]]
  have h₃ (x : HypIndex r ε → F) : g • (g • (g • x)) = x := by
    have ha₂ : a (g • (g • x)) = b x := by
      rw [ha,ha,hb,add_right_comm,hc,zero_add]
    have hb₂ : b (g • (g • x)) = a x+b x := by rw [hb,ha]
    calc
      g • (g • (g • x)) =
          (x+(a x+b x) • w+a x • v)+(a x+b x) • w+(b x+(a x+b x)) • v := by
        rw [hg (g • (g • x)),ha₂,hb₂,h₂]
      _ = x+((a x+b x)+(a x+b x)) • w+(a x+a x) • v := by
        rw [show b x+(a x+b x)=a x by rw [← add_assoc,add_comm (b x) (a x),add_assoc,hc,add_zero]]
        module
      _ = x := by rw [hc,hc,zero_smul,zero_smul,add_zero,add_zero]
  apply hypUnitary_eq_of_action h
  intro x
  change g^3 • x = _
  rw [show (3:ℕ)=2+1 by decide,pow_succ,pow_two,mul_smul,mul_smul,h₃,one_smul]

/-- Transvections on two nonorthogonal lines satisfy the cubic relation
in the genuine special unitary group. -/
theorem hypUnitaryLinePair_cube {F : Type} [Field F] {r ε : ℕ}
    (h : UnitaryFieldData 2 1 F) (hn : 3 ≤ 2*r+ε)
    {L M : hypIsotropicLines h r ε} (hLM : ¬ LineOrth h L M) :
    (hypUnitaryLineTransvection h hn L * hypUnitaryLineTransvection h hn M)^3=1 := by
  obtain ⟨v,hv,hvv,hL⟩ := exists_eq_span_of_mem_hypIsotropicLines h L.property
  obtain ⟨w,hw,hww,hM⟩ := exists_eq_span_of_mem_hypIsotropicLines h M.property
  let B := hypForm h r ε
  have hvw : B v w ≠ 0 := by
    intro h0
    apply hLM
    change SubOrtho B (L : Submodule F (HypIndex r ε → F)) M
    rw [hL,hM]
    exact (orth_span_iff v w).mpr h0
  let w' := (B v w)⁻¹ • w
  have hw' : w' ≠ 0 := smul_ne_zero (inv_ne_zero hvw) hw
  have hw'w' : B w' w' = 0 := by
    change B ((B v w)⁻¹ • w) ((B v w)⁻¹ • w)=0
    simp [show B w w = 0 from hww]
  have hvw' : B v w' = 1 := by simp [w',hvw]
  have hM' : (M : Submodule F (HypIndex r ε → F)) = F ∙ w' := by
    rw [hM]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hvw)) w).symm
  rw [hypUnitaryLineTransvection_eq h hn L v hv hvv hL,
    hypUnitaryLineTransvection_eq h hn M w' hw' hw'w' hM']
  exact hypUnitaryVectorPair_cube h hn hv hw' hvv hw'w' hvw'

/-- A cubic relation on two quotient involutions lifts through a central
kernel of odd cardinality when each chosen lift is an involution. -/
theorem involution_product_cube_of_odd_central_kernel
    {E Q : Type*} [Group E] [Finite E] [Group Q]
    (f : E →* Q) (hcen : f.ker ≤ Subgroup.center E)
    (hc : Nat.Coprime 2 (Nat.card f.ker))
    {t u : E} (ht : t^2=1) (hu : u^2=1) (hproj : (f t*f u)^3=1) :
    (t*u)^3=1 := by
  have hf : (t*u)^3 ∈ f.ker := by
    change f ((t*u)^3)=1
    rw [map_pow,map_mul,hproj]
  have ht' : t*t=1 := by simpa only [pow_two] using ht
  have hu' : u⁻¹=u := (eq_inv_iff_mul_eq_one.mpr (by simpa only [pow_two] using hu)).symm
  have hct : MulAut.conj t (t*u) = (t*u)⁻¹ := by
    rw [MulAut.conj_apply,←mul_assoc,ht',one_mul,mul_inv_rev,hu']
  have hfixed : MulAut.conj t ((t*u)^3) = (t*u)^3 := by
    rw [MulAut.conj_apply,Subgroup.mem_center_iff.mp (hcen hf) t,mul_inv_cancel_right]
  have he : ((t*u)^3) = ((t*u)^3)⁻¹ := by
    calc
      _ = MulAut.conj t ((t*u)^3) := hfixed.symm
      _ = _ := by rw [map_pow,hct,inv_pow]
  have hs : ((t*u)^3)^2=1 := by
    rw [pow_two]
    exact eq_inv_iff_mul_eq_one.mp he
  exact involution_preimage_unique_of_central_odd_kernel f hcen hc hs (one_pow _)
    (by rw [map_one]; exact hf)

/-- The actual nonorthogonal transvection lifts obey the same cubic
relation on the original complex linear layer. -/
theorem psu_two_lifted_linePair_cube {G : Type*} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {F : Type} [Field F] {r ε : ℕ}
    (h : UnitaryFieldData 2 1 F) (hn : 8 ≤ 2*r+ε) (hK : LieModel K .PSU (2*r+ε) 2 1)
    (u : A.simpleSubgroup ≃* hypPSU h r ε) {L M : hypIsotropicLines h r ε}
    (hLM : ¬ LineOrth h L M) {t s : socleLift A} (ht : t^2=1) (hs : s^2=1)
    (htL : u (socleLiftProjection A t) = hypProjectiveLineTransvection h (by omega) L)
    (hsM : u (socleLiftProjection A s) = hypProjectiveLineTransvection h (by omega) M) :
    (t*s)^3=1 := by
  have hc := socleLiftProjection_kernel_coprime_psu_two A e hn hK
  apply involution_product_cube_of_odd_central_kernel (socleLiftProjection A)
    (socleLiftProjection_ker_central A) hc ht hs
  apply u.injective
  rw [map_pow,map_mul,htL,hsM,map_one]
  simpa only [hypProjectiveLineTransvection,map_pow,map_mul,map_one] using congrArg (hypProj h r ε)
    (hypUnitaryLinePair_cube h (by omega) hLM)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
