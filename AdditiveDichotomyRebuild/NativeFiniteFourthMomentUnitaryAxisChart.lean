import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUWeilLocal

/-! Coordinates on the regular axis-kernel orbit of a normalized
opposite isotropic vector in the literal unitary model. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.GorensteinLyons CFSG.LocalAnalysis.GorensteinLyons.FourUnitary
open CFSG.LocalAnalysis.GorensteinLyons.FourUnitary.AxisFlag
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
  {hF : UnitaryFieldData 2 1 F} {B : W →ₛₗ[hF.bar] W →ₗ[F] F} {e f : W}

/-- The inherited action of a point radical on the natural module. -/
abbrev axisApply (g : axisKernel B e) (v : W) : W :=
  (g.val : W →ₗ[F] W) v

/-- The natural partner of the fixed axis identifies the radical with
all normalized opposite isotropic vectors. -/
def axisNormalizedOrbitEquiv (hB : B.IsSymm) (he : B e e=0) (hf : B f f=0)
    (hef : B e f=1) : axisKernel B e ≃ {y : W // B y y=0 ∧ B e y=1} := by
  let φ (g : axisKernel B e) : {y : W // B y y=0 ∧ B e y=1} :=
    ⟨axisApply g f,apply_normalized g.property hf hef⟩
  refine Equiv.ofBijective φ ⟨?_,?_⟩
  · intro g k h
    have heq : axisApply g f=axisApply k f := congrArg Subtype.val h
    obtain ⟨a,ha,hu⟩ := existsUnique_apply_f hB he hf hef ((φ k).2.1) ((φ k).2.2)
    exact (hu g heq).trans (hu k rfl).symm
  · rintro ⟨y,hy,hey⟩
    obtain ⟨g,hg,-⟩ := existsUnique_apply_f hB he hf hef hy hey
    exact ⟨g,Subtype.ext hg⟩

/-- The center partner coordinate of an opposite vector is its Hermitian
pairing with the reference opposite. -/
abbrev axisPartnerCoordinate (f : W) (g : axisKernel B e) : F := B f (axisApply g f)

/-- The actual axial transvection shifts the partner coordinate by one. -/
theorem axisPartnerCoordinate_center_mul (hB : B.IsSymm) (he : B e e=0)
    (hf : B f f=0) (hef : B e f=1) (g : axisKernel B e) :
    let z : axisKernel B e := ⟨hermTransvectionGL B he 1,transvectionGL_mem_axisKernel hB he⟩
    axisPartnerCoordinate f (z*g)=axisPartnerCoordinate f g+1 := by
  intro z
  change B f ((hermTransvectionGL B he 1 : W →ₗ[F] W) (axisApply g f)) = _
  rw [coe_hermTransvectionGL,transvection_one_apply,(apply_normalized g.property hf hef).2,
    one_smul,map_add,B_f_e hB hef]

private theorem axisPartnerCoordinate_eq {g : axisKernel B e} {u : W} {a : F}
    (hB : B.IsSymm) (hf : B f f=0) (hef : B e f=1) (hu : u ∈ partnerPerp B e f)
    (hg : axisApply g f=f+u+a • e) : axisPartnerCoordinate f g=a := by
  change B f (axisApply g f)=a
  rw [hg,map_add,map_add,map_smul,hf,(mem_partnerPerp.1 hu).2,B_f_e hB hef]
  simp

/-- Squaring a radical element gives the central axial translation by the
field trace of its partner coordinate. -/
theorem axisPartner_squares_eq_one_iff_trace (hB : B.IsSymm) (he : B e e=0)
    (hf : B f f=0) (hef : B e f=1) (g : axisKernel B e) :
    g^2=1 ↔ hF.trace (axisPartnerCoordinate f g)=0 := by
  obtain ⟨u,hu,a,htr,hg,hgf⟩ := eq_flagMap_of_mem hB he hf hef g.property
  have ha := axisPartnerCoordinate_eq hB hf hef hu hgf
  rw [ha]
  have hsq : ((g^2 : axisKernel B e).val : W →ₗ[F] W) = flagMap B e 0 (hF.trace a) := by
    rw [pow_two]
    change ((g.val*g.val : LinearMap.GeneralLinearGroup F W) : W →ₗ[F] W) = _
    rw [coe_mul_eq_flagMap hB he (mem_partnerPerp.1 hu).1 (mem_partnerPerp.1 hu).1 hg hg,
      add_self_vec hF,←two_mul,two_eq_zero hF,zero_mul,zero_add,htr]
  constructor
  · intro h
    rw [h] at hsq
    have hfe := LinearMap.congr_fun hsq f
    change f=flagMap B e 0 (hF.trace a) f at hfe
    rw [flagMap_apply_f hB he hf hef (Submodule.zero_mem _),add_zero] at hfe
    have hfe := congrArg (B f) hfe
    simpa only [map_add,map_smul,hf,B_f_e hB hef,zero_add,smul_eq_mul,mul_one] using hfe.symm
  · intro h
    rw [h,flagMap_zero_zero] at hsq
    exact Subtype.ext (Units.ext hsq)

private theorem fieldFour_trace_zero_iff (a : F) :
    hF.trace a=0 ↔ a=0 ∨ a=1 := by
  constructor
  · intro h
    rw [trace_eq,FourUnitary.bar_eq_sq] at h
    have ha : a*(a+1)=0 := by linear_combination h
    rcases mul_eq_zero.mp ha with h | h
    · exact Or.inl h
    · right
      linear_combination h - two_eq_zero hF
  · rintro (rfl | rfl)
    · simp [trace_eq]
    · exact trace_one

/-- A center pair contains at most one opposite vector orthogonal to the
reference opposite. It contains one exactly when the radical element
squares to one. -/
theorem axisPartner_orthogonal_center_pair (hB : B.IsSymm) (he : B e e=0)
    (hf : B f f=0) (hef : B e f=1) (g : axisKernel B e) :
    let z : axisKernel B e := ⟨hermTransvectionGL B he 1,transvectionGL_mem_axisKernel hB he⟩
    (axisPartnerCoordinate f g=0 ∨ axisPartnerCoordinate f (z*g)=0 ↔ g^2=1) ∧
    ¬ (axisPartnerCoordinate f g=0 ∧ axisPartnerCoordinate f (z*g)=0) := by
  intro z
  rw [show axisPartnerCoordinate f (z*g) = axisPartnerCoordinate f g+1 from
    axisPartnerCoordinate_center_mul hB he hf hef g]
  have h₁ (a : F) : a+1=0 ↔ a=1 := by
    constructor
    · intro h
      linear_combination h - two_eq_zero hF
    · rintro rfl
      rw [one_add_one_eq_two]
      exact two_eq_zero hF
  rw [h₁,axisPartner_squares_eq_one_iff_trace hB he hf hef g,fieldFour_trace_zero_iff]
  exact ⟨Iff.rfl,fun h => zero_ne_one (h.1.symm.trans h.2)⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
