import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPrimitiveWeightedOrbit

/-! A spanning primitive weighted projective-point orbit has full dimension,
even when the ambient field has nontrivial coefficient automorphisms. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {a : ℕ}

theorem squareParameterCharacter_twist_nonsquare (η : MulChar F ℂ)
    (h : ∃ s, (squareParameterCharacter η s)^2 ≠ 1) (τ : F ≃+* F) :
    ∃ s, (squareParameterCharacter (rootParameterTwist η τ) s)^2 ≠ 1 := by
  obtain ⟨s,hs⟩ := h
  let t : Fˣ := Units.map τ.symm.toMonoidHom s
  refine ⟨t, fun ht => hs (Units.ext ?_)⟩
  have he := congrArg (fun u : ℂˣ => (u : ℂ)) ht
  simp only [Units.val_pow_eq_pow_val, Units.val_one, squareParameterCharacter,
    MonoidHom.comp_apply, powMonoidHom_apply, MulChar.coe_toUnitHom,
    rootParameterTwist_apply, t, Units.coe_map, map_pow] at he ⊢
  change (η (τ (τ.symm (s : F))) ^ 2)^2 = 1 at he
  rwa [RingEquiv.apply_symm_apply] at he

/-- The point action weighted by a nonsquare character has no proper
nonzero quotient, as witnessed by the scalar commutant projection. -/
theorem primitive_weighted_point_orbit_finrank {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Finite F] [Fintype (SpPoint a F)] (ha : 2 ≤ a)
    (χ : Fˣ →* ℂˣ) (hχ : ∃ s, (χ s)^2 ≠ 1)
    (σ : Representation ℂ (StatedSp a F) V) (L : SpPoint a F → V)
    (hL : ∀ g x, σ g (L x) =
      (χ (Units.mk0 (spPointScale g x) (spPointScale_ne_zero g x)) : ℂ) • L (g • x))
    (hspan : Submodule.span ℂ (Set.range L) = ⊤) {x₀ : SpPoint a F}
    (hne : L x₀ ≠ 0) :
    finrank ℂ V = Fintype.card (SpPoint a F) := by
  classical
  let X := SpPoint a F
  let c (g : StatedSp a F) (x : X) : Fˣ := Units.mk0 (spPointScale g x) (spPointScale_ne_zero g x)
  have hc (g : StatedSp a F) (x : X) : spAct g (pointRep x) = (c g x : F) • pointRep (g • x) :=
    spPointScale_spec g x
  have hc1 (x : X) : c 1 x = 1 := Units.ext (spPointScale_one x)
  have hcmul (g h : StatedSp a F) (x : X) : c (g*h) x = c g (h • x)*c h x :=
    Units.ext (spPointScale_mul g h x)
  let d (g : StatedSp a F) (x : X) : ℂ := (χ (c g x) : ℂ)
  have hd1 (x : X) : d 1 x = 1 := by simp only [d,hc1,map_one,Units.val_one]
  have hdmul (g h : StatedSp a F) (x : X) : d (g*h) x = d g (h • x) * d h x := by
    simp only [d,hcmul,map_mul,Units.val_mul]
  have hd0 (g : StatedSp a F) (x : X) : d g x ≠ 0 := (χ (c g x)).ne_zero
  obtain ⟨P,hPP,htrP,hPc⟩ := weighted_point_orbit_projection σ L d hd1 hdmul hd0 hL hspan
  obtain ⟨u,hP⟩ := spPoint_primitive_matrix_scalar ha χ hχ c hc P hPc
  have hu0 : u ≠ 0 := by
    intro h
    have he : P=0 := by rw [hP,h,zero_smul]
    rw [he,Matrix.trace_zero] at htrP
    have hn : (finrank ℂ V : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨L x₀,hne⟩).ne'
    exact hn htrP.symm
  have hu : u=1 := by
    rw [hP,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul] at hPP
    have he := congrArg (fun M : Matrix X X ℂ => M x₀ x₀) hPP
    have hh : u*u=u := by simpa using he
    exact mul_right_cancel₀ hu0 (hh.trans (one_mul u).symm)
  rw [hP,hu,one_smul,Matrix.trace_one] at htrP
  exact_mod_cast htrP.symm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
