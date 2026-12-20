import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOrbitSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUExclusion
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentExtraspecialInvolutionSpace

/-! The ordinary fourth-moment action on a literal lifted unitary point
radical has exactly one nonlinear central constituent. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix Module CFSG.LinearGroups CFSG.Blueprint NativeResidualAlmostSimple
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LocalAnalysis.GorensteinLyons CFSG.LocalAnalysis.GorensteinLyons.FourUnitary
open CFSG.LocalAnalysis.GorensteinLyons.FourUnitary.AxisFlag
open scoped MatrixGroups Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- The actual extraspecial axis kernel embeds into the projective model
with its nontrivial central element equal to the designated transvection. -/
theorem hypProjectiveLine_radical {F : Type} [Field F] {r ε : ℕ}
    (h : UnitaryFieldData 2 1 F) (hn : 3 ≤ 2*r+ε) (L : hypIsotropicLines h r ε) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P),
      CFSG.IsExtraspecialPGroup 2 P ∧ Nat.card P = 2^(1+2*(2*r+ε-2)) ∧
      ∃ (z : Subgroup.center P) (a : P →* hypPSU h r ε),
        z.val^2=1 ∧ Function.Injective a ∧ a z.val = hypProjectiveLineTransvection h hn L := by
  classical
  let _ : Finite F := h.finite
  obtain ⟨v,hv,hvv,hL⟩ := exists_eq_span_of_mem_hypIsotropicLines h L.property
  let B := hypForm h r ε
  have hs := hypForm_isSymm (r := r) (ε := ε) h
  have hsep := hypForm_separatingLeft (r := r) (ε := ε) h
  have hd : finrank F (HypIndex r ε → F) = 2*r+ε := finrank_hypIndex_fun
  obtain ⟨-,hT,-,-,hZ,-,-,hP,-,hCard,hSU,-⟩ :=
    four_element_unitary_axis_flag_kernel_and_regular_orbit h hs hsep (hd.symm ▸ hn) hv hvv
  let P := axisKernel B v
  let z₀ : P := ⟨hermTransvectionGL B hvv 1,hT⟩
  let z : Subgroup.center P := ⟨z₀, by rw [hZ]; exact Subgroup.mem_zpowers _⟩
  have hz₂ : z.val^2=1 := by
    rw [← orderOf_transvection_mk hs hsep hv hvv]
    exact pow_orderOf_eq_one _
  let i : P →* hypSU h r ε :=
    { toFun := fun g => ⟨Matrix.GeneralLinearGroup.toLin.symm g.val,
        (toLin_mem_sesqSpecialUnitaryGroup_iff h (hypGram r ε F) _).mp (by
          rw [MulEquiv.apply_symm_apply]
          exact hSU g.property)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a.val b.val) }
  have hi : Function.Injective i := fun _ _ he =>
    Subtype.ext (Matrix.GeneralLinearGroup.toLin.symm.injective (congrArg Subtype.val he))
  have hf : Finite P := Finite.of_injective i hi
  let π := hypProj h r ε
  have hcop : Nat.Coprime 2 (Nat.card π.ker) := by
    change Nat.Coprime 2 (Nat.card (hypProj h r ε).ker)
    rw [ker_hypProj, card_hypScalars h (by omega)]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (not_dvd_gcd_pow_add_one h _)
  let a := π.comp i
  have ha : Function.Injective a := injective_comp_of_coprime_two hP.1 i hi π hcop
  have hmatch : a z.val = hypProjectiveLineTransvection h hn L := by
    rw [hypProjectiveLineTransvection,hypUnitaryLineTransvection_eq h hn L v hv hvv hL]
    rfl
  exact ⟨P,inferInstance,hf,hP,hd ▸ hCard,z,a,hz₂,ha,hmatch⟩

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- For every literal lifted transvection the negative eigenspace is the
unique nonlinear constituent of the original action of its axis radical. -/
theorem psu_two_moment_two_radical_trace
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {F : Type} [Field F] {r ε : ℕ}
    (h : UnitaryFieldData 2 1 F) (hn : 8 ≤ 2*r+ε) (hK : LieModel K .PSU (2*r+ε) 2 1)
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (L : hypIsotropicLines h r ε)
    (t : socleLift A) (ht : t^2=1)
    (htL : u (socleLiftProjection A t) = hypProjectiveLineTransvection h (by omega) L) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (b : P →* socleLift A) (z : Subgroup.center P),
      CFSG.IsExtraspecialPGroup 2 P ∧ Nat.card P = 2^(1+2*(2*r+ε-2)) ∧ Function.Injective b ∧
      b z.val = t ∧
        let σ := (MultiplicityBellForms.representation ρ).comp ((socleLift A).subtype.comp b)
        let W := extraspecialNegativeSpace σ z
        finrank ℂ W.toSubmodule = 2^(2*r+ε-2) ∧ W.toRepresentation.IsIrreducible ∧
        Matrix.trace (ρ t.val).val = (Fintype.card ι : ℂ) - 2*(2:ℂ)^(2*r+ε-2) := by
  classical
  let f := socleLiftProjection A
  obtain ⟨P,_,_,hP,hCard,z,a,hz₂,ha,hmatch⟩ :=
    hypProjectiveLine_radical h (by omega) L
  let a₀ := u.symm.toMonoidHom.comp a
  have hc := socleLiftProjection_kernel_coprime_psu_two A e hn hK
  obtain ⟨b,hb,hf⟩ := exists_injective_lift_of_odd_kernel hP.1 f
    (socleLiftProjection_surjective A) hc a₀ (u.symm.injective.comp ha)
  have hfz : f (b z.val) = f t := by
    change (f.comp b) z.val = _
    rw [hf]
    change u.symm (a z.val) = _
    rw [hmatch,←htL,MulEquiv.symm_apply_apply]
  have hb₂ : (b z.val)^2=1 := by rw [←map_pow,hz₂,map_one]
  have hz := involution_preimage_unique_of_central_odd_kernel f
    (socleLiftProjection_ker_central A) hc hb₂ ht hfz
  let σ := (MultiplicityBellForms.representation ρ).comp ((socleLift A).subtype.comp b)
  have hσ : Function.Injective σ := by
    intro x y he
    apply hb
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective he
  have hz₁ : z.val ≠ 1 := by
    intro he
    rw [he,map_one] at hmatch
    exact hypProjectiveLineTransvection_ne_one h (by omega) L hmatch.symm
  have hnt : σ z.val ≠ 1 := fun he => hz₁ (hσ (he.trans σ.map_one.symm))
  have hd' := psu_two_moment_two_exact_degree ρ hρ hd hm A e hn hK
  have hpow : (2:ℤ)^(2*r+ε) = 4*(2:ℤ)^(2*r+ε-2) := by
    conv_lhs => rw [show 2*r+ε=2+(2*r+ε-2) by omega,pow_add]
    norm_num
  have hs : ((-1:ℤ)^(2*r+ε))^2=1 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
  have hpos : (0:ℤ) < (2:ℤ)^(2*r+ε-2) := by positivity
  have hsmall : (Fintype.card ι:ℤ) < 2*(2:ℤ)^(2*r+ε-2) := by
    rw [hpow] at hd'
    nlinarith
  have hlim : finrank ℂ (ι → ℂ) < 2*2^(2*r+ε-2) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact_mod_cast hsmall
  obtain ⟨hneg,hIr⟩ := extraspecial_two_negativeSpace_exact hP hCard σ z hz₂ hnt hlim
  have hσz₂ : (σ z.val)^2=1 := by rw [←map_pow,hz₂,map_one]
  have htrace := trace_sub_twice_finrank_negative hσz₂
  change LinearMap.trace ℂ (ι → ℂ) (Matrix.toLin' (ρ (b z.val).val).val) =
    (finrank ℂ (ι → ℂ):ℂ)-2*(finrank ℂ (extraspecialNegativeSpace σ z).toSubmodule:ℂ) at htrace
  rw [Matrix.trace_toLin'_eq,hz,Module.finrank_fintype_fun_eq_card,hneg] at htrace
  refine ⟨P,inferInstance,inferInstance,b,z,hP,hCard,hb,hz,hneg,hIr,?_⟩
  exact_mod_cast htrace

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
