import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpCenterWeights

/-! Inversion of a represented order-three center element requires two
distinct nonlinear extraspecial constituents in the ambient degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.FeitThompson Representation Module
noncomputable section
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

variable {P G V : Type*} [Group P] [Finite P] [Group G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem exists_irreducible_subrepresentation_nontrivial_at
    (σ : Representation ℂ P V) (z : P) (hz : σ z ≠ 1) :
    ∃ S : Subrepresentation σ, IsIrreducible S.toRepresentation ∧ S.toRepresentation z ≠ 1 := by
  classical
  obtain ⟨m,S,hbij,hi⟩ := exists_bijective_coeLinearMap_isIrreducible
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') σ
  by_contra! h
  have he (i : Fin m) : (S i).toRepresentation z = 1 := h (S i) (hi i)
  let j := DirectSum.coeLinearMap (fun i => (S i).toSubmodule)
  have hj : (σ z).comp j = j := by
    refine DirectSum.linearMap_ext ℂ fun i => LinearMap.ext fun x => ?_
    change σ z (j (DirectSum.lof ℂ _ _ i x)) = j (DirectSum.lof ℂ _ _ i x)
    simp only [j, DirectSum.coeLinearMap_lof]
    exact congrArg Subtype.val (LinearMap.congr_fun (he i) x)
  apply hz
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := hbij.surjective x
  exact LinearMap.congr_fun hj y

/-- An actual conjugation sending a nontrivial central action to its
inverse forces two disjoint subspaces of the nonlinear degree. -/
theorem three_extraspecial_inversion_degree_lower_bound {r : ℕ}
    (hP : CFSG.IsExtraspecialPGroup 3 P) (hCard : Nat.card P = 3^(1+2*r))
    (R : Representation ℂ G V) (f : P →* G) (z : Subgroup.center P)
    (hz : R (f z.val) ≠ 1) {g : G}
    (hg : g * f z.val * g⁻¹ = (f z.val)⁻¹) :
    2*3^r ≤ finrank ℂ V := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let σ := R.comp f
  obtain ⟨S,hSir,hSz⟩ := exists_irreducible_subrepresentation_nontrivial_at σ z.val hz
  have hdim := extraspecial_irreducible_degree_of_nontrivial_center hP hCard
    S.toRepresentation hSir hSz
  let χ := (centralLinearChar (character_mem_Irr_of_isIrreducible S.toRepresentation hSir)
    (Z := Subgroup.center P) le_rfl).toHomUnits
  have hscalar (u : Subgroup.center P) : S.toRepresentation u.val = (χ u : ℂ) • 1 :=
    CFSG.FeitThompson.Representation.apply_eq_smul_one_of_mem_center S.toRepresentation u.property
  have hχ : (χ z : ℂ) ≠ 1 := by
    intro he
    apply hSz
    rw [hscalar,he,one_smul]
  have hz3 : z^3=1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    simpa only [hP.2.2.2] using orderOf_dvd_natCard z
  have hχ3 : (χ z)^3=1 := by rw [← map_pow,hz3,map_one]
  have hχne : (χ z : ℂ) ≠ (↑(χ z)⁻¹ : ℂ) := by
    intro h
    have he : χ z=(χ z)⁻¹ := Units.ext h
    have h2 : (χ z)^2=1 := by
      rw [pow_two]
      exact (congrArg (· * χ z) he).trans (inv_mul_cancel _)
    have he' := pow_gcd_eq_one.mpr ⟨h2,hχ3⟩
    apply hχ
    simpa only [show Nat.gcd 2 3 = 1 by decide, pow_one, Units.val_one] using
      congrArg Units.val he'
  have hact (u : Subgroup.center P) {v : V} (hv : v ∈ S.toSubmodule) :
      R (f u.val) v = (χ u : ℂ) • v := by
    have he := LinearMap.congr_fun (hscalar u) (⟨v,hv⟩ : S.toSubmodule)
    exact congrArg Subtype.val he
  have hinv {v : V} (hv : v ∈ S.toSubmodule) :
      R (f z.val)⁻¹ v = (↑(χ z)⁻¹ : ℂ) • v := by
    simpa only [Subgroup.coe_inv,map_inv] using hact z⁻¹ hv
  have hcomm : f z.val * g = g * (f z.val)⁻¹ := by
    have he := congrArg Inv.inv hg
    have he' : g * (f z.val)⁻¹ * g⁻¹ = f z.val := by
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using he
    exact (mul_inv_eq_iff_eq_mul.mp he').symm
  let U := R g
  have hU : Function.Injective U := by
    apply (show Function.LeftInverse (R g⁻¹) U from ?_).injective
    intro x
    change R g⁻¹ (R g x) = x
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  let S' := S.toSubmodule.map U
  have hact' {v : V} (hv : v ∈ S') :
      R (f z.val) v = (↑(χ z)⁻¹ : ℂ) • v := by
    obtain ⟨w,hw,rfl⟩ := hv
    change R (f z.val) (R g w) = _
    rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply,
      hinv hw, map_smul]
  have hdis : S.toSubmodule ⊓ S' = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have h1 := hact z hv.1
    have h2 := hact' hv.2
    have hz0 : ((χ z : ℂ)-(↑(χ z)⁻¹ : ℂ)) • v = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    have hv0 : v=0 := (smul_eq_zero.mp hz0).resolve_left (sub_ne_zero.mpr hχne)
    simp [hv0]
  have hdim' : finrank ℂ S' = 3^r :=
    (Submodule.equivMapOfInjective U hU S.toSubmodule).finrank_eq.symm.trans hdim
  have hs := Submodule.finrank_sup_add_finrank_inf_eq S.toSubmodule S'
  rw [hdis,finrank_bot,add_zero,hdim,hdim'] at hs
  have hle := Submodule.finrank_le (S.toSubmodule ⊔ S')
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
