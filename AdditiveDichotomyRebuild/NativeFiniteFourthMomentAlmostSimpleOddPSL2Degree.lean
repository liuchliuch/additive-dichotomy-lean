import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSL2Orders
import CFSG.LieType.Steinberg.CentralExt.SL2CentrallyClosed
import CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
import CFSG.RankThree.PartOne.KC.CommonEigenbasis

/-! The upper unipotent eigenspaces of an actual projective rank-one
linear socle yield the odd-field cross-characteristic degree bound. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.RankThree.PartTwo.KFacts KS116Proof LandazuriSeitzProof
open NativeResidualAlmostSimple NativePrimitiveNormalRestrictionPreimage
open NativeResidualTensorFactors Representation Module
open scoped MatrixGroups

noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

section WeightOrbit

variable {F V : Type} [Field F] [Finite F]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Finite F] in
private theorem torus_mul_upper (x : Fˣ) (b : F) :
    hh x * uu b = uu ((x : F) ^ 2 * b) * hh x := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_hh, coe_uu, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  field_simp [x.ne_zero]

/-- A nontrivial upper root action yields at least one independent
weight vector per square in the multiplicative field group. -/
theorem degree_lower_sl_two_of_nontrivial_root {p : ℕ} [Fact p.Prime] [CharP F p]
    (hOdd : Odd (Nat.card F)) (σ : SL(2, F) →* Module.End ℂ V)
    (hn : σ (uu (1 : F)) ≠ 1) :
    Nat.card F - 1 ≤ 2 * Module.finrank ℂ V := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero
  have hpowRoot (a : F) (b : ℕ) : (uu a) ^ b = uu (b • a) := by
    induction b with
    | zero => simp [uu_zero]
    | succ b ih => rw [pow_succ, ih, succ_nsmul, uu_add, uu_mul_comm]
  have hpow (a : F) : σ (uu a) ^ p = 1 := by
    rw [← map_pow, hpowRoot, nsmul_eq_mul, CharP.cast_eq_zero F p, zero_mul, uu_zero, map_one]
  obtain ⟨B, α, hB⟩ := CFSG.RankThree.PartOne.exists_basis_common_eigenvectors_of_pow_eq_one
    hζ (fun a : F => σ (uu a)) (commute_sigma_uu σ) hpow
  obtain ⟨j, hj⟩ : ∃ j, α 1 j ≠ 1 := by
    by_contra! hj
    apply hn
    apply B.ext
    intro i
    rw [hB 1 i, hj i, one_smul]
    rfl
  let χ : F → ℂ := fun a => α a j
  let v := B j
  have hv0 : v ≠ 0 := B.ne_zero j
  have hv : ∀ a, σ (uu a) v = χ a • v := fun a => hB a j
  have hmul := eigen_add hv0 hv
  have hχ0 := eigen_zero hv0 hv
  have hχ (x : F) : χ x ≠ 0 := by
    intro h
    have e := hmul x (-x)
    rw [add_neg_cancel, hχ0, h, zero_mul] at e
    exact one_ne_zero e
  let S : Subgroup Fˣ := (powMonoidHom (α := Fˣ) 2).range
  have hweights :
      ∀ μ : S, ∃ w : V, w ≠ 0 ∧ ∀ b : F, σ (uu b) w = χ ((μ.val : F) * b) • w := by
    intro μ
    obtain ⟨x, hx⟩ := μ.property
    have hx' : (x : F) ^ 2 = (μ.val : F) := congrArg Units.val hx
    let T := hh x⁻¹
    refine ⟨σ T v, sigma_apply_ne_zero σ T hv0, fun b => ?_⟩
    have hb : hh x⁻¹ * uu ((μ.val : F) * b) = uu b * hh x⁻¹ := by
      have he := torus_mul_upper x⁻¹ ((μ.val : F) * b)
      have hb' : ((x⁻¹ : Fˣ) : F) ^ 2 * ((μ.val : F) * b) = b := by
        rw [← hx', Units.val_inv_eq_inv_val, inv_pow, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ x.ne_zero), one_mul]
      rwa [hb'] at he
    have hσ := congrArg σ hb.symm
    rw [map_mul, map_mul] at hσ
    change (σ (uu b) * σ T) v = _
    rw [hσ, Module.End.mul_apply, hv, map_smul]
  choose w hw0 hw using hweights
  have hχinj : Function.Injective (fun μ : S => fun b : F => χ ((μ.val : F) * b)) := by
    intro μ ν h
    by_contra hn
    have hne : (μ.val : F) - (ν.val : F) ≠ 0 :=
      sub_ne_zero.mpr fun e => hn (Subtype.ext (Units.ext e))
    let b := ((μ.val : F) - (ν.val : F))⁻¹
    have he : (μ.val : F) * b = (ν.val : F) * b + 1 := by
      rw [← sub_eq_iff_eq_add', ← sub_mul]
      exact mul_inv_cancel₀ hne
    have hc := congrFun h b
    change χ ((μ.val : F) * b) = χ ((ν.val : F) * b) at hc
    rw [he, hmul] at hc
    apply hj
    exact mul_left_cancel₀ (hχ _) (hc.trans (mul_one _).symm)
  have hlin := linearIndependent_of_eigen (fun a : F => σ (uu a))
    (commute_sigma_uu σ) _ hχinj w hw hw0
  have hrank := natCard_le_finrank hlin
  have hEven : Even (Nat.card F - 1) := Nat.Odd.sub_odd hOdd odd_one
  have hS : Nat.card S = (Nat.card F - 1) / 2 := by
    change Nat.card ((powMonoidHom (α := Fˣ) 2).range : Type) = _
    rw [IsCyclic.card_powMonoidHom_range, Nat.card_units, Nat.gcd_comm,
      Nat.gcd_eq_left (even_iff_two_dvd.mp hEven)]
  rw [hS] at hrank
  have hdiv := Nat.div_mul_cancel (even_iff_two_dvd.mp hEven)
  omega

end WeightOrbit

section Lift

variable {F : Type} [Field F] [Finite F]

/-- Pull back the literal scalar quotient along the actual central
extension. CFSG's central-section theorem is used on this pullback. -/
private theorem exists_sl_two_lift_to_central_preimage
    (hF : 5 ≤ Nat.card F) (hF9 : Nat.card F ≠ 9)
    {E : Type*} [Group E] (f : E →* LinearFlag.projectiveSL 2 F)
    (hf : Function.Surjective f) (hc : f.ker ≤ Subgroup.center E) :
    ∃ b : SL(2, F) →* E, f.comp b = LinearFlag.proj 2 F := by
  let S := SL(2, F)
  let q := LinearFlag.proj 2 F
  let D := (q.comp (MonoidHom.fst S E)).eqLocus (f.comp (MonoidHom.snd S E))
  let π : D →* S := (MonoidHom.fst S E).comp D.subtype
  have hπ : Function.Surjective π := by
    intro s
    obtain ⟨e, he⟩ := hf (q s)
    exact ⟨⟨(s, e), he.symm⟩, rfl⟩
  have hπc : π.ker ≤ Subgroup.center D := by
    rintro ⟨⟨s, e⟩, h⟩ hker
    change q s = f e at h
    change s = 1 at hker
    subst s
    have he : e ∈ f.ker := MonoidHom.mem_ker.mpr (by simpa using h.symm)
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply Subtype.ext
    apply Prod.ext
    · change x.val.1 * 1 = 1 * x.val.1
      simp
    · exact Subgroup.mem_center_iff.mp (hc he) x.val.2
  obtain ⟨σ, hσ⟩ := CFSG.LieType.Steinberg.CentralExt.SL2Closed.sl2_exists_section_of_central
    hF hF9 hπ hπc
  refine ⟨(MonoidHom.snd S E).comp (D.subtype.comp σ), MonoidHom.ext fun s => ?_⟩
  have h : q (π (σ s)) = f (σ s).val.2 := (σ s).property
  rw [hσ] at h
  exact h.symm

omit [Finite F] in
private theorem upper_root_projective_ne_one :
    LinearFlag.proj 2 F (uu (1 : F)) ≠ 1 := by
  intro h
  change QuotientGroup.mk' (LinearFlag.scalars 2 F) (uu (1 : F)) = 1 at h
  obtain ⟨c, _, hc⟩ := (QuotientGroup.eq_one_iff _).mp h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) F => A 0 1) hc
  simp [uu, Matrix.scalar_apply] at he

end Lift

section Actual

variable {G : Type*} {ι : Type} [Group G] [Fintype ι] [DecidableEq ι]

/-- The odd-field degree bound holds on the original finite unitary
representation, outside the small central-cover exceptions. -/
theorem degree_lower_psl_two_odd (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hρ : Function.Injective ρ) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {p s : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hq : 5 ≤ p ^ s) (hq₉ : p ^ s ≠ 9)
    (hK : LieModel K .PSL 2 p s) :
    p ^ s - 1 ≤ 2 * Fintype.card ι := by
  obtain ⟨F, _, _, hF, ⟨e₀⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel hK
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype F := Fintype.ofFinite F
  have : CharP F p := charP_of_card_eq_prime_pow (by rwa [← Nat.card_eq_fintype_card])
  have hOdd : Odd (Nat.card F) := hF.symm ▸ (hp.odd_of_ne_two hp₂).pow
  let E := e.trans e₀
  let π := preimageProjection A.simpleSubgroup
  let f := E.toMonoidHom.comp π
  have hf : Function.Surjective f := E.surjective.comp (preimageProjection_surjective _)
  have hker : f.ker = π.ker := by
    ext x
    exact E.map_eq_one_iff
  have hc : f.ker ≤ Subgroup.center (fullPreimage A.simpleSubgroup) := by
    rw [hker]
    exact preimageProjection_ker_central _
  obtain ⟨b, hb⟩ := exists_sl_two_lift_to_central_preimage (hF.symm ▸ hq) (hF.symm ▸ hq₉) f hf hc
  let σ := (MultiplicityBellForms.representation ρ).comp
    ((fullPreimage A.simpleSubgroup).subtype.comp b)
  have hσ : σ (uu (1 : F)) ≠ 1 := by
    intro hσ
    have hu : ρ (b (uu (1 : F))).val = ρ 1 := by
      apply Subtype.ext
      apply Matrix.toLin'.injective
      change σ (uu (1 : F)) = (MultiplicityBellForms.representation ρ) 1
      rw [hσ, map_one]
    have hz : b (uu (1 : F)) = 1 := Subtype.ext (hρ hu)
    apply upper_root_projective_ne_one (F := F)
    have hs := DFunLike.congr_fun hb (uu (1 : F))
    change f (b (uu (1 : F))) = LinearFlag.proj 2 F (uu (1 : F)) at hs
    rw [hz, map_one] at hs
    exact hs.symm
  have h := degree_lower_sl_two_of_nontrivial_root (p := p) hOdd σ hσ
  simpa only [hF, Module.finrank_fintype_fun_eq_card] using h

end Actual

end

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
