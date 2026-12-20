import CFSG.ClassicalGroups.Alternating.PointRadicalCard
import CFSG.LargeExtraspecial.S3Fourteen
import CFSG.RankThree.PartOne.KC.SymplecticFullCentralizerTransvection

/-! The odd-prime symplectic point radical is extraspecial. Its center
consists of the transvections on the fixed line. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.LocalAnalysis.ComponentInitial
open CFSG.ClassicalGroups.Alternating CFSG.RankThree.Classical
open CFSG.RankThree.PartOne.KCSpFull
open LinearMap (BilinForm)
open Module
open scoped commutatorElement
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

section Radical

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {B : BilinForm F V} (hB : B.IsAlt) {v w z : V}

private theorem siegel_commutator (hw : B v w = 0) (hz : B v z = 0) (c d : F) :
    ⁅siegel B hB v w c, siegel B hB v z d⁆ = siegel B hB v 0 (2 * B z w) := by
  have h : siegel B hB v w c * siegel B hB v z d =
      siegel B hB v 0 (2 * B z w) * (siegel B hB v z d * siegel B hB v w c) := by
    have hzw : B v (z + w) = 0 := by simp [hz, hw]
    rw [siegel_mul hB hw hz, siegel_mul hB hz hw, siegel_mul hB (map_zero (B v)) hzw]
    simp only [zero_add, map_zero, add_zero]
    rw [add_comm z w, ← hB.neg_eq z w]
    congr 1
    ring
  calc
    _ = (siegel B hB v w c * siegel B hB v z d) *
          (siegel B hB v z d * siegel B hB v w c)⁻¹ := by
      rw [commutatorElement_def, mul_inv_rev, mul_assoc]
    _ = _ := by rw [h, mul_inv_cancel_right]

private theorem siegel_pow (hw : B v w = 0) (c : F) (n : ℕ) :
    siegel B hB v w c ^ n = siegel B hB v ((n : F) • w) ((n : F) * c) := by
  induction n with
  | zero => simp [siegel_zero]
  | succ n ih =>
    have h := show B v ((n : F) • w) = 0 by simp [hw]
    rw [pow_succ, ih, siegel_mul hB h hw, Nat.cast_succ, add_smul, one_smul, add_mul, one_mul]
    simp [hB.self_eq_zero]

private theorem central_siegel_injective (hBn : B.Nondegenerate) (hv : v ≠ 0) :
    Function.Injective (siegel B hB v 0) := by
  obtain ⟨x, hx⟩ : ∃ x, B x v ≠ 0 := by
    by_contra! hn
    exact hv (hBn.2 v hn)
  intro c d he
  have ha := congrArg (fun g : LinearMap.GeneralLinearGroup F V => (g : V →ₗ[F] V) x) he
  rw [siegel_apply hB (map_zero (B v)), siegel_apply hB (map_zero (B v))] at ha
  simp only [smul_zero, add_zero, map_zero] at ha
  exact mul_right_cancel₀ hx (smul_left_injective F hv (add_left_cancel ha))

private def radicalCenter (c : F) : Subgroup.center (pointRadical B hB v) :=
  ⟨⟨siegel B hB v 0 c, siegel_mem_pointRadical hB (map_zero (B v)) c⟩, by
    rw [Subgroup.mem_center_iff]
    rintro ⟨g, hg⟩
    obtain ⟨w, d, hw, rfl⟩ := mem_pointRadical.mp hg
    apply Subtype.ext
    change siegel B hB v w d * siegel B hB v 0 c =
      siegel B hB v 0 c * siegel B hB v w d
    rw [siegel_mul hB hw (map_zero (B v)), siegel_mul hB (map_zero (B v)) hw]
    simp [add_comm d c]⟩

private theorem radicalCenter_bijective [FiniteDimensional F V] (hBn : B.Nondegenerate)
    (hv : v ≠ 0) (h2 : (2 : F) ≠ 0) :
    Function.Bijective (radicalCenter hB (v := v)) := by
  have hi := central_siegel_injective hB hBn hv
  refine ⟨fun _ _ h => hi (congrArg (fun g => g.val.val) h), ?_⟩
  rintro ⟨⟨g, hg⟩, hgc⟩
  obtain ⟨w, d, hw, rfl⟩ := mem_pointRadical.mp hg
  have hortho : ∀ z, B v z = 0 → B z w = 0 := by
    intro z hz
    have h := Subgroup.mem_center_iff.mp hgc
      (⟨siegel B hB v z 0, siegel_mem_pointRadical hB hz 0⟩ : pointRadical B hB v)
    have hm : siegel B hB v w d * siegel B hB v z 0 =
        siegel B hB v z 0 * siegel B hB v w d := (congrArg Subtype.val h).symm
    have hc := commutatorElement_eq_one_iff_mul_comm.mpr hm
    rw [siegel_commutator hB hw hz, ← siegel_zero hB v] at hc
    exact (mul_eq_zero.mp (hi hc)).resolve_left h2
  have hwspan : w ∈ Submodule.span F {v} := by
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hBn hB.isRefl (Submodule.span F {v})]
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro z hz
    exact hortho z (LinearMap.BilinForm.mem_orthogonal_iff.mp hz v
      (Submodule.mem_span_singleton_self v))
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hwspan
  refine ⟨d + 2 * t, Subtype.ext (Subtype.ext ?_)⟩
  have he := siegel_add_smul_self hB (map_zero (B v)) t d
  rw [zero_add] at he
  exact he.symm

end Radical

/-- The standard odd-prime symplectic group contains its actual
extraspecial point radical with the exact order from the natural space. -/
theorem statedSp_point_radical_center_parameter {F : Type} [Field F] [Finite F]
    {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2) (hF : Nat.card F = p)
    {v : Fin a ⊕ Fin a → F} (hv : v ≠ 0) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P),
      CFSG.IsExtraspecialPGroup p P ∧ Nat.card P = p ^ (1 + 2 * (a - 1)) ∧
        ∃ (f : P →* StatedSp a F) (c : F → Subgroup.center P),
          Function.Injective f ∧ Function.Bijective c ∧
            ∀ t : F, f (c t).val = spTransvection v t := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := finite_field_prime_power_characteristic hp (k := 1) le_rfl (by simpa using hF)
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff F p 2).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  let B := spForm a F
  let hB : B.IsAlt := spForm_isAlt
  let P := pointRadical B hB v
  have hFin : Finite P := Finite.of_injective
    (fun g : P => Matrix.GeneralLinearGroup.toLin.symm g.val)
    (Matrix.GeneralLinearGroup.toLin.symm.injective.comp Subtype.val_injective)
  have hdim : finrank F (Fin a ⊕ Fin a → F) = 2 * a := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
    omega
  have hcard : Nat.card P = p ^ (1 + 2 * (a - 1)) := by
    change Nat.card (pointRadical (spForm a F) hB v) = _
    rw [card_pointRadical hB spForm_nondegenerate hv, hF, hdim]
    congr 1
    omega
  have hZcard : Nat.card (Subgroup.center P) = p :=
    (Nat.card_eq_of_bijective _ (radicalCenter_bijective hB spForm_nondegenerate hv h2)).symm.trans hF
  have hcomm (x y : P) : ⁅x, y⁆ ∈ Subgroup.center P := by
    obtain ⟨w,c,hw,hx⟩ := mem_pointRadical.mp x.property
    obtain ⟨z,d,hz,hy⟩ := mem_pointRadical.mp y.property
    have hxy : ⁅x, y⁆ = (radicalCenter hB (v := v) (2 * B z w)).val := by
      apply Subtype.ext
      change ⁅x.val, y.val⁆ = siegel B hB v 0 (2 * B z w)
      rw [← hx, ← hy, siegel_commutator hB hw hz]
    exact hxy ▸ (radicalCenter hB (v := v) (2 * B z w)).property
  have hpow (x : P) : x ^ p ∈ Subgroup.center P := by
    obtain ⟨w,c,hw,hx⟩ := mem_pointRadical.mp x.property
    have he : x ^ p = 1 := by
      apply Subtype.ext
      change x.val ^ p = 1
      rw [← hx, siegel_pow hB hw c, CharP.cast_eq_zero F p, zero_smul, zero_mul, siegel_zero]
    rw [he]
    exact one_mem _
  have hnc : ∃ x y : P, x * y ≠ y * x := by
    by_contra! h
    have he : Subgroup.center P = ⊤ := eq_top_iff.mpr fun x _ =>
      Subgroup.mem_center_iff.mpr (fun y => h y x)
    rw [he, Subgroup.card_top, hcard] at hZcard
    have hlt : p ^ 1 < p ^ (1 + 2 * (a - 1)) :=
      Nat.pow_lt_pow_right hp.one_lt (by omega)
    rw [hZcard, pow_one] at hlt
    exact (lt_irrefl p) hlt
  have hP := CFSG.LargeExtraspecial.isExtraspecialPGroup_of_card_center
    (IsPGroup.of_card hcard) hZcard hcomm hpow hnc
  have hle : P ≤ (spLin a F).range := by
    rw [range_spLin, ← CFSG.RankThree.PartOne.KCSpIsotypic.bilinIsometryGroup_eq_sesqUnitaryGroup]
    exact pointRadical_le_bilinIsometryGroup hB v
  let e := MonoidHom.ofInjective (f := spLin a F) spLin_injective
  let f := e.symm.toMonoidHom.comp (Subgroup.inclusion hle)
  let c := radicalCenter hB (v := v)
  refine ⟨P, inferInstance, hFin, hP, hcard, f, c,
    e.symm.injective.comp (Subgroup.inclusion_injective hle),
    radicalCenter_bijective hB spForm_nondegenerate hv h2, ?_⟩
  intro t
  apply spLin_injective
  have he : spLin a F (f (c t).val) = siegel B hB v 0 t :=
    congrArg Subtype.val (e.apply_symm_apply (Subgroup.inclusion hle (c t).val))
  rw [he, spLin_spTransvection]
  apply Units.ext
  refine LinearMap.ext fun x => ?_
  rw [siegel_apply hB (map_zero (B v)), symplecticTransvection_apply]
  simp only [smul_zero, map_zero, zero_smul, add_zero, B]

/-- The point radical in every odd finite field, with all central elements
realized as commutators with each fixed noncentral element. -/
theorem statedSp_odd_field_point_radical {F : Type} [Field F] [Finite F]
    {a p f : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : 1 ≤ f) (hF : Nat.card F = p^f) {v : Fin a ⊕ Fin a → F} (hv : v ≠ 0) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P),
      IsPGroup p P ∧ Nat.card P = (p^f)^(1+2*(a-1)) ∧
      Nat.card (Subgroup.center P) = p^f ∧
      (∀ x ∉ Subgroup.center P, ∀ z : Subgroup.center P, ∃ y : P, ⁅y,x⁆ = z.val) ∧
      ∃ (ιP : P →* StatedSp a F) (c : F → Subgroup.center P),
        Function.Injective ιP ∧ Function.Bijective c ∧
        ∀ t : F, ιP (c t).val = spTransvection v t := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := finite_field_prime_power_characteristic hp hf hF
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff F p 2).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  let B := spForm a F
  let hB : B.IsAlt := spForm_isAlt
  let P := pointRadical B hB v
  have hFin : Finite P := Finite.of_injective
    (fun g : P => Matrix.GeneralLinearGroup.toLin.symm g.val)
    (Matrix.GeneralLinearGroup.toLin.symm.injective.comp Subtype.val_injective)
  have hdim : finrank F (Fin a ⊕ Fin a → F) = 2*a := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
    omega
  have hcard : Nat.card P = (p^f)^(1+2*(a-1)) := by
    change Nat.card (pointRadical (spForm a F) hB v) = _
    rw [card_pointRadical hB spForm_nondegenerate hv, hF, hdim]
    congr 1
    omega
  have hP : IsPGroup p P := IsPGroup.of_card (hcard.trans (by rw [pow_mul]))
  have hZcard : Nat.card (Subgroup.center P) = p^f :=
    (Nat.card_eq_of_bijective _ (radicalCenter_bijective hB spForm_nondegenerate hv h2)).symm.trans hF
  have hcomm (x : P) (hx : x ∉ Subgroup.center P) (z₀ : Subgroup.center P) :
      ∃ y : P, ⁅y,x⁆ = z₀.val := by
    obtain ⟨t,rfl⟩ := (radicalCenter_bijective hB spForm_nondegenerate hv h2).surjective z₀
    obtain ⟨w,c,hw,hxw⟩ := mem_pointRadical.mp x.property
    have hnon : ∃ z, B v z = 0 ∧ B z w ≠ 0 := by
      by_contra! h
      have hwspan : w ∈ Submodule.span F {v} := by
        rw [← LinearMap.BilinForm.orthogonal_orthogonal spForm_nondegenerate hB.isRefl
          (Submodule.span F {v})]
        apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
        intro z hz
        exact h z (LinearMap.BilinForm.mem_orthogonal_iff.mp hz v
          (Submodule.mem_span_singleton_self v))
      obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hwspan
      apply hx
      have he : x = (radicalCenter hB (v := v) (c+2*s)).val := by
        apply Subtype.ext
        change x.val = siegel B hB v 0 (c+2*s)
        rw [← hxw]
        have hmove := siegel_add_smul_self hB (map_zero (B v)) s c
        rwa [zero_add] at hmove
      exact he ▸ (radicalCenter hB (v := v) (c+2*s)).property
    obtain ⟨z,hz,hzw⟩ := hnon
    let k := -t / (2 * B z w)
    let z' := k • z
    have hz' : B v z' = 0 := by simp [z',hz]
    have hk : 2 * B z' w = -t := by
      have hzapp : B z' w = k * B z w := by
        change B (k • z) w = _
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hzapp, mul_left_comm]
      change k * (2 * B z w) = -t
      exact div_mul_cancel₀ (-t) (mul_ne_zero h2 hzw)
    let y : P := ⟨siegel B hB v z' 0, siegel_mem_pointRadical hB hz' 0⟩
    refine ⟨y, ?_⟩
    apply Subtype.ext
    change ⁅siegel B hB v z' 0, x.val⁆ = siegel B hB v 0 t
    have hk' : 2 * B w z' = t := by
      rw [← hB.neg_eq z' w, mul_neg, hk, neg_neg]
    rw [← hxw, siegel_commutator hB hz' hw, hk']
  have hle : P ≤ (spLin a F).range := by
    rw [range_spLin, ← CFSG.RankThree.PartOne.KCSpIsotypic.bilinIsometryGroup_eq_sesqUnitaryGroup]
    exact pointRadical_le_bilinIsometryGroup hB v
  let e := MonoidHom.ofInjective (f := spLin a F) spLin_injective
  let ιP := e.symm.toMonoidHom.comp (Subgroup.inclusion hle)
  let c := radicalCenter hB (v := v)
  refine ⟨P, inferInstance, hFin, hP, hcard, hZcard, hcomm, ιP, c,
    e.symm.injective.comp (Subgroup.inclusion_injective hle),
    radicalCenter_bijective hB spForm_nondegenerate hv h2, ?_⟩
  intro t
  apply spLin_injective
  have he : spLin a F (ιP (c t).val) = siegel B hB v 0 t :=
    congrArg Subtype.val (e.apply_symm_apply (Subgroup.inclusion hle (c t).val))
  rw [he, spLin_spTransvection]
  apply Units.ext
  refine LinearMap.ext fun x => ?_
  rw [siegel_apply hB (map_zero (B v)), symplecticTransvection_apply]
  simp only [smul_zero, map_zero, zero_smul, add_zero, B]

/-- An actual odd-prime symplectic line radical in the standard group. -/
theorem statedSp_has_extraspecial_point_radical {F : Type} [Field F] [Finite F]
    {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2) (hF : Nat.card F = p) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P),
      CFSG.IsExtraspecialPGroup p P ∧ Nat.card P = p ^ (1 + 2 * (a - 1)) ∧
        ∃ f : P →* StatedSp a F, Function.Injective f := by
  classical
  let i : Fin a ⊕ Fin a := Sum.inl ⟨0, by omega⟩
  let v : Fin a ⊕ Fin a → F := Pi.single i 1
  have hv : v ≠ 0 := by
    intro h
    have he : v i = (0 : F) := congrFun h i
    exact one_ne_zero (by simpa only [v, Pi.single_eq_same] using he)
  obtain ⟨P, _, _, hP, hPcard, f, -, hf, -, -⟩ :=
    statedSp_point_radical_center_parameter ha hp hp2 hF hv
  exact ⟨P, inferInstance, inferInstance, hP, hPcard, f, hf⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
