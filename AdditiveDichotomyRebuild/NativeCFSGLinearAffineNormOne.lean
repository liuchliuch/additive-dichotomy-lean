import CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
import CFSG.LocalAnalysis.ComponentInitial.LinearFlagOrder
import CFSG.LieType.Steinberg.CentralExt.SLMilnor
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleBinaryLinear
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentBinaryLinearDyadicForm
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.LinearAlgebra.Transvection.Basic

/-! The norm-one scalar dilations over a finite field extension give
a cross-characteristic degree bound for the actual linear cover. -/
namespace AdditiveDichotomyRebuild.NativeCFSGLinearAffineWeights

open Module CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof

variable {F G K V : Type} [Field F] [Finite F] [CharP F 2] [Group G]
  [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem affine_finrank_lower_of_scalar_subgroup (hK : (2 : K) ≠ 0)
    (u : Multiplicative F →* G) (D : Subgroup Fˣ) (h : D → G)
    (hconj : ∀ (r : D) (a : F),
      u (Multiplicative.ofAdd a) * h r = h r * u (Multiplicative.ofAdd ((r.val : F) * a)))
    (σ : G →* Module.End K V) (hu : σ (u (Multiplicative.ofAdd 1)) ≠ 1) :
    Nat.card D ≤ finrank K V := by
  classical
  let A : F → Module.End K V := fun a => σ (u (Multiplicative.ofAdd a))
  have hadd (a b : F) : A (a+b) = A a * A b := by
    change (σ.comp u) (Multiplicative.ofAdd a * Multiplicative.ofAdd b) = _
    exact (σ.comp u).map_mul _ _
  have hzero : A 0 = 1 := (σ.comp u).map_one
  have hsq (a : F) : A a * A a = 1 := by rw [← hadd, CharTwo.add_self_eq_zero, hzero]
  have hcomm (a b : F) : Commute (A a) (A b) := by
    show A a * A b = A b * A a
    rw [← hadd, ← hadd, add_comm]
  let X := LinearMap.ker (A 1 + 1)
  obtain ⟨v₁,hv₁⟩ : ∃ v, A 1 v ≠ v := by
    by_contra! hh
    exact hu (LinearMap.ext hh)
  have hfix (a : F) (v : V) : A a (A a v) = v := by
    rw [← Module.End.mul_apply, hsq, Module.End.one_apply]
  have hinv : ∀ a v, v ∈ X → A a v ∈ X := by
    intro a v hv
    change (A 1 + 1) (A a v) = 0
    change (A 1 + 1) v = 0 at hv
    calc
      (A 1 + 1) (A a v) = A a ((A 1 + 1) v) := by
        simp only [LinearMap.add_apply, Module.End.one_apply, map_add]
        rw [← Module.End.mul_apply, (hcomm 1 a).eq, Module.End.mul_apply]
      _ = 0 := by rw [hv, map_zero]
  have hne : v₁ - A 1 v₁ ≠ 0 := sub_ne_zero.mpr hv₁.symm
  have hmem : v₁ - A 1 v₁ ∈ X := by
    change (A 1 + 1) (v₁ - A 1 v₁) = 0
    simp only [LinearMap.add_apply, Module.End.one_apply, map_sub, hfix]
    abel
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨v,hvX,hv₀,χ,hχ⟩ := exists_common_eigenvector A hcomm hsq X hinv hmem hne Finset.univ
  have hv (a : F) : A a v = χ a • v := hχ a (Finset.mem_univ _)
  have hχ₀ : χ 0 = 1 := smul_left_injective K hv₀ (by
    change χ 0 • v = (1 : K) • v
    rw [← hv, hzero, one_smul, Module.End.one_apply])
  have hχ₁ : χ 1 = -1 := smul_left_injective K hv₀ (by
    change χ 1 • v = (-1 : K) • v
    change A 1 v + v = 0 at hvX
    rw [← hv, neg_one_smul]
    exact eq_neg_of_add_eq_zero_left hvX)
  have hχadd (a b : F) : χ (a+b) = χ a * χ b := smul_left_injective K hv₀ (by
    change χ (a+b) • v = (χ a * χ b) • v
    rw [← hv, hadd, Module.End.mul_apply, hv, map_smul, hv, smul_smul, mul_comm])
  have hχsq (a : F) : χ a * χ a = 1 := by rw [← hχadd, CharTwo.add_self_eq_zero, hχ₀]
  let w : D → V := fun r => σ (h r) v
  have hw (r : D) : w r ≠ 0 := by
    intro hh
    have hcheck : σ (h r)⁻¹ (w r) = v := by
      rw [show w r = σ (h r) v by rfl, ← Module.End.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, Module.End.one_apply]
    exact hv₀ (by simpa only [hh,map_zero] using hcheck.symm)
  have hweight (r : D) (a : F) : A a (w r) = χ ((r.val : F)*a) • w r := by
    change σ (u (Multiplicative.ofAdd a)) (σ (h r) v) = _
    rw [← Module.End.mul_apply, ← map_mul, hconj, map_mul, Module.End.mul_apply]
    change σ (h r) (A ((r.val : F)*a) v) = _
    rw [hv, map_smul]
  have hInjective : Function.Injective (fun r : D => fun a : F => χ ((r.val : F)*a)) :=
    (injective_mul_char hK hχadd hχsq hχ₁).comp (fun _ _ h => Subtype.ext h)
  exact natCard_le_finrank (linearIndependent_of_eigen A hcomm _ hInjective w hweight hw)

section Model

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag

variable {R E : Type} [Field R] [Field E] [Algebra R E] [FiniteDimensional R E]

private noncomputable def normUnits : Eˣ →* Rˣ := Units.map (Algebra.norm R (S := E))

private noncomputable def translation (a : E) : SpecialLinearGroup R (R × E) :=
  let f := LinearMap.fst R R E
  let v : R × E := (0,a)
  have hv : f v = 0 := rfl
  ⟨LinearEquiv.transvection hv, LinearEquiv.transvection.det_eq_one hv⟩

private theorem translation_apply (a : E) (x : R × E) :
    translation (R := R) a x = (x.1, x.2+x.1 • a) := by
  change x + x.1 • ((0 : R),a) = (x.1, x.2+x.1 • a)
  exact Prod.ext (by simp) rfl

private noncomputable def translations : Multiplicative E →* SpecialLinearGroup R (R × E) where
  toFun a := translation a.toAdd
  map_one' := by
    apply SpecialLinearGroup.ext
    intro x
    rw [translation_apply]
    exact Prod.ext rfl (by change x.2 + x.1 • (0 : E) = x.2; simp)
  map_mul' a b := by
    apply SpecialLinearGroup.ext
    intro x
    change translation ((a*b).toAdd) x = translation a.toAdd (translation b.toAdd x)
    rw [translation_apply,translation_apply,translation_apply]
    refine Prod.ext rfl ?_
    change x.2+x.1 • (a.toAdd+b.toAdd) = x.2+x.1 • b.toAdd+x.1 • a.toAdd
    rw [smul_add]
    abel

private noncomputable def normOneDilation (r : (normUnits (R := R) (E := E)).ker) :
    SpecialLinearGroup R (R × E) := by
  refine ⟨(LinearEquiv.refl R R).prodCongr (Units.mulLeftLinearEquiv R E (r.val⁻¹)), ?_⟩
  apply Units.ext
  rw [LinearEquiv.coe_det, LinearEquiv.coe_prodCongr, LinearMap.det_prodMap,
    LinearEquiv.refl_toLinearMap, LinearMap.det_id, one_mul, Units.val_one]
  change Algebra.norm R (↑r.val⁻¹ : E) = 1
  have h : normUnits (R := R) (E := E) r.val⁻¹ = 1 := by
    rw [map_inv, show normUnits (R := R) (E := E) r.val = 1 from r.property, inv_one]
  exact congrArg Units.val h

private theorem normOneDilation_apply (r : (normUnits (R := R) (E := E)).ker) (x : R × E) :
    normOneDilation r x = (x.1, (↑r.val⁻¹ : E)*x.2) := rfl

private theorem translations_mul_normOneDilation (r : (normUnits (R := R) (E := E)).ker) (a : E) :
    translations (Multiplicative.ofAdd a) * normOneDilation r =
      normOneDilation r * translations (Multiplicative.ofAdd ((r.val : E)*a)) := by
  apply SpecialLinearGroup.ext
  intro x
  change translation a (normOneDilation r x) = normOneDilation r (translation ((r.val : E)*a) x)
  simp only [translation_apply, normOneDilation_apply]
  refine Prod.ext rfl ?_
  change (↑r.val⁻¹ : E)*x.2+x.1 • a = (↑r.val⁻¹ : E)*(x.2+x.1 • ((r.val : E)*a))
  rw [mul_add, Algebra.smul_def, Algebra.smul_def]
  congr 1
  calc
    algebraMap R E x.1 * a = ((↑r.val⁻¹ : E)*(r.val : E))*(algebraMap R E x.1*a) := by
      rw [Units.inv_mul,one_mul]
    _ = _ := by ring

private theorem translation_one_ne_one : translation (R := R) (1 : E) ≠ 1 := by
  intro h
  have he := congrArg (fun g : SpecialLinearGroup R (R × E) => (g (1,0)).2) h
  simp only [translation_apply,one_smul,zero_add] at he
  exact one_ne_zero (show (1 : E) = 0 from he)

private theorem normOne_card_lower [Finite R] [Finite E] {n : ℕ} (hn : 0 < n)
    (hE : Nat.card E = (Nat.card R)^n) :
    (Nat.card R)^(n-1) ≤ Nat.card (normUnits (R := R) (E := E)).ker := by
  have h := Subgroup.card_ker_mul_card_of_surjective
    (f := normUnits (R := R) (E := E)) (FiniteField.unitsMap_norm_surjective R E)
  rw [Nat.card_units,Nat.card_units,hE] at h
  have hq : 1 < Nat.card R := Finite.one_lt_card
  have hqPos : 0 < Nat.card R-1 := by omega
  apply Nat.le_of_mul_le_mul_right (c := Nat.card R-1) _ hqPos
  rw [h, Nat.mul_sub_one, ← pow_succ, Nat.sub_add_cancel hn]
  exact Nat.sub_le_sub_left (Nat.one_le_pow _ _ (by omega)) _

/-- The norm-one translations on the literal central cover give the
degree lower bound needed to exclude the general even-field model. -/
theorem even_special_linear_finrank_lower_of_scalar_kernel
    {R : Type} [Field R] [Finite R] [CharP R 2] {n f : ℕ} (hn : 0 < n) (hf : 1 ≤ f)
    (hR : Nat.card R = 2^f) (hK : (2 : K) ≠ 0)
    (σ : Matrix.SpecialLinearGroup (Fin (n+1)) R →* Module.End K V)
    (hker : ∀ x, σ x = 1 → x ∈ scalars (n+1) R) :
    (Nat.card R)^(n-1) ≤ finrank K V := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : NeZero n := ⟨hn.ne'⟩
  let F := FiniteField.Extension R 2 n
  let : CharP F 2 := charP_of_injective_algebraMap (algebraMap R F).injective 2
  have hd : finrank R (R × F) = n+1 := by
    rw [Module.finrank_prod, Module.finrank_self, FiniteField.finrank_extension, Nat.add_comm]
  let b := Module.finBasisOfFinrankEq R (R × F) hd
  let e := (Matrix.SpecialLinearGroup.toLin_equiv b).symm
  let u := e.toMonoidHom.comp (translations (R := R) (E := F))
  let D := (normUnits (R := R) (E := F)).ker
  let χ (r : D) := e (normOneDilation r)
  have hconj (r : D) (a : F) :
      u (Multiplicative.ofAdd a)*χ r = χ r*u (Multiplicative.ofAdd ((r.val : F)*a)) := by
    exact (map_mul e _ _).symm.trans
      ((congrArg e (translations_mul_normOneDilation r a)).trans (map_mul e _ _))
  let t := u (Multiplicative.ofAdd (1 : F))
  have ht : t ≠ 1 := by
    intro h
    exact translation_one_ne_one (e.injective (h.trans e.map_one.symm))
  have ht2 : orderOf t = 2 := by
    apply orderOf_eq_prime _ ht
    change (u (Multiplicative.ofAdd (1 : F)))^2 = 1
    rw [← map_pow, pow_two]
    change u (Multiplicative.ofAdd ((1 : F)+1)) = 1
    rw [CharTwo.add_self_eq_zero]
    exact u.map_one
  have hu : σ t ≠ 1 := by
    intro h
    have hs := (scalars (n+1) R).orderOf_dvd_natCard (hker _ h)
    rw [ht2] at hs
    have hbad := hs.trans (card_scalars_dvd (K := R) (by omega : 1 ≤ n+1))
    rw [hR] at hbad
    have hdiv := Nat.dvd_sub (dvd_pow_self 2 (by omega : f ≠ 0)) hbad
    rw [Nat.sub_sub_self Nat.one_le_two_pow] at hdiv
    exact Nat.prime_two.not_dvd_one hdiv
  exact (normOne_card_lower (R := R) (E := F) hn (FiniteField.natCard_extension R 2 n)).trans
    (affine_finrank_lower_of_scalar_subgroup hK u D χ hconj σ hu)

end Model

end AdditiveDichotomyRebuild.NativeCFSGLinearAffineWeights

namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open CFSG.Timmesfeld CFSG.Timmesfeld.Bang NativePauliTransitiveCore
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativePrimitiveNormalRestrictionPreimage
open NativeResidualTensorFactors NativeCFSGLinearAffineWeights
open scoped BigOperators MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Pull back the scalar quotient so that the section theorem applies
to the actual preimage of the projective normal subgroup. -/
private theorem exists_sl_lift_to_central_preimage
    {F : Type} {E : Type*} [Field F] [Finite F] [Group E] {k : ℕ} (hk : 4 ≤ k)
    (f : E →* projectiveSL (k+1) F) (hf : Function.Surjective f)
    (hc : f.ker ≤ Subgroup.center E) :
    ∃ b : SL(k+1,F) →* E, f.comp b = proj (k+1) F := by
  let S := SL(k+1,F)
  let q := proj (k+1) F
  let D := (q.comp (MonoidHom.fst S E)).eqLocus (f.comp (MonoidHom.snd S E))
  let π : D →* S := (MonoidHom.fst S E).comp D.subtype
  have hπ : Function.Surjective π := by
    intro s
    obtain ⟨e, he⟩ := hf (q s)
    exact ⟨⟨(s,e),he.symm⟩,rfl⟩
  have hπc : π.ker ≤ Subgroup.center D := by
    rintro ⟨⟨s,e⟩,h⟩ hker
    change q s = f e at h
    change s = 1 at hker
    subst s
    have he : e ∈ f.ker := MonoidHom.mem_ker.mpr (by simpa using h.symm)
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply Subtype.ext
    apply Prod.ext
    · change x.val.1*1 = 1*x.val.1
      simp
    · exact Subgroup.mem_center_iff.mp (hc he) x.val.2
  obtain ⟨s,hs⟩ := CFSG.LieType.Steinberg.CentralExt.SLClosed.sl_exists_section_of_four_le hk hπ hπc
  refine ⟨(MonoidHom.snd S E).comp (D.subtype.comp s), MonoidHom.ext fun a => ?_⟩
  have h : q (π (s a)) = f (s a).val.2 := (s a).property
  rw [hs] at h
  exact h.symm

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]

/-- The effective degree bound for any even field in rank at least four. -/
theorem degree_lower_even_linear_norm_one (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hρ : Function.Injective ρ) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m f : ℕ} (hm : 5 ≤ m) (hf : 1 ≤ f) (hModel : LieModel A.simpleSubgroup .PSL m 2 f) :
    2^(f*(m-2)) ≤ Fintype.card ι := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  obtain ⟨F,_,_,hF,⟨e⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel hModel
  let : Fintype F := Fintype.ofFinite F
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : CharP F 2 := charP_of_card_eq_prime_pow (f := f) (by rw [← Nat.card_eq_fintype_card,hF])
  let p := preimageProjection A.simpleSubgroup
  let π := e.toMonoidHom.comp p
  have hπ : Function.Surjective π := e.surjective.comp (preimageProjection_surjective _)
  have hker : π.ker = p.ker := by
    ext x
    exact e.map_eq_one_iff
  have hc : π.ker ≤ Subgroup.center (fullPreimage A.simpleSubgroup) := by
    rw [hker]
    exact preimageProjection_ker_central _
  obtain ⟨b,hb⟩ := exists_sl_lift_to_central_preimage (by omega) π hπ hc
  let φ := (MultiplicityBellForms.representation ρ).comp (fullPreimage A.simpleSubgroup).subtype
  have hφ : Function.Injective φ := by
    intro x y h
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective h
  let σ := φ.comp b
  have hσ : ∀ x, σ x = 1 → x ∈ scalars (k+1) F := by
    intro x hx
    have hbx : b x = 1 := hφ (hx.trans φ.map_one.symm)
    have hh : π (b x) = proj (k+1) F x := congrArg (fun p => p x) hb
    rw [hbx,map_one] at hh
    exact (QuotientGroup.eq_one_iff x).mp hh.symm
  have hlo := even_special_linear_finrank_lower_of_scalar_kernel (by omega : 0 < k) hf hF
    (by norm_num : (2:ℂ) ≠ 0) σ hσ
  rw [hF,← pow_mul,Module.finrank_fintype_fun_eq_card] at hlo
  simpa only [show k+1-2 = k-1 by omega] using hlo

/-- Any large primitive prime in the almost-simple group bounds the
field exponent times the linear degree below. -/
theorem primitive_even_linear_socle_rank {Q : Type} [Group Q] [Finite Q]
    (B : AlmostSimpleData Q) {m f j r : ℕ} (hm : 3 ≤ m) (hf : 1 ≤ f) (hj : 0 < j)
    (h : LieModel B.simpleSubgroup .PSL m 2 f)
    (hr : IsPrimitivePrimeDivisor r j) (hrQ : r ∣ Nat.card Q) : j ≤ f*m := by
  let S := B.simpleSubgroup
  let q := (2:ℕ)^f
  let D := Nat.gcd m (q-1)
  let T := ∏ i ∈ Finset.Icc 2 m, (q^i-1)
  obtain ⟨hcard,_,_,_,hout⟩ := linear_model_outer_two_part_bound S m 2 f
    (h.statedClassicalModel_of_ne_zero (by omega))
  have hOut := (index_dvd_card_outer B).trans (hout hm)
  have htwo := hr.ne_two hj
  let : Fact r.Prime := ⟨hr.prime⟩
  have hrLarge : j < r := by
    have hD := ZMod.orderOf_dvd_card_sub_one (two_ne_zero_zmod htwo)
    rw [primitive_binary_order hj hr] at hD
    have hle := Nat.le_of_dvd (by have := hr.prime.two_le; omega : 0 < r-1) hD
    omega
  rw [← S.card_mul_index] at hrQ
  rcases hr.prime.dvd_mul.mp hrQ with hrS | hrI
  · have hDT : D ∣ T := by
      have hDq : D ∣ q-1 := Nat.gcd_dvd_right _ _
      have ho : q-1 ∣ q^2-1 := by
        simpa only [pow_one] using Nat.pow_sub_one_dvd_pow_sub_one q (show 1 ∣ (2:ℕ) by decide)
      exact (hDq.trans ho).trans (Finset.dvd_prod_of_mem (fun i => q^i-1)
        (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩))
    have hcardD : Nat.card S * D = q^(m*(m-1)/2)*T := by
      change Nat.card S = q^(m*(m-1)/2)*T/D at hcard
      rw [hcard,Nat.div_mul_cancel (dvd_mul_of_dvd_right hDT _)]
    have hrA : r ∣ q^(m*(m-1)/2)*T := hcardD ▸ dvd_mul_of_dvd_left hrS D
    have hrT := (hr.prime.dvd_mul.mp hrA).resolve_left fun hb =>
      htwo ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
        (hr.prime.dvd_of_dvd_pow (hr.prime.dvd_of_dvd_pow hb)))
    obtain ⟨i,hi,hri⟩ := (hr.prime.prime.dvd_finsetProd_iff _).mp hrT
    have hi' := Finset.mem_Icc.mp hi
    have he := (hr.dvd_sub_one_iff hj (f*i)).mp (by simpa only [q,pow_mul] using hri)
    exact (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) he).trans (Nat.mul_le_mul_left f hi'.2)
  · have hrO : r ∣ 2*f*D := hrI.trans hOut
    rcases hr.prime.dvd_mul.mp hrO with hrf | hrd
    · have hf' := (hr.prime.dvd_mul.mp hrf).resolve_left fun h2 =>
        htwo ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp h2)
      have hle := Nat.le_of_dvd (by omega : 0 < f) hf'
      exact (show j ≤ f by omega).trans (by simpa using Nat.mul_le_mul_left f (show 1 ≤ m by omega))
    · have hle := Nat.le_of_dvd (by omega : 0 < m) (hrd.trans (Nat.gcd_dvd_left m (q-1)))
      exact (show j ≤ m by omega).trans (by simpa using Nat.mul_le_mul_right m hf)

variable [Fintype G]

/-- The original moment-two degree in a large binary power excludes
all even-field PSL models of natural degree at least five. -/
theorem no_even_linear_socle_of_dyadic_moment_two_large_rank
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (B : AlmostSimpleData (G ⧸ Subgroup.center G)) {m f j : ℕ}
    (hm : 5 ≤ m) (hj : 4 ≤ j) (hDim : Fintype.card ι = 2^j)
    (hModel : LieModel B.simpleSubgroup .PSL m 2 f) : False := by
  have hf : 1 ≤ f := hModel.admissible.2.1
  have hDim2 : 2 ≤ Fintype.card ι := by rw [hDim]; exact Nat.one_lt_two_pow (by omega)
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*j) (by omega) (by omega)
  have hrd : r ∣ Fintype.card ι^2-1 := by
    rw [hDim,← pow_mul,mul_comm j 2]
    exact hr.dvd
  have hQ := degree_sq_sub_one_dvd_projective_order ρ hDim2 hmom
  have hfm := primitive_even_linear_socle_rank B (by omega) hf (by omega) hModel hr (hrd.trans hQ)
  have hlo := degree_lower_even_linear_norm_one ρ hρ B hm hf hModel
  rw [hDim] at hlo
  have hExponent := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hlo
  have hg : f*m+f ≤ 2*(f*(m-2)) := by
    have hh := Nat.mul_le_mul_left f (show m+1 ≤ 2*(m-2) by omega)
    simpa only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm f 2] using hh
  omega

/-- The same norm-one radical bound excludes the even-field linear
models in the form-normalized moment-three case, for either form sign. -/
theorem no_even_linear_socle_of_dyadic_moment_three_large_rank
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (B : Matrix ι ι ℂ) (hB : B ≠ 0)
    (hpres : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {m f j : ℕ}
    (hm : 5 ≤ m) (hj : 7 ≤ j) (hDim : Fintype.card ι = 2^j)
    (hModel : LieModel A.simpleSubgroup .PSL m 2 f) : False := by
  have hf : 1 ≤ f := hModel.admissible.2.1
  obtain ⟨k,hk,r,hr,hrQ⟩ :=
    dyadic_form_moment_three_projective_period ρ B hB hpres hmom (by omega) hDim
  have hfm := primitive_even_linear_socle_rank A (by omega) hf (by omega) hModel hr hrQ
  have hlo := degree_lower_even_linear_norm_one ρ hρ A hm hf hModel
  rw [hDim] at hlo
  have hExp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hlo
  have hRank : 3*(f*m) ≤ 5*(f*(m-2)) := by
    have h := Nat.mul_le_mul_left f (show 3*m ≤ 5*(m-2) by omega)
    simpa only [Nat.mul_left_comm f] using h
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
