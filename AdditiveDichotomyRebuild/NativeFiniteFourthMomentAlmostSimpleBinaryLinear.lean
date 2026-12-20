import AdditiveDichotomyRebuild.NativeCFSGLinearAffineModel
import AdditiveDichotomyRebuild.NativePSLBinaryRectangularWeights
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSL2Orders
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinear
import CFSG.LieType.Steinberg.CentralExt.SLMilnor

/-! The standard binary special linear group has the full affine
weight bound. Apply it to the actual simple socle inside the faithful
original fourth-moment representation. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open CFSG.Timmesfeld CFSG.Timmesfeld.Bang NativePauliTransitiveCore
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativePrimitiveNormalRestrictionPreimage
open NativeResidualTensorFactors NativeCFSGLinearAffineWeights Module
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]

private theorem binary_linear_model {S : Type} [Group S] {m : ℕ}
    (hModel : LieModel S .PSL m 2 1) :
    3 ≤ m ∧ Nonempty (S ≃* Matrix.SpecialLinearGroup (Fin m) (ZMod 2)) := by
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel hModel
  let : Fintype K := Fintype.ofFinite K
  let E : K ≃+* ZMod 2 := FiniteField.ringEquivOfCardEq
    (by rw [← Nat.card_eq_fintype_card, hK, ZMod.card, pow_one])
  have hsc : LinearFlag.scalars m K = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr ?_
    rintro x ⟨c,_,hc⟩
    have h1 : (c:K) = 1 := by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (E c) with hv | hv
      · exact (c.ne_zero (E.injective (hv.trans E.map_zero.symm))).elim
      · exact E.injective (hv.trans E.map_one.symm)
    apply Subtype.ext
    rw [hc,h1,map_one,Matrix.SpecialLinearGroup.coe_one]
  let eZ : Matrix.SpecialLinearGroup (Fin m) K ≃*
      Matrix.SpecialLinearGroup (Fin m) (ZMod 2) :=
    MonoidHom.toMulEquiv (Matrix.SpecialLinearGroup.map E.toRingHom)
      (Matrix.SpecialLinearGroup.map E.symm.toRingHom)
      (by ext g i j; simp [Matrix.SpecialLinearGroup.map_apply_coe])
      (by ext g i j; simp [Matrix.SpecialLinearGroup.map_apply_coe])
  obtain ⟨_,_,hm,hne,-⟩ := hModel.admissible
  have h3 : 3 ≤ m := by
    by_contra! hh
    exact hne (Prod.ext (by omega) rfl)
  exact ⟨h3, ⟨e.trans ((QuotientGroup.quotientMulEquivOfEq hsc).trans
    (QuotientGroup.quotientBot.trans eZ))⟩⟩

private theorem exists_binary_linear_lift
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m : ℕ} (hm : 5 ≤ m) (hModel : LieModel A.simpleSubgroup .PSL m 2 1) :
    ∃ β : Matrix.SpecialLinearGroup (Fin m) (ZMod 2) →* G, Function.Injective β := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  obtain ⟨_,⟨e⟩⟩ := binary_linear_model hModel
  let p := preimageProjection A.simpleSubgroup
  let f := e.toMonoidHom.comp p
  have hf : Function.Surjective f := e.surjective.comp (preimageProjection_surjective _)
  have hker : f.ker = p.ker := by
    ext x
    exact e.map_eq_one_iff
  have hc : f.ker ≤ Subgroup.center (fullPreimage A.simpleSubgroup) := by
    rw [hker]
    exact preimageProjection_ker_central _
  obtain ⟨s,hs⟩ := CFSG.LieType.Steinberg.CentralExt.SLClosed.sl_exists_section_of_four_le (by omega) hf hc
  have his : Function.Injective s := fun x y h => by
    simpa only [hs] using congrArg f h
  exact ⟨(fullPreimage A.simpleSubgroup).subtype.comp s,Subtype.val_injective.comp his⟩

private theorem exists_binary_linear_representation (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hρ : Function.Injective ρ) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m : ℕ} (hm : 5 ≤ m) (hModel : LieModel A.simpleSubgroup .PSL m 2 1) :
    ∃ σ : Matrix.SpecialLinearGroup (Fin m) (ZMod 2) →* Module.End ℂ (ι → ℂ),
      Function.Injective σ := by
  obtain ⟨β,hβ⟩ := exists_binary_linear_lift A hm hModel
  refine ⟨(MultiplicityBellForms.representation ρ).comp β,fun x y h => ?_⟩
  apply hβ
  apply hρ
  apply Subtype.ext
  exact Matrix.toLin'.injective h

theorem degree_lower_binary_linear (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hρ : Function.Injective ρ) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m : ℕ} (hm : 5 ≤ m) (hModel : LieModel A.simpleSubgroup .PSL m 2 1) :
    (2:ℕ)^(m-1)-1 ≤ Fintype.card ι := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  obtain ⟨σ,hσ⟩ := exists_binary_linear_representation ρ hρ A hm hModel
  have hlo := binary_special_linear_finrank_lower (by omega : 0 < k) (by norm_num : (2:ℂ) ≠ 0) σ hσ
  simpa only [Nat.add_sub_cancel,Module.finrank_fintype_fun_eq_card] using hlo
private theorem binary_rectangle_representation_nontrivial {m : ℕ}
    (hm : 0 < m) (σ : Matrix.SpecialLinearGroup (Fin (m+2)) (ZMod 2) →* Module.End ℂ (ι → ℂ))
    (hσ : Function.Injective σ) :
    ∃ x : BinaryRectangle m, σ (slRectangle x) ≠ 1 := by
  let x : BinaryRectangle m := Matrix.single 0 ⟨0,hm⟩ 1
  refine ⟨x,fun h => ?_⟩
  have h₀ : x = 0 :=
    slRectangle_injective (hσ (h.trans (by simp)))
  have he := congrFun (congrFun h₀ 0) ⟨0,hm⟩
  simpa [x] using he

/-- The actual original representation restricts faithfully to the
two-row radical in the centrally closed binary special linear group. -/
theorem degree_lower_binary_linear_actual_rectangle (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hρ : Function.Injective ρ) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m : ℕ} (hm : 3 ≤ m) (hModel : LieModel A.simpleSubgroup .PSL (m+2) 2 1) :
    3*(2^m-1) ≤ Fintype.card ι := by
  obtain ⟨σ,hσ⟩ := exists_binary_linear_representation ρ hρ A (by omega) hModel
  simpa only [Module.finrank_fintype_fun_eq_card] using degree_lower_binary_linear_rectangle hm σ
    (binary_rectangle_representation_nontrivial (by omega) σ hσ)

theorem degree_lower_binary_linear_actual_rectangle_of_skew
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hρ : Function.Injective ρ) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m : ℕ} (hm : 3 ≤ m) (hModel : LieModel A.simpleSubgroup .PSL (m+2) 2 1)
    (B : NativeExtraspecialOperatorBasis.MatUnit ι) (hSkew : (B : NativeExtraspecialOperatorBasis.Mat ι).transpose = - B.val)
    (hB : ∀ g, (ρ g).val*B.val*(ρ g).val.transpose = B.val) :
    6*(2^m-1) ≤ Fintype.card ι := by
  obtain ⟨β,hβ⟩ := exists_binary_linear_lift A (by omega) hModel
  let σ := (MultiplicityBellForms.representation ρ).comp β
  have hσ : Function.Injective σ := by
    intro x y he
    apply hβ
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective he
  exact degree_lower_binary_linear_rectangle_of_skew hm ρ β
    (binary_rectangle_representation_nontrivial (by omega) σ hσ) B hSkew hB

theorem primitive_binary_linear_socle_rank {Q : Type} [Group Q] [Finite Q]
    (B : AlmostSimpleData Q) {m j r : ℕ} (hm : 3 ≤ m) (hj : 0 < j)
    (h : LieModel B.simpleSubgroup .PSL m 2 1)
    (hr : IsPrimitivePrimeDivisor r j) (hrQ : r ∣ Nat.card Q) : j ≤ m := by
  let S := B.simpleSubgroup
  obtain ⟨hcard,_,_,_,houter⟩ := linear_model_outer_two_part_bound S m 2 1
    (h.statedClassicalModel_of_ne_zero (by omega))
  simp only [pow_one, Nat.reduceSub, Nat.gcd_one_right, Nat.div_one] at hcard houter
  have hi : S.index ∣ 2 := by
    simpa only [mul_one] using (index_dvd_card_outer B).trans (houter hm)
  have hr2 := hr.ne_two hj
  have hrS : r ∣ Nat.card S := by
    rw [← S.card_mul_index] at hrQ
    exact (hr.prime.dvd_mul.mp hrQ).resolve_right (fun hv =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp (hv.trans hi)))
  rw [hcard] at hrS
  have hp := (hr.prime.dvd_mul.mp hrS).resolve_left (fun hv =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp (hr.prime.dvd_of_dvd_pow hv)))
  obtain ⟨i,hI,hpi⟩ := (hr.prime.prime.dvd_finsetProd_iff _).mp hp
  have horder := orderOf_dvd_of_pow_eq_one ((dvd_two_pow_sub_one_iff i).mp hpi)
  rw [primitive_binary_order hj hr] at horder
  have hi' := Finset.mem_Icc.mp hI
  exact (Nat.le_of_dvd (by omega) horder).trans hi'.2

variable [Fintype G]

/-- The actual moment-two projective image in large dyadic dimension
cannot have a simple binary linear socle. -/
theorem no_binary_linear_socle_of_dyadic_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (B : AlmostSimpleData (G ⧸ Subgroup.center G)) {m j : ℕ}
    (hj : 4 ≤ j) (hd : Fintype.card ι = 2^j)
    (h : LieModel B.simpleSubgroup .PSL m 2 1) : False := by
  have hm3 := (binary_linear_model h).1
  have hd2 : 2 ≤ Fintype.card ι := by
    rw [hd]
    exact Nat.one_lt_two_pow (by omega)
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*j) (by omega) (by omega)
  have hrd : r ∣ Fintype.card ι ^ 2 - 1 := by
    rw [hd, ← pow_mul,mul_comm j 2]
    exact hr.2.1
  have hD := degree_sq_sub_one_dvd_projective_order ρ hd2 hm
  have hM := primitive_binary_linear_socle_rank B hm3 (by omega : 0 < 2*j) h hr (hrd.trans hD)
  have hb := degree_lower_binary_linear ρ hρ B (by omega) h
  rw [hd] at hb
  have hh : (2:ℕ)^(j+1) ≤ 2^(m-1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ] at hh
  have := Nat.one_lt_two_pow (by omega : j ≠ 0)
  omega

/-- A large binary period in the degree plus one excludes a binary linear
socle for the original moment-two representation. -/
theorem no_binary_linear_socle_of_moment_two_degree_add_one
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (B : AlmostSimpleData (G ⧸ Subgroup.center G)) {m s : ℕ}
    (hs : 4 ≤ s) (hd₂ : 2 ≤ Fintype.card ι) (hd : Fintype.card ι ≤ 2^(s+2))
    (hp : 2^s+1 ∣ 3*(Fintype.card ι+1)) (h : LieModel B.simpleSubgroup .PSL m 2 1) : False := by
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*s) (by omega) (by omega)
  have h2 : 1 ≤ (2:ℕ)^s := Nat.one_le_two_pow
  have hsq : (2:ℕ)^(2*s)-1 = (2^s-1)*(2^s+1) := by
    rw [Nat.mul_comm 2 s,pow_mul]
    have hp : 1 ≤ ((2:ℕ)^s)^2 := Nat.one_le_pow _ _ h2
    zify [h2,hp]
    ring
  have hprod := hr.2.1
  rw [hsq] at hprod
  have hplus := (hr.prime.dvd_mul.mp hprod).resolve_left (hr.2.2 s (by omega) (by omega))
  have hr3 : ¬ r ∣ 3 := by
    intro hh
    exact hr.2.2 2 (by omega) (by omega) (by simpa using hh)
  have hrd := (hr.prime.dvd_mul.mp (hplus.trans hp)).resolve_left hr3
  let d := Fintype.card ι
  have heq : d^2-1 = (d-1)*(d+1) := by
    have h1 : 1 ≤ d := by omega
    have h2 : 1 ≤ d^2 := Nat.one_le_pow _ _ h1
    zify [h1,h2]
    ring
  have hX : r ∣ d^2-1 := by rw [heq]; exact dvd_mul_of_dvd_right hrd _
  have hsoc := primitive_binary_linear_socle_rank B (binary_linear_model h).1
    (by omega : 0 < 2*s) h hr (hX.trans (degree_sq_sub_one_dvd_projective_order ρ hd₂ hm))
  have hlow := degree_lower_binary_linear ρ hρ B (by omega) h
  have hpow : (2:ℕ)^((s+2)+1) ≤ 2^(m-1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ] at hpow
  have := Nat.one_lt_two_pow (by omega : s+2 ≠ 0)
  omega


end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
