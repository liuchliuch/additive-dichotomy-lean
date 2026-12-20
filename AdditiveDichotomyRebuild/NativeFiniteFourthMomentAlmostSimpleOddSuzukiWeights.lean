import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddSuzukiPairing
import CFSG.RankThree.PartOne.KC.CommonEigenbasis
import CFSG.RankThree.SubgroupLists2.SpectralBounds

/-! Literal cross-characteristic weight spaces in the Suzuki model.
The root quotient gives many independent operators on one weight,
and the split torus gives equally large, distinct weights. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LieType.Ree
open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
open Module Representation
open scoped DirectSum BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {a : ℕ} {K : Type} [Field K] [Finite K]
variable (hK : Nat.card K = 2 ^ (2 * a + 1))
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private abbrev suzukiRoot (x y : K) : suzukiU a K :=
  ⟨suzukiSElt a K x y, suzukiSElt_mem_suzukiU a K x y⟩

include hK in
private theorem root_zero_mul (x t y : K) :
    suzukiRoot (a := a) 0 t * suzukiRoot x y = suzukiRoot x (t + y) := by
  apply Subtype.ext
  change suzukiSElt a K 0 t * suzukiSElt a K x y = suzukiSElt a K x (t + y)
  rw [suzukiSElt_mul hK]
  simp

include hK in
private theorem suzukiRoot_exchange (x y : K) :
    suzukiRoot (a := a) x 0 * suzukiRoot y 0 =
      suzukiRoot 0 (suzukiBilinear a x y) * (suzukiRoot y 0 * suzukiRoot x 0) := by
  apply Subtype.ext
  change suzukiSElt a K x 0 * suzukiSElt a K y 0 =
    suzukiSElt a K 0 (suzukiBilinear a x y) * (suzukiSElt a K y 0 * suzukiSElt a K x 0)
  rw [suzukiSElt_mul hK x 0 y 0, suzukiSElt_mul hK y 0 x 0, suzukiSElt_mul hK]
  obtain ⟨h2, _, _⟩ := suzuki_frob_data a hK
  simp only [zero_add, zero_pow (pow_ne_zero _ two_ne_zero), zero_mul, add_zero]
  congr 1
  · ac_rfl
  · unfold suzukiBilinear
    linear_combination -(y ^ 2 ^ (a + 1) * x) * h2

private abbrev centralAction (σ : Representation ℂ (suzukiGroup a K) V)
    (t : K) : Module.End ℂ V := σ (suzukiSElt a K 0 t)

include hK in
private theorem centralAction_add (σ : Representation ℂ (suzukiGroup a K) V) (t u : K) :
    centralAction σ (t + u) = centralAction σ t * centralAction σ u := by
  rw [← map_mul, suzukiSElt_mul hK]
  simp

include hK in
private theorem centralAction_zero (σ : Representation ℂ (suzukiGroup a K) V) :
    centralAction σ 0 = 1 := by
  change σ (suzukiSElt a K 0 0) = 1
  rw [suzukiSElt_zero_zero hK, map_one]

private def suzukiWeight (σ : Representation ℂ (suzukiGroup a K) V) (χ : K → ℂ) :
    Submodule ℂ V :=
  ⨅ t : K, (centralAction σ t).eigenspace (χ t)

private theorem mem_suzukiWeight_iff
    (σ : Representation ℂ (suzukiGroup a K) V) (χ : K → ℂ) (v : V) :
    v ∈ suzukiWeight σ χ ↔ ∀ t, centralAction σ t v = χ t • v := by
  simp only [suzukiWeight, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

private def suzukiWeightSubrep (σ : Representation ℂ (suzukiGroup a K) V) (χ : K → ℂ) :
    Subrepresentation (σ.comp (suzukiU a K).subtype) where
  toSubmodule := suzukiWeight σ χ
  apply_mem_toSubmodule g v hv := by
    rw [mem_suzukiWeight_iff] at hv ⊢
    intro t
    change (σ (suzukiSElt a K 0 t)) (σ g.val v) = χ t • σ g.val v
    obtain ⟨x, y, hxy⟩ := (mem_suzukiU_iff hK).mp g.property
    rw [← Module.End.mul_apply, ← map_mul, ← hxy, suzukiSElt_zero_commute hK t x y,
      hxy, map_mul, Module.End.mul_apply, hv t, map_smul]

section WeightOperators

variable (σ : Representation ℂ (suzukiGroup a K) V) (χ : K → ℂ)
variable (hadd : ∀ x y, χ (x + y) = χ x * χ y)
variable (hsq : ∀ x, χ x * χ x = 1) (hone : χ 1 = -1)

private abbrev weightRep : Representation ℂ (suzukiU a K) (suzukiWeight σ χ) :=
  (suzukiWeightSubrep hK σ χ).toRepresentation

private theorem central_on_weight (t : K) :
    weightRep hK σ χ (suzukiRoot 0 t) =
      χ t • (1 : Module.End ℂ (suzukiWeight σ χ)) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact (mem_suzukiWeight_iff σ χ v.val).mp v.property t

private def conjugateWeightOperator (g : suzukiU a K) :
    Module.End ℂ (Module.End ℂ (suzukiWeight σ χ)) where
  toFun T := weightRep hK σ χ g * T * weightRep hK σ χ g⁻¹
  map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp [mul_smul_comm, smul_mul_assoc]

private def weightConjugation : Representation ℂ (suzukiU a K)
    (Module.End ℂ (suzukiWeight σ χ)) where
  toFun := conjugateWeightOperator hK σ χ
  map_one' := by
    apply LinearMap.ext
    intro T
    change weightRep hK σ χ 1 * T * weightRep hK σ χ ((1 : suzukiU a K)⁻¹) = T
    rw [inv_one, map_one, one_mul, mul_one]
  map_mul' x y := by
    apply LinearMap.ext
    intro T
    let η := weightRep hK σ χ
    change η (x * y) * T * η (x * y)⁻¹ = η x * (η y * T * η y⁻¹) * η x⁻¹
    simp only [_root_.mul_inv_rev, map_mul, mul_assoc]

include hsq in
private theorem center_conjugation_trivial (t : K) :
    weightConjugation hK σ χ (suzukiRoot 0 t) = 1 := by
  have hbb : (suzukiRoot (a := a) 0 t)⁻¹ = suzukiRoot 0 t := by
    apply inv_eq_of_mul_eq_one_left
    rw [root_zero_mul hK]
    apply Subtype.ext
    change suzukiSElt a K 0 (t + t) = 1
    obtain ⟨h2, _, _⟩ := suzuki_frob_data a hK
    rw [show t + t = 0 by linear_combination t * h2, suzukiSElt_zero_zero hK]
  apply LinearMap.ext
  intro T
  change weightRep hK σ χ (suzukiRoot 0 t) * T *
    weightRep hK σ χ (suzukiRoot 0 t)⁻¹ = T
  rw [hbb, central_on_weight hK σ χ, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_one, smul_smul, hsq t, one_smul]

private def weightLabels : K →+ Additive (K → ℂˣ) where
  toFun x := Additive.ofMul fun y => Units.mk0 (χ (suzukiBilinear a x y))
    (fun h => by have he := hsq (suzukiBilinear a x y); rw [h, zero_mul] at he; exact zero_ne_one he)
  map_zero' := by
    have hχ0 : χ 0 = 1 := by
      have he := hadd 1 0
      rw [add_zero, hone, neg_one_mul] at he
      linear_combination he
    apply congrArg Additive.ofMul
    funext y
    apply Units.ext
    simp [suzukiBilinear, hχ0, pow_ne_zero]
  map_add' x y := by
    apply congrArg Additive.ofMul
    funext t
    apply Units.ext
    change χ (suzukiBilinear a (x + y) t) =
      χ (suzukiBilinear a x t) * χ (suzukiBilinear a y t)
    rw [← hadd]
    congr 1
    simp only [suzukiBilinear, (suzuki_frob_data a hK).2.1, add_mul, mul_add]
    ring

private theorem weightLabels_card_ker_le_two :
    Nat.card (weightLabels hK χ hadd hsq hone).ker ≤ 2 := by
  let R := {x : K // ∀ t, χ (suzukiBilinear a x t) = 1}
  have h (x : K) : x ∈ (weightLabels hK χ hadd hsq hone).ker ↔
      ∀ t, χ (suzukiBilinear a x t) = 1 := by
    change (weightLabels hK χ hadd hsq hone x).toMul = 1 ↔ _
    constructor
    · intro h t
      exact congrArg Units.val (congrFun h t)
    · intro h
      funext t
      exact Units.ext (h t)
  let e : (weightLabels hK χ hadd hsq hone).ker ≃ R :=
    ⟨fun x => ⟨x.val, (h x.val).mp x.property⟩, fun x => ⟨x.val, (h x.val).mpr x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e]
  exact suzuki_weight_radical_card_le_two hK χ hadd hsq hone

include hK hadd hsq hone in
/-- A nonzero central weight has square dimension at least q/2: its
unipotent operators have distinct simultaneous conjugation weights. -/
theorem suzuki_weight_square_bound
    (hW : Nontrivial (suzukiWeight σ χ)) :
    Nat.card K ≤ 2 * Module.finrank ℂ (suzukiWeight σ χ) ^ 2 := by
  let : Nontrivial (suzukiWeight σ χ) := hW
  let L := weightLabels hK χ hadd hsq hone
  let I := L.range
  let : Finite I := Finite.of_surjective L.rangeRestrict L.rangeRestrict_surjective
  let C := weightConjugation hK σ χ
  choose root hroot using L.rangeRestrict_surjective
  let X (i : I) := weightRep hK σ χ (suzukiRoot (root i) 0)
  have hcomm (y z : K) : Commute (C (suzukiRoot y 0)) (C (suzukiRoot z 0)) := by
    change C (suzukiRoot y 0) * C (suzukiRoot z 0) = _
    rw [← map_mul, ← map_mul, suzukiRoot_exchange hK y z, map_mul,
      center_conjugation_trivial hK σ χ hsq, one_mul]
  have hX (i : I) (y : K) :
      C (suzukiRoot y 0) (X i) = (((i.val.toMul) y : ℂˣ) : ℂ) • X i := by
    have he := congrArg (fun m : I => m.val.toMul y) (hroot i)
    have hEval := congrArg Units.val he
    change χ (suzukiBilinear a (root i) y) = _ at hEval
    change weightRep hK σ χ (suzukiRoot y 0) * weightRep hK σ χ (suzukiRoot (root i) 0) *
      weightRep hK σ χ (suzukiRoot y 0)⁻¹ = _
    rw [← map_mul, suzukiRoot_exchange hK y (root i), map_mul,
      central_on_weight hK σ χ, map_mul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [show suzukiBilinear a y (root i) = suzukiBilinear a (root i) y by
      unfold suzukiBilinear; ac_rfl, hEval]
  have hI : Function.Injective (fun i : I => fun y : K => ((i.val.toMul y : ℂˣ) : ℂ)) := by
    intro i j h
    apply Subtype.ext
    apply Additive.toMul.injective
    funext y
    exact Units.ext (congrFun h y)
  have hX0 (i : I) : X i ≠ 0 := by
    intro h
    obtain ⟨u, hu⟩ := exists_ne (0 : suzukiWeight σ χ)
    let z : suzukiU a K := suzukiRoot (root i) 0
    let η := weightRep hK σ χ
    have he : η z⁻¹ * η z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    change η z = 0 at h
    rw [h, mul_zero] at he
    apply hu
    have hz := congrArg (fun T : Module.End ℂ (suzukiWeight σ χ) => T u) he
    exact hz.symm
  have hlin := linearIndependent_of_eigen (fun y => C (suzukiRoot y 0)) hcomm _ hI X hX hX0
  have hd := natCard_le_finrank hlin
  rw [Module.finrank_linearMap, ← pow_two] at hd
  calc
    Nat.card K = Nat.card L.ker * Nat.card L.range :=
      (AddSubgroup.card_ker_mul_card_range L).symm
    _ ≤ 2 * Module.finrank ℂ (suzukiWeight σ χ) ^ 2 :=
      Nat.mul_le_mul (weightLabels_card_ker_le_two hK χ hadd hsq hone) hd

end WeightOperators


section TorusOrbit

variable (σ : Representation ℂ (suzukiGroup a K) V)

include hK in
private theorem centralAction_commute (x y : K) :
    Commute (centralAction σ x) (centralAction σ y) := by
  change centralAction σ x * centralAction σ y = centralAction σ y * centralAction σ x
  rw [← centralAction_add hK, ← centralAction_add hK, add_comm]

include hK in
private theorem centralAction_pow_two (x : K) : centralAction σ x ^ 2 = 1 := by
  obtain ⟨h2, _, _⟩ := suzuki_frob_data a hK
  rw [pow_two, ← centralAction_add hK, show x + x = 0 by linear_combination x * h2,
    centralAction_zero hK]

include hK in
private theorem exists_nontrivial_suzuki_weight
    (hn : centralAction σ 1 ≠ 1) :
    ∃ (χ : K → ℂ), (∀ x y, χ (x + y) = χ x * χ y) ∧
      (∀ x, χ x * χ x = 1) ∧ χ 1 = -1 ∧ Nontrivial (suzukiWeight σ χ) := by
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 2)
  have hζ : IsPrimitiveRoot ζ 2 := Complex.isPrimitiveRoot_exp 2 (by decide)
  obtain ⟨B, μ, hB⟩ := CFSG.RankThree.PartOne.exists_basis_common_eigenvectors_of_pow_eq_one
    hζ (centralAction σ) (centralAction_commute hK σ) (centralAction_pow_two hK σ)
  obtain ⟨j, hj⟩ : ∃ j, μ 1 j ≠ 1 := by
    by_contra! h
    apply hn
    apply B.ext
    intro i
    rw [hB 1 i, h i, one_smul]
    rfl
  let χ : K → ℂ := fun x => μ x j
  let v := B j
  have hv0 : v ≠ 0 := B.ne_zero j
  have hv (x : K) : centralAction σ x v = χ x • v := hB x j
  have hadd (x y : K) : χ (x + y) = χ x * χ y := by
    apply smul_left_injective ℂ hv0
    change χ (x + y) • v = (χ x * χ y) • v
    rw [← hv, centralAction_add hK, Module.End.mul_apply, hv, map_smul, hv, smul_smul, mul_comm]
  have hsq (x : K) : χ x * χ x = 1 := by
    apply smul_left_injective ℂ hv0
    change (χ x * χ x) • v = (1 : ℂ) • v
    rw [← smul_smul, ← hv, ← map_smul, ← hv, ← Module.End.mul_apply,
      ← pow_two, centralAction_pow_two hK, one_smul, Module.End.one_apply]
  have hneg : χ 1 = -1 := (mul_self_eq_one_iff.mp (hsq 1)).resolve_left hj
  let vW : suzukiWeight σ χ := ⟨v, (mem_suzukiWeight_iff σ χ v).mpr hv⟩
  exact ⟨χ, hadd, hsq, hneg, ⟨⟨vW, 0, fun e => hv0 (congrArg Subtype.val e)⟩⟩⟩

include hK in
private theorem torus_index_weight_rank (χ : K → ℂ)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y) (hsq : ∀ x, χ x * χ x = 1) (hone : χ 1 = -1) :
    (Nat.card K - 1) * Module.finrank ℂ (suzukiWeight σ χ) ≤ Module.finrank ℂ V := by
  classical
  let C (u : Kˣ) : K → ℂ := fun x => χ ((u : K) * x)
  let W (u : Kˣ) := suzukiWeight σ (C u)
  have hχ0 (x : K) : χ x ≠ 0 := by
    intro hx
    have e := hsq x
    rw [hx, zero_mul] at e
    exact zero_ne_one e
  have hC : Function.Injective C := by
    intro u v h
    by_contra hne
    have hd : (u : K) - (v : K) ≠ 0 := sub_ne_zero.mpr fun e => hne (Units.ext e)
    let z := ((u : K) - (v : K))⁻¹
    have e : (u : K) * z = (v : K) * z + 1 := by
      rw [← sub_eq_iff_eq_add', ← sub_mul]
      exact mul_inv_cancel₀ hd
    have hf := congrFun h z
    change χ ((u : K) * z) = χ ((v : K) * z) at hf
    rw [e, hadd, hone, mul_neg_one] at hf
    exact (hχ0 _) (by linear_combination -hf / 2)
  have hss (t : K) : (centralAction σ t).IsFinitelySemisimple :=
    (FiniteCharacterConjugation.semisimple_of_pow_eq_one _ (by decide)
      (centralAction_pow_two hK σ t)).isFinitelySemisimple
  have hind : iSupIndep W := by
    obtain ⟨hi, _⟩ := CFSG.ABGLocalTools.iSupIndep_iInf_eigenspace_and_iSup_eq_top
      (centralAction σ) (centralAction_commute hK σ) hss
    exact hi.comp hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpower, -⟩ := suzuki_frobenius_exponents a K hK
  have hdim (u : Kˣ) : Module.finrank ℂ (suzukiWeight σ χ) ≤ Module.finrank ℂ (W u) := by
    obtain ⟨z, hz⟩ := hpower.surjective u
    have hz' : (z : K) ^ (2 ^ (a + 1) + 1) = (u : K) := by
      have e := congrArg Units.val hz
      change (↑(z ^ (2 ^ (a + 1) + 1 : ℤ)) : K) = ↑u at e
      rw [show (2 ^ (a + 1) + 1 : ℤ) = ((2 ^ (a + 1) + 1 : ℕ) : ℤ) by simp,
        zpow_natCast, Units.val_pow_eq_pow_val] at e
      exact e
    let D := suzukiDElt a K z
    let T := σ D
    let E : suzukiWeight σ χ →ₗ[ℂ] W u :=
      (T.comp (suzukiWeight σ χ).subtype).codRestrict (W u) (fun v => by
        change T v.val ∈ suzukiWeight σ (C u)
        rw [mem_suzukiWeight_iff]
        intro x
        have hconj := suzukiDElt_conj hK z (0 : K) x
        simp only [mul_zero, hz'] at hconj
        change D⁻¹ * suzukiSElt a K 0 x * D = _ at hconj
        have hc : suzukiSElt a K 0 x * D = D * suzukiSElt a K 0 ((u : K) * x) := by
          change suzukiSElt a K 0 x * D = _
          rw [← hconj]
          simp only [← mul_assoc, mul_inv_cancel, one_mul]
        have hv := (mem_suzukiWeight_iff σ χ v.val).mp v.property
        change (σ (suzukiSElt a K 0 x)) (σ D v.val) = _
        rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply, hv, map_smul])
    apply LinearMap.finrank_le_finrank_of_injective (f := E)
    intro v w h
    apply Subtype.ext
    have he : T v.val = T w.val := congrArg Subtype.val h
    have hg := congrArg (fun u => σ D⁻¹ u) he
    change (σ D⁻¹ * σ D) v.val = (σ D⁻¹ * σ D) w.val at hg
    rwa [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hg
  let : Fintype Kˣ := Fintype.ofFinite _
  let J : (⨁ u : Kˣ, W u) →ₗ[ℂ] V := DirectSum.coeLinearMap W
  have hJ : Function.Injective J := hind.dfinsupp_lsum_injective
  have hh := LinearMap.finrank_le_finrank_of_injective hJ
  rw [Module.finrank_directSum] at hh
  have hn : (Fintype.card Kˣ) * Module.finrank ℂ (suzukiWeight σ χ) ≤
      ∑ u : Kˣ, Module.finrank ℂ (W u) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] using
      Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset Kˣ)) => hdim u)
  rw [Fintype.card_eq_nat_card, Nat.card_units] at hn
  exact hn.trans hh

include hK in
/-- The actual Suzuki Borel subgroup supplies the degree bound needed
against the full almost-simple projective group order. -/
theorem degree_lower_suzuki_of_nontrivial_root
    (hn : centralAction σ 1 ≠ 1) :
    Nat.card K * (Nat.card K - 1) ^ 2 ≤ 2 * Module.finrank ℂ V ^ 2 := by
  obtain ⟨χ, hadd, hsq, hone, hW⟩ := exists_nontrivial_suzuki_weight hK σ hn
  have hq := suzuki_weight_square_bound hK σ χ hadd hsq hone hW
  have htorus := torus_index_weight_rank hK σ χ hadd hsq hone
  calc
    Nat.card K * (Nat.card K - 1) ^ 2 ≤
        (2 * Module.finrank ℂ (suzukiWeight σ χ) ^ 2) * (Nat.card K - 1) ^ 2 :=
      Nat.mul_le_mul_right _ hq
    _ = 2 * ((Nat.card K - 1) * Module.finrank ℂ (suzukiWeight σ χ)) ^ 2 := by ring
    _ ≤ 2 * Module.finrank ℂ V ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htorus 2)

end TorusOrbit

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
