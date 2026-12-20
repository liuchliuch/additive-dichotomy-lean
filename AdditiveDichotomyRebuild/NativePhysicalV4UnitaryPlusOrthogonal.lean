import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryMinusOrthogonal
import AdditiveDichotomyRebuild.NativePhysicalV4UnitarySplitOrthogonalFlag
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplitCoverModel

/-! The two split orthogonal parabolic index formulas supply primitive
divisors absent from the actual full nonzero binary orbit. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativeParitySymplecticRefinements NativePauliTransitiveCore
open NativeCentralFittingResidualSocle NativeSocleSimpleFactorsProduct
open QuadraticMap Module
open CFSG.Blueprint CFSG.Open CFSG.Assembly.LowTwoRank CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.LocalAnalysis.ComponentInitial (orthElementaryGroup)
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open scoped BigOperators Pointwise

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem split_positive_unipotent_is_pgroup (K : Type) [Field K] [Finite K] [CharP K 2]
    (a : ℕ) : IsPGroup 2 ↥(unipotent a K) := by
  letI := Fintype.ofFinite K
  obtain ⟨m,_,hm⟩ := FiniteField.card K 2
  have hm' : Nat.card K = 2^(m : ℕ) := by rwa [← Nat.card_eq_fintype_card] at hm
  refine IsPGroup.of_card (n := (m : ℕ) * (a*(a-1))) ?_
  rw [unipotent_eq_posUnip,card_posUnip,hm',← pow_mul]

private theorem split_index_not_dvd_full_orbit {d f a j index : ℕ}
    (hd : 16 ≤ d) (hf : 0 < f) (ha : 4 ≤ a) (hfa : f*(a-1) = d)
    (hj : 1 ≤ j) (hja : j ≤ a)
    (hIndex : if j < a then (index : ℚ) = splitCount ((2 : ℚ)^f) a j
      else (index : ℚ) = splitMaxIndex ((2 : ℚ)^f) a) :
    ¬ index ∣ 2^(2*d)-1 := by
  intro hD
  by_cases hlt : j < a
  · rw [if_pos hlt,splitCount] at hIndex
    let numerator : ℕ := ∏ i ∈ Finset.range j, (2^(f*(a-i))-1)*(2^(f*(a-i-1))+1)
    let denominator : ℕ := ∏ i ∈ Finset.Icc 1 j, (2^(f*i)-1)
    have hDenPos : 0 < denominator := by
      apply Finset.prod_pos
      intro i hi
      exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (Nat.mul_ne_zero hf.ne'
        (by have := (Finset.mem_Icc.mp hi).1; omega)))
    have hNumCast : (numerator : ℚ) =
        ∏ i ∈ Finset.range j, (((2 : ℚ)^f)^(a-i)-1)*(((2 : ℚ)^f)^(a-i-1)+1) := by
      unfold numerator
      push_cast [Nat.cast_sub Nat.one_le_two_pow]
      simp only [pow_mul]
    have hDenCast : (denominator : ℚ) = ∏ i ∈ Finset.Icc 1 j, (((2 : ℚ)^f)^i-1) := by
      unfold denominator
      push_cast [Nat.cast_sub Nat.one_le_two_pow]
      simp only [pow_mul]
    rw [← hNumCast,← hDenCast] at hIndex
    have hIndexNat : index * denominator = numerator := by
      have hDen : (denominator : ℚ) ≠ 0 := by exact_mod_cast hDenPos.ne'
      exact_mod_cast (eq_div_iff hDen).mp hIndex
    have hfa' : d < f*a := Nat.lt_of_le_of_lt (le_of_eq hfa.symm)
      (Nat.mul_lt_mul_of_pos_left (by omega) hf)
    obtain ⟨p,hp⟩ := exists_isPrimitivePrimeDivisor (k := f*a) (by omega) (by omega)
    have hNum : p ∣ numerator := by
      have h := Finset.dvd_prod_of_mem
        (fun i => (2^(f*(a-i))-1)*(2^(f*(a-i-1))+1))
        (show 0 ∈ Finset.range j by simp only [Finset.mem_range]; omega)
      exact (dvd_mul_of_dvd_left (by simpa only [Nat.sub_zero] using hp.dvd) _).trans h
    have hDen : ¬ p ∣ denominator := by
      intro h
      obtain ⟨i,hi,hiD⟩ := (hp.prime.prime.dvd_finsetProd_iff _).mp h
      have hi' := Finset.mem_Icc.mp hi
      exact hp.2.2 _ (Nat.mul_pos hf (by omega))
        (Nat.mul_lt_mul_of_pos_left (hi'.2.trans_lt hlt) hf) hiD
    rw [← hIndexNat] at hNum
    have hPeriod := (hp.dvd_sub_one_iff (by omega) _).mp
      (((hp.prime.dvd_mul.mp hNum).resolve_right hDen).trans hD)
    have he : 2*d = f*(2*(a-1)) := by rw [← hfa]; ring
    rw [he] at hPeriod
    have hAd := (Nat.mul_dvd_mul_iff_left hf).mp hPeriod
    have hTwo := Nat.dvd_sub (dvd_mul_left a 2) hAd
    rw [show 2*a-2*(a-1) = 2 by omega] at hTwo
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < a)) hTwo
  · rw [if_neg hlt,splitMaxIndex] at hIndex
    let m := f*(a-2)
    have hmSum : m+f = d := by
      calc
        m+f = f*(a-2+1) := by dsimp [m]; ring
        _ = d := by rw [show a-2+1 = a-1 by omega,hfa]
    have hmLo : 2*f ≤ m := by
      simpa only [Nat.mul_comm f 2] using Nat.mul_le_mul_left f (show 2 ≤ a-2 by omega)
    have hm : 6 < m := by omega
    obtain ⟨p,hp⟩ := exists_isPrimitivePrimeDivisor (k := 2*m) (by omega) (by omega)
    have hF : p ∣ 2^m+1 := (hp.dvd_add_one_iff (by omega) _).mpr
      ⟨dvd_refl _,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    have hIndexNat : index = ∏ i ∈ Finset.Icc 1 (a-1), (2^(f*i)+1) := by
      exact_mod_cast (show (index : ℚ) = (∏ i ∈ Finset.Icc 1 (a-1), ((2:ℕ)^(f*i)+1) : ℕ) by
        push_cast [pow_mul]
        exact hIndex)
    have hNum : p ∣ index := by
      rw [hIndexNat]
      exact hF.trans (Finset.dvd_prod_of_mem (fun i => 2^(f*i)+1)
        (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
    have hPeriod := (hp.dvd_sub_one_iff (by omega) _).mp (hNum.trans hD)
    have hMd : m ∣ d := (Nat.mul_dvd_mul_iff_left (by decide : 0 < (2:ℕ))).mp hPeriod
    have hFd : a-2 ∣ a-1 := (Nat.mul_dvd_mul_iff_left hf).mp (hfa.symm ▸ hMd)
    have hOne := Nat.dvd_sub hFd (dvd_refl (a-2))
    rw [show a-1-(a-2) = 1 by omega] at hOne
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) (by omega : 1 < a-2)) hOne

private theorem plus_orthogonal_model_no_full_orbit_index {N : Type} [Group N]
    {d a f : ℕ} (hd : 16 ≤ d) (hfa : f*(a-1) = d)
    (hmodel : LieModel N .POmegaPlus a 2 f) {S : Subgroup N}
    (hS : S.index ∣ 2^(2*d)-1) (hS1 : S.index ≠ 1) : False := by
  have ⟨hf,ha⟩ := hmodel.admissible.2
  obtain ⟨-,K,_,_,hK,⟨e⟩⟩ := hmodel.statedClassicalModel_of_ne_zero (by omega)
  let : CharP K 2 := ringChar_eq_of_card_eq Nat.prime_two hf hK ▸ ringChar.charP K
  let G := orthElementaryGroup (quadPlus a K)
  let E : N ≃* G := e.trans (statedProjOmegaPlusEquiv (by omega : 3 ≤ a))
  let T := S.map E.toMonoidHom
  have hT : T.index = S.index := S.index_map_equiv E
  have hU : unipotent a K ≤ G := unipotent_le
  have h₂ : IsPGroup 2 ((unipotent a K).subgroupOf G) :=
    (split_positive_unipotent_is_pgroup K a).of_equiv (Subgroup.subgroupOfEquivOfLe hU).symm
  obtain ⟨R,hR,hUR,hRproper⟩ := exists_proper_coset_stabilizer_containing_two_subgroup
    G (unipotent a K) hU h₂ T (fun h => two_not_dvd_full_binary_orbit (by omega : 0 < d)
      ((h.trans (dvd_of_eq hT)).trans hS)) (by rwa [hT])
  obtain ⟨W,hW,hWpos,hWle,hWstab⟩ := exists_singular_stabilizer_of_split_unipotent_le
    (by omega : 3 ≤ a) (Subgroup.map_subtype_le R) hUR hRproper
  have hRP : R ≤ MulAction.stabilizer G W := by
    intro g hg
    exact MulAction.mem_stabilizer_iff.2 (MulAction.mem_stabilizer_iff.1 (hWstab ⟨g,hg,rfl⟩))
  have hA := Subgroup.index_dvd_of_le hRP
  rw [hR,hT] at hA
  have hSame : (MulAction.stabilizer G W).index = (MulAction.stabilizer (splitProj a K) W).index := by
    rw [MulAction.index_stabilizer,MulAction.index_stabilizer,orbit_splitProj]
  let j := finrank K W
  have hGeo := orthogonal_geometry_split_geometric_stabilizer_indices (by omega : 3 ≤ a) hW
  rw [← hSame,hK] at hGeo
  have hIndex : if j < a then ((MulAction.stabilizer G W).index : ℚ) = splitCount ((2:ℚ)^f) a j
      else ((MulAction.stabilizer G W).index : ℚ) = splitMaxIndex ((2:ℚ)^f) a := by
    by_cases hlt : j < a
    · rw [if_pos hlt]
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using hGeo.1 hlt
    · rw [if_neg hlt]
      have he : j = a := by change j ≤ a at hWle; omega
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using hGeo.2 he
  exact split_index_not_dvd_full_orbit hd hf ha hfa hWpos hWle hIndex (hA.trans hS)

/-- The split orthogonal factor is excluded on the original transitive
carrier by the proper normal-subgroup stabilizer and its parabolic index. -/
theorem no_even_plus_orthogonal_factor_of_full_orbit {d a f q : ℕ}
    (hd : 16 ≤ d) (Q : Subgroup (HyperbolicLinear d))
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [Group.IsPerfect N] (hMin : MinimalNormal N)
    (i : Factor N) (hM : LieModel i.val .POmegaPlus a 2 f)
    (hq : IsPrimitivePrimeDivisor q (2*d)) (hAut : q ∣ Nat.card (MulAut i.val))
    (hSp : Nat.card i.val ∣ Nat.card (StatedSp d (ZMod 2))) : False := by
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d)) DFunLike.coe_injective
  have hfa : f*(a-1) = d := even_orthogonal_rank_field_of_full_period (split := true) hd hM hq hAut hSp
  have hqi := rank_three_orthogonal_primitive_dvd_card (split := true) hd hM hSp (by omega) hq hAut
  have hqN := hqi.trans (Subgroup.card_dvd_of_injective i.val.subtype i.val.subtype_injective)
  let : IsSimpleGroup N := simple_of_perfect_minimal_normal_of_primitive_period (by omega)
    hq Q N hMin.2.1 hMin.2.2 hqN
  let : Nontrivial N := IsSimpleGroup.toNontrivial
  let : i.val.Normal := i.property.1
  have hi : i.val = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal i.val).resolve_left i.property.2.1
  let e : N ≃* i.val := Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hi).symm
  have hModel : LieModel N .POmegaPlus a 2 f := LieModel.of_mulEquiv e.symm hM
  obtain ⟨S,hS,hS1⟩ := exists_normal_subgroup_stabilizer_index_dvd_full_orbit Q hT N
  exact plus_orthogonal_model_no_full_orbit_index hd hfa hModel hS hS1

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
