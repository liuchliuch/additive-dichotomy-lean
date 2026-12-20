import CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplitGeometryMaxBorel
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplitGeometryIndex

/-! A proper overgroup of the positive unipotent subgroup in the even
split orthogonal group stabilizes a nonzero singular subspace. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open Module QuadraticMap
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.LocalAnalysis.ComponentInitial (orthElementaryGroup)
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open scoped Pointwise

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {K : Type*} [Field K] {r : ℕ}

local notation "Space" => (Fin r ⊕ Fin r → K)
local notation "GL" => (Space ≃ₗ[K] Space)

private theorem split_group_le_of_unipotent_and_weyl
    (hr : 3 ≤ r) {M : Subgroup GL} (hUM : unipotent r K ≤ M)
    (hWM : ∀ i, weylElt r K i ∈ M) : orthElementaryGroup (quadPlus r K) ≤ M := by
  have hr₂ : 2 ≤ r := by omega
  have hLift : ∀ w ∈ Subgroup.closure (Set.range (simpleRefl r)),
      ∃ n : torusWeyl r K, n.val ∈ M ∧
        (torusWeylNu r K hr₂ n).val = w := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
        obtain ⟨i,rfl⟩ := hw
        exact ⟨⟨weylElt r K i, weylElt_mem_torusWeyl i⟩, hWM i,
          congrArg Subtype.val (torusWeylNu_weylElt hr₂ i)⟩
    | one => exact ⟨1,one_mem M,by rw [map_one]; rfl⟩
    | mul x y _ _ ihx ihy =>
        obtain ⟨n,hnM,hn⟩ := ihx
        obtain ⟨m,hmM,hm⟩ := ihy
        exact ⟨n*m,mul_mem hnM hmM,by rw [map_mul,Subgroup.coe_mul,hn,hm]⟩
    | inv x _ ihx =>
        obtain ⟨n,hnM,hn⟩ := ihx
        exact ⟨n⁻¹,inv_mem hnM,by rw [map_inv,Subgroup.coe_inv,hn]⟩
  rw [(orthogonal_geometry_split_root_generation (K := K) hr).1,rootSupr]
  refine iSup₂_le fun α hα => ?_
  let β := simpleRoot r ⟨0,by omega⟩
  have hβ : β ∈ posRoots r := simpleRoot_mem_posRoots hr₂ _
  obtain ⟨w,hw,hwα⟩ := exists_weyl_apply_eq hr (posRoots_subset_roots hβ) hα
  obtain ⟨n,hnM,hn⟩ := hLift w (by rwa [closure_simpleRefl hr])
  have hmap := map_conj_rootSubgroup_torusWeyl hr₂ n (posRoots_subset_roots hβ)
  change _ = rootSubgroup r K ((torusWeylNu r K hr₂ n).val β) at hmap
  rw [hn,hwα] at hmap
  rw [← hmap]
  rintro _ ⟨x,hx,rfl⟩
  rw [MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
  exact mul_mem (mul_mem hnM (hUM (rootSubgroup_le_unipotent hβ hx))) (inv_mem hnM)

private theorem split_stabilizer_of_missing_weyl
    (hr : 3 ≤ r) {M : Subgroup GL} (hMG : M ≤ orthElementaryGroup (quadPlus r K))
    (hUM : unipotent r K ≤ M) {i : Fin r} (hi : weylElt r K i ∉ M)
    {W : Submodule K Space} (hB : borel r K ≤ MulAction.stabilizer GL W)
    (hFix : ∀ j, j ≠ i → weylElt r K j • W = W) :
    M ≤ MulAction.stabilizer GL W := by
  have hr₂ : 2 ≤ r := by omega
  let P := MulAction.stabilizer GL W
  have hUP : unipotent r K ≤ P := unipotent_le_borel.trans hB
  have hnP : ∀ ℓ : ℕ, ∀ n (hn : n ∈ torusWeyl r K), n ∈ M →
      weylLength r ((torusWeylNu r K hr₂ ⟨n,hn⟩ : weylGroup r) :
        (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) = ℓ → n ∈ P := by
    intro ℓ
    induction ℓ with
    | zero =>
        intro n hn _ hℓ
        have h1 := eq_one_of_weylLength_eq_zero hr (torusWeylNu r K hr₂ ⟨n,hn⟩).2 hℓ
        have hker : (⟨n,hn⟩ : torusWeyl r K) ∈ (torusWeylNu r K hr₂).ker :=
          MonoidHom.mem_ker.2 (Subtype.ext h1)
        rw [torusWeylNu_ker hr₂,Subgroup.mem_subgroupOf] at hker
        exact hB (torus_le_borel hker)
    | succ ℓ ih =>
        intro n hn hnM hℓ
        set w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) :=
          (torusWeylNu r K hr₂ ⟨n,hn⟩).val with hw
        have hwW : w ∈ weylGroup r := (torusWeylNu r K hr₂ ⟨n,hn⟩).2
        have hne : w ≠ 1 := by
          rintro h1
          have he : weylLength r (1 : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) = 0 := by
            have hempty : inversionSet r (1 : (Fin r → ℤ) ≃ₗ[ℤ] _) = ∅ := by
              ext β
              simp only [inversionSet,LinearEquiv.coe_one,id_eq,Set.mem_ofPred_eq,
                Set.mem_empty_iff_false,iff_false,not_and]
              intro hβ hβ'
              exact (mem_posRoots_or_neg_mem_posRoots (posRoots_subset_roots hβ)).2 ⟨hβ,hβ'⟩
            rw [weylLength,hempty,Set.ncard_empty]
          rw [h1,he] at hℓ
          omega
        obtain ⟨j,hj⟩ := exists_simpleRoot_neg hr hwW hne
        have hα := simpleRoot_mem_posRoots hr₂ j
        have hPos : rootSubgroup r K (simpleRoot r j) ≤ M :=
          (rootSubgroup_le_unipotent hα).trans hUM
        have hOther : rootSubgroup r K (-(w⁻¹ (simpleRoot r j))) ≤ M :=
          (rootSubgroup_le_unipotent hj).trans hUM
        have hmap := map_conj_rootSubgroup_torusWeyl hr₂ ⟨n,hn⟩ (posRoots_subset_roots hj)
        have hww : w (w⁻¹ (simpleRoot r j)) = simpleRoot r j := by
          rw [LinearEquiv.coe_inv]
          exact LinearEquiv.apply_symm_apply _ _
        rw [← hw,map_neg,hww] at hmap
        have hNeg : rootSubgroup r K (-simpleRoot r j) ≤ M := by
          rw [← hmap]
          rintro _ ⟨y,hy,rfl⟩
          rw [MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
          exact mul_mem (mul_mem hnM (hOther hy)) (inv_mem hnM)
        have hjM : weylElt r K j ∈ M := mul_mem
          (mul_mem (hPos (rootElt_mem_rootSubgroup _ _)) (hNeg (rootElt_mem_rootSubgroup _ _)))
          (hPos (rootElt_mem_rootSubgroup _ _))
        have hjP : weylElt r K j ∈ P := by
          refine MulAction.mem_stabilizer_iff.2 (hFix j ?_)
          rintro rfl
          exact hi hjM
        have hn' : (weylElt r K j)⁻¹*n ∈ torusWeyl r K :=
          mul_mem (inv_mem (weylElt_mem_torusWeyl j)) hn
        have hν : ((torusWeylNu r K hr₂ ⟨_,hn'⟩ : weylGroup r) :
            (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) = simpleRefl r j * w := by
          have he : (⟨(weylElt r K j)⁻¹*n,hn'⟩ : torusWeyl r K) =
              (⟨weylElt r K j,weylElt_mem_torusWeyl j⟩ : torusWeyl r K)⁻¹ * ⟨n,hn⟩ := rfl
          rw [he,map_mul,map_inv,torusWeylNu_weylElt hr₂ j,Subgroup.coe_mul,Subgroup.coe_inv]
          congr 1
          rw [inv_eq_iff_mul_eq_one,simpleRefl_mul_self hr₂]
        have hlen := weylLength_simpleRefl_mul hr₂ hwW hj
        rw [← hν,hℓ,Nat.add_sub_cancel] at hlen
        have hn'P := ih _ hn' (mul_mem (inv_mem hjM) hnM) hlen
        have he : n = weylElt r K j * ((weylElt r K j)⁻¹*n) := by group
        rw [he]
        exact mul_mem hjP hn'P
  intro g hg
  obtain ⟨b₁,hb₁,n,hn,b₂,hb₂,rfl⟩ :=
    (orthogonal_geometry_split_Bruhat_coverage hr g).1 (hMG hg)
  change b₁ ∈ (borel r K : Set GL) at hb₁
  change b₂ ∈ (borel r K : Set GL) at hb₂
  rw [borel_eq_torus_mul_unipotent.2] at hb₁
  rw [borel_eq_torus_mul_unipotent.1] at hb₂
  obtain ⟨u₁,hu₁,t₁,ht₁,rfl⟩ := hb₁
  obtain ⟨t₂,ht₂,u₂,hu₂,rfl⟩ := hb₂
  have he : u₁*t₁*n*(t₂*u₂) = u₁*(t₁*n*t₂)*u₂ := by group
  rw [he] at hg ⊢
  have hn'M : t₁*n*t₂ ∈ M := by
    have he' : t₁*n*t₂ = u₁⁻¹*(u₁*(t₁*n*t₂)*u₂)*u₂⁻¹ := by group
    rw [he']
    exact mul_mem (mul_mem (inv_mem (hUM hu₁)) hg) (inv_mem (hUM hu₂))
  have hn' := mul_mem (mul_mem (torus_le_torusWeyl ht₁) hn) (torus_le_torusWeyl ht₂)
  exact mul_mem (mul_mem (hUP hu₁) (hnP _ _ hn' hn'M rfl)) (hUP hu₂)

/-- The proper subgroup containing the positive unipotent subgroup
fixes either an ordinary singular flag subspace or a maximal one. -/
theorem exists_singular_stabilizer_of_split_unipotent_le
    (hr : 3 ≤ r) {M : Subgroup GL} (hMG : M ≤ orthElementaryGroup (quadPlus r K))
    (hUM : unipotent r K ≤ M) (hne : M ≠ orthElementaryGroup (quadPlus r K)) :
    ∃ W : Submodule K Space, (∀ v ∈ W, quadPlus r K v = 0) ∧ 1 ≤ finrank K W ∧
      finrank K W ≤ r ∧ M ≤ MulAction.stabilizer GL W := by
  obtain ⟨i,hi⟩ : ∃ i, weylElt r K i ∉ M := by
    by_contra! h
    exact hne (le_antisymm hMG (split_group_le_of_unipotent_and_weyl hr hUM h))
  have hi_lt := i.isLt
  by_cases h1 : i.val+1 ≤ r-2
  · have hflag_pos : 1 ≤ i.val + 1 := by omega
    have hflag_le : i.val + 1 ≤ r := by omega
    refine ⟨flag r K (i.val + 1),fun _ hv => quadPlus_eq_zero_of_mem_flag hv,?_,?_,?_⟩
    · simpa only [finrank_flag hflag_le] using hflag_pos
    · simpa only [finrank_flag hflag_le] using hflag_le
    · exact split_stabilizer_of_missing_weyl hr hMG hUM hi
        (borel_le_stabilizer_flag hflag_pos hflag_le)
        (fun j hj => weylElt_smul_flag_of_ne hr hflag_pos h1 fun h =>
          hj (Fin.ext (show j.val = i.val by omega)))
  by_cases h2 : i.val = r-2
  · have hr₀ : 0 < r := by omega
    have hX := Xstar_mem_singularSubspaces (K := K) (r := r) hr₀
    refine ⟨Xstar r K hr₀,hX.2,by rw [hX.1]; omega,by rw [hX.1],?_⟩
    refine split_stabilizer_of_missing_weyl hr hMG hUM hi (borel_le_stabilizer_Xstar _) (fun j hj => ?_)
    by_cases hj1 : j.val+1 ≤ r-2
    · exact (weylElt_smul_flag_top_and_Xstar hr hj1).2
    · have hjeq : j = ⟨r-1,by omega⟩ := Fin.ext (show j.val = r - 1 by
        have := j.isLt
        have : j.val ≠ r - 2 := fun h => hj (Fin.ext (h.trans h2.symm))
        omega)
      rw [hjeq]
      exact (weylElt_last_smul hr).2
  · have hi_last : i.val = r - 1 := by omega
    refine ⟨flag r K r,fun _ hv => quadPlus_eq_zero_of_mem_flag hv,?_,?_,?_⟩
    · rw [finrank_flag le_rfl]; omega
    · rw [finrank_flag le_rfl]
    · refine split_stabilizer_of_missing_weyl hr hMG hUM hi
        (borel_le_stabilizer_flag (by omega) le_rfl) (fun j hj => ?_)
      by_cases hj1 : j.val+1 ≤ r-2
      · exact (weylElt_smul_flag_top_and_Xstar hr hj1).1
      · have hjeq : j = ⟨r-2,by omega⟩ := Fin.ext (show j.val = r - 2 by
          have := j.isLt
          have : j.val ≠ r - 1 := fun h => hj (Fin.ext (h.trans hi_last.symm))
          omega)
        rw [hjeq]
        exact (weylElt_penult_smul hr).2

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
