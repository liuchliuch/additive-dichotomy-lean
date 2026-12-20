import AdditiveDichotomyRebuild.NativeBinaryGLCocycleOmegaCoordinates
import CFSG.ClassicalGroups.Orthogonal.RootCenters

/-! Generation of the actual split orthogonal elementary group by the
coordinate Levi and double exchanges. -/
namespace AdditiveDichotomyRebuild.NativeBinaryGLCocycle

open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin QuadraticMap
open CFSG.GroupTheory.GLnTwoSplitting (two_sub zmod_two_eq_zero_or_one)

noncomputable section

variable {d : ℕ}

private theorem coordinateSwap_basisE (s : Finset (Fin d)) (i : Fin d) :
    coordinateSwap s (basisE i) = if i ∈ s then basisF i else basisE i := by
  funext k
  by_cases hi : i ∈ s <;> rcases k with j | j <;> by_cases hj : j = i <;>
    simp_all [basisE, basisF]

private theorem coordinateSwap_basisF (s : Finset (Fin d)) (i : Fin d) :
    coordinateSwap s (basisF i) = if i ∈ s then basisE i else basisF i := by
  funext k
  by_cases hi : i ∈ s <;> rcases k with j | j <;> by_cases hj : j = i <;>
    simp_all [basisE, basisF]

private theorem eichler_comm_singular {u w : CoordinateSpace d}
    (hu : splitForm d u = 0) (hw : splitForm d w = 0)
    (huw : polar (splitForm d) u w = 0) :
    eichler (splitForm d) u w = eichler (splitForm d) w u := by
  apply LinearEquiv.ext
  intro v
  have hwu := (polar_comm (splitForm d) w u).trans huw
  rw [eichler_apply hu huw, eichler_apply hw hwu, hu, hw, zero_mul, zero_mul, add_zero, add_zero,
    two_sub, two_sub]
  abel

private theorem eichler_self_singular (u : CoordinateSpace d) (hu : splitForm d u = 0) :
    eichler (splitForm d) u u = 1 := by
  have h := eichler_add_smul_self hu (0 : CoordinateSpace d) (1 : ZMod 2)
  rw [one_smul, zero_add, eichler_zero_right] at h
  exact h

private theorem exists_ne_pair (hd : 3 ≤ d) (i j : Fin d) :
    ∃ k : Fin d, k ≠ i ∧ k ≠ j := by
  have hcard : ({i,j} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
    have h : ({i,j} : Finset (Fin d)).card ≤ 2 := Finset.card_insert_le i {j} |>.trans (by simp)
    simpa using show ({i,j} : Finset (Fin d)).card < d by omega
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
    (show ∃ k, k ∉ ({i,j} : Finset (Fin d)) from ⟨k,hk⟩)

private theorem mem_basis_closure_missing (op : Fin d ⊕ Fin d) (v : CoordinateSpace d)
    (hv : v op = 0) :
    v ∈ AddSubgroup.closure {w | ∃ k : Fin d ⊕ Fin d, k ≠ op ∧ Pi.single k (1 : ZMod 2) = w} := by
  have hsum : (∑ k : Fin d ⊕ Fin d, Pi.single k (v k)) = v := by
    funext k
    simp
  rw [← hsum]
  apply AddSubgroup.sum_mem
  intro k _
  by_cases hk : k = op
  · rw [hk,hv,Pi.single_zero]
    exact AddSubgroup.zero_mem _
  rcases zmod_two_eq_zero_or_one (v k) with h | h
  · rw [h,Pi.single_zero]
    exact AddSubgroup.zero_mem _
  · rw [h]
    exact AddSubgroup.subset_closure ⟨k,hk,rfl⟩

variable {H : Subgroup (CoordinateLinear d)}

private theorem left_root_of_levi_and_swaps (hd : 3 ≤ d)
    (hLevi : ∀ i j, i ≠ j → eichler (splitForm d) (basisE i) (basisF j) ∈ H)
    (hSwap : ∀ a b : Fin d, a ≠ b → coordinateDoubleSwap a b ∈ H) (i : Fin d) :
    IsRootCenter (splitForm d) H (basisE i) := by
  let S : Set (CoordinateSpace d) :=
    {w | ∃ k : Fin d ⊕ Fin d, k ≠ Sum.inr i ∧ Pi.single k (1 : ZMod 2) = w}
  refine IsRootCenter.of_span (fun h => ?_) (quadPlus_single _) S ?_ ?_
  · have he := congrFun h (Sum.inl i)
    simp [basisE] at he
  · rintro w ⟨k,hk,rfl⟩
    have hp : polar (splitForm d) (basisE i) (Pi.single k (1 : ZMod 2)) = 0 := by
      rw [polar_single_inl_quadPlus]
      exact Pi.single_eq_of_ne (Ne.symm hk) _
    refine ⟨hp, ?_⟩
    rcases k with j | j
    · by_cases hij : i = j
      · subst j
        rw [eichler_self_singular _ (quadPlus_single _)]
        exact H.one_mem
      obtain ⟨r,hri,hrj⟩ := exists_ne_pair hd i j
      let g := coordinateDoubleSwap i r
      have hg := hSwap i r hri.symm
      have hE : g (basisF i) = basisE i := by simp [g,coordinateSwap_basisF]
      have hF : g (basisE j) = basisE j := by simp [g,coordinateSwap_basisE,Ne.symm hij,hrj.symm]
      have hcross : eichler (splitForm d) (basisF i) (basisE j) ∈ H := by
        rw [eichler_comm_singular (quadPlus_single _) (quadPlus_single _) (by
          rw [polar_single_inr_quadPlus]; simp [hij])]
        exact hLevi j i (Ne.symm hij)
      change eichler (splitForm d) (basisE i) (basisE j) ∈ H
      rw [← hE, ← hF, ← eichler_conj (coordinateSwap_mem_orthogonal {i,r})]
      exact H.mul_mem (H.mul_mem hg hcross) (H.inv_mem hg)
    · exact hLevi i j (fun h => hk (congrArg Sum.inr h.symm))
  · intro w hw
    apply AddSubgroup.closure_mono Set.subset_union_left
    apply mem_basis_closure_missing (Sum.inr i)
    rwa [polar_single_inl_quadPlus] at hw

private theorem right_root_of_levi_and_swaps (hd : 3 ≤ d)
    (hLevi : ∀ i j, i ≠ j → eichler (splitForm d) (basisE i) (basisF j) ∈ H)
    (hSwap : ∀ a b : Fin d, a ≠ b → coordinateDoubleSwap a b ∈ H) (i : Fin d) :
    IsRootCenter (splitForm d) H (basisF i) := by
  let S : Set (CoordinateSpace d) :=
    {w | ∃ k : Fin d ⊕ Fin d, k ≠ Sum.inl i ∧ Pi.single k (1 : ZMod 2) = w}
  refine IsRootCenter.of_span (fun h => ?_) (quadPlus_single _) S ?_ ?_
  · have he := congrFun h (Sum.inr i)
    simp [basisF] at he
  · rintro w ⟨k,hk,rfl⟩
    have hp : polar (splitForm d) (basisF i) (Pi.single k (1 : ZMod 2)) = 0 := by
      rw [polar_single_inr_quadPlus]
      exact Pi.single_eq_of_ne (Ne.symm hk) _
    refine ⟨hp, ?_⟩
    rcases k with j | j
    · have hij : i ≠ j := fun h => hk (congrArg Sum.inl h.symm)
      rw [eichler_comm_singular (quadPlus_single _) (quadPlus_single _) hp]
      exact hLevi j i (Ne.symm hij)
    · by_cases hij : i = j
      · subst j
        rw [eichler_self_singular _ (quadPlus_single _)]
        exact H.one_mem
      obtain ⟨r,hri,hrj⟩ := exists_ne_pair hd i j
      let g := coordinateDoubleSwap i r
      have hg := hSwap i r hri.symm
      have hE : g (basisE i) = basisF i := by simp [g,coordinateSwap_basisE]
      have hF : g (basisF j) = basisF j := by simp [g,coordinateSwap_basisF,Ne.symm hij,hrj.symm]
      change eichler (splitForm d) (basisF i) (basisF j) ∈ H
      rw [← hE, ← hF, ← eichler_conj (coordinateSwap_mem_orthogonal {i,r})]
      exact H.mul_mem (H.mul_mem hg (hLevi i j hij)) (H.inv_mem hg)
  · intro w hw
    apply AddSubgroup.closure_mono Set.subset_union_left
    apply mem_basis_closure_missing (Sum.inl i)
    rwa [polar_single_inr_quadPlus] at hw

/-- Two opposite root centers generate the full split model. The mixed
Eichler generators are the elementary Levi matrices. -/
theorem splitOmega_le_of_levi_and_swaps (hd : 3 ≤ d)
    (hH : H ≤ TauCeti.QuadraticMap.orthogonalGroup (splitForm d))
    (hLevi : ∀ i j, i ≠ j → eichler (splitForm d) (basisE i) (basisF j) ∈ H)
    (hSwap : ∀ a b : Fin d, a ≠ b → coordinateDoubleSwap a b ∈ H) :
    splitOmega d ≤ H := by
  let i : Fin d := ⟨0,by omega⟩
  exact elementaryGroup_le_of_hypPair (nondegenerate_polarBilin_quadPlus d (ZMod 2))
    hH (plusPair (ZMod 2) i) (left_root_of_levi_and_swaps hd hLevi hSwap i)
    (right_root_of_levi_and_swaps hd hLevi hSwap i)

end
end AdditiveDichotomyRebuild.NativeBinaryGLCocycle
