import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalBinaryAdjacentRoot
import CFSG.ClassicalGroups.Orthogonal.RootGroupStabilizer

/-! A binary orthogonal tail moves an ordered pair of distinct nonzero
vectors through two independent patches of quadratic level sets. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open NativeFiniteFourthMomentEvenOrthogonalWeights

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K T : Type} [Field K] [Finite K] [CharP K 2]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T] {Q : QuadraticForm K T}

private theorem field_two_eq_zero_or_one (hK : Nat.card K = 2) (b : K) : b = 0 ∨ b = 1 := by
  by_cases hb : b = 0
  · exact Or.inl hb
  · obtain ⟨u,_,hu⟩ := (Nat.card_eq_two_iff' (0 : K)).mp hK
    exact Or.inr ((hu b hb).trans (hu 1 one_ne_zero).symm)

private theorem exists_singular_orthogonal_mark
    (hK : Nat.card K = 2) (hQ : (polarBilin Q).Nondegenerate) (hn : 5 ≤ finrank K T)
    {x y : T} (hy : y ≠ 0) (hxy : x ≠ y) :
    ∃ u : T, Q u = 0 ∧ polar Q x u = 0 ∧ polar Q y u = 1 := by
  have hy' : y ∉ Submodule.span K {x} := by
    intro h
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp h
    rcases field_two_eq_zero_or_one hK b with rfl | rfl
    · exact hy (by simpa only [zero_smul] using hb.symm)
    · exact hxy (by simpa only [one_smul] using hb)
  obtain ⟨w,hw,hw'⟩ := exists_polar_ne_zero_of_not_mem hQ hy'
  have hxw : polar Q x w = 0 := mem_orth_span_single_iff.mp hw
  have hyw : polar Q y w = 1 := (field_two_eq_zero_or_one hK _).resolve_left hw'
  let N := Submodule.span K ({x,y} : Set T)
  let W := LinearMap.BilinForm.orthogonal (polarBilin Q) N
  by_contra! he
  have hqw : Q w = 1 := (field_two_eq_zero_or_one hK _).resolve_left (fun h => he w h hxw hyw)
  have hlin (u : T) (hu : u ∈ W) : Q u = polar Q w u := by
    obtain ⟨hxu,hyu⟩ := mem_orth_span_pair_iff.mp hu
    have hnx : polar Q x (w+u) = 0 := by rw [polar_add_right,hxw,hxu,add_zero]
    have hny : polar Q y (w+u) = 1 := by rw [polar_add_right,hyw,hyu,add_zero]
    have hqwu : Q (w+u) = 1 :=
      (field_two_eq_zero_or_one hK _).resolve_left (fun h => he (w+u) h hnx hny)
    rw [QuadraticMap.map_add Q,hqw,add_assoc] at hqwu
    have hzero : Q u + polar Q w u = 0 := add_left_cancel (hqwu.trans (add_zero 1).symm)
    exact (eq_neg_of_add_eq_zero_left hzero).trans (CharTwo.neg_eq _)
  obtain ⟨u,hu,v,hv,huv⟩ := exists_polar_ne_zero_of_finrank hQ (finrank_span_pair_le x y) hn
  have h := hlin (u+v) (W.add_mem hu hv)
  rw [QuadraticMap.map_add Q,hlin u hu,hlin v hv,polar_add_right] at h
  exact huv (add_left_cancel (h.trans (add_zero _).symm))

/-- An injectively parameterized subset of the ordered-pair orbit, of
size at least two to the power twice the dimension minus five. -/
theorem binary_ordered_pair_orbit_patch
    (hK : Nat.card K = 2) (hQ : (polarBilin Q).Nondegenerate) (hn : 5 ≤ finrank K T)
    {L L' : HypPair Q} (hLL' : L.Orth L') {x y : T}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ∃ (I : Type) (_ : Finite I) (g : I → Gom Q),
      2^(2*finrank K T-5) ≤ Nat.card I ∧
      Function.Injective (fun i => ((g i).app x,(g i).app y)) := by
  classical
  obtain ⟨u,hu,hxu,hyu⟩ := exists_singular_orthogonal_mark hK hQ hn hy hxy
  let A := Submodule.span K ({x,u,y} : Set T)
  let W := LinearMap.BilinForm.orthogonal (polarBilin Q) A
  have hxA : x ∈ A := Submodule.subset_span (by simp)
  have huA : u ∈ A := Submodule.subset_span (by simp)
  have hyA : y ∈ A := Submodule.subset_span (by simp)
  have hA : finrank K A ≤ 3 := by
    have h := finrank_span_finset_le_card (R := K) ({x,u,y} : Finset T)
    change finrank K (Submodule.span K (({x,u,y} : Finset T) : Set T)) ≤ _ at h
    rw [show (({x,u,y} : Finset T) : Set T) = {x,u,y} by simp] at h
    have hc : ({x,u,y} : Finset T).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by
        have h' := Finset.card_le_two (a := u) (b := y)
        omega)
    exact h.trans hc
  have hnW : finrank K T-3 ≤ finrank K W := by
    rw [show finrank K W = finrank K T - finrank K A from
      LinearMap.BilinForm.finrank_orthogonal hQ A]
    omega
  have hwX (w : W) : polar Q x (w : T) = 0 := (mem_orth_iff.mp w.property) _ hxA
  have hwU (w : W) : polar Q u (w : T) = 0 := (mem_orth_iff.mp w.property) _ huA
  have hwY (w : W) : polar Q y (w : T) = 0 := (mem_orth_iff.mp w.property) _ hyA
  let b (w : W) := Eom Q u (w : T)
  have hb (w : W) : (b w).app x = x :=
    eichler_apply_of_polar_eq_zero hxu (hwX w)
  have hbY (w : W) : (b w).app y = y+(w : T)-Q (w : T) • u := by
    rw [show (b w).app y = eichler Q u (w : T) y from rfl,eichler_apply hu (hwU w),
      hyu,hwY,one_smul,mul_one,zero_add]
  have hbInj : Function.Injective (fun w : W => (b w).app y) := by
    intro w w' h
    change (b w).app y = (b w').app y at h
    rw [hbY w,hbY w'] at h
    have hQw : Q (w : T) = Q (w' : T) := by
      have hh := congrArg (polar Q y) h
      simp only [polar_sub_right,polar_add_right,hwY,polar_smul_right_eq,hyu,mul_one,add_zero] at hh
      exact sub_right_injective hh
    rw [hQw] at h
    exact Subtype.ext (add_left_cancel (sub_left_injective h))
  let p (w : L.perp) := levelPatch Q L (Q x) (1,w)
  have hp₀ (w : L.perp) : p w ≠ 0 := by
    intro h
    have hh := polar_levelPatch Q L (Q x) (1,w)
    change polar Q L.f (p w) = 1 at hh
    rw [h,polar_zero_right] at hh
    exact zero_ne_one hh
  have hpI : Function.Injective p := fun w w' he =>
    congrArg Prod.snd (levelPatch_injective Q L (Q x) he)
  have hmove (w : L.perp) : ∃ a : Gom Q, a.app x = p w := by
    obtain ⟨a,ha,hm⟩ := exists_mem_elementaryGroup_apply_eq hQ hLL' hx (hp₀ w)
      (levelPatch_value Q L (Q x) (1,w)).symm
    exact ⟨⟨a,ha⟩,hm⟩
  choose a ha using hmove
  letI : Finite T := Module.finite_of_finite K
  refine ⟨L.perp × W,inferInstance,fun i => a i.1 * b i.2,?_,?_⟩
  · rw [Nat.card_prod,Module.natCard_eq_pow_finrank (K := K) (V := L.perp),
      Module.natCard_eq_pow_finrank (K := K) (V := W),hK,← pow_add]
    have hP := L.finrank_perp_add_two_of_polar
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rintro ⟨v,w⟩ ⟨v',w'⟩ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change (a v*b w).app x = (a v'*b w').app x at h₁
    simp only [Gom.app_mul,hb,ha] at h₁
    obtain rfl := hpI h₁
    change (a v*b w).app y = (a v*b w').app y at h₂
    rw [Gom.app_mul,Gom.app_mul] at h₂
    have hw' := hbInj ((a v).val.injective h₂)
    exact Prod.ext rfl hw'

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
