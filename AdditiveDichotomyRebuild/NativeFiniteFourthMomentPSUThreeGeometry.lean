import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherRankOneNormalizer

/-! The literal rank-one unitary point action and its central root
subgroup provide the orbit for the odd-field fourth-moment argument. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag
open scoped Pointwise

noncomputable section
set_option maxHeartbeats 1500000

variable {p f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)

/-- The cardinal of the unitary isotropic point set is (q^3+1). -/
theorem card_unitary_three_points : Nat.card (hypIsotropicLines h 1 1) = (p^f)^3+1 := by
  classical
  let : Finite (hypIsotropicLines h 1 1) := finite_hypIsotropicLines_one h
  let : Fintype (hypIsotropicLines h 1 1) := Fintype.ofFinite _
  have hfix (u : rkOneUStar h) : u.val (zeroL h) ≠ infL h := by
    intro he
    exact zeroL_ne_infL (u.val.injective (he.trans (rkOneUStar_fix h u.property).symm))
  let φ := fun u : rkOneUStar h => (⟨u.val (zeroL h),hfix u⟩ :
    {L : hypIsotropicLines h 1 1 // L ≠ infL h})
  have hφ : Function.Bijective φ := by
    constructor
    · intro u v hu
      obtain ⟨a,b,hab,hu'⟩ := (mem_rkOneUStar h).mp u.property
      obtain ⟨c,d,hcd,hv'⟩ := (mem_rkOneUStar h).mp v.property
      have he := congrArg (fun z : {L : hypIsotropicLines h 1 1 // L ≠ infL h} =>
        (z.val : Submodule K (HypIndex 1 1 → K))) hu
      change (u.val (zeroL h) : Submodule K (HypIndex 1 1 → K)) =
        (v.val (zeroL h) : Submodule K (HypIndex 1 1 → K)) at he
      rw [← hu', ← hv', rkOneU_zeroL, rkOneU_zeroL, coe_rkPtL,coe_rkPtL] at he
      obtain ⟨rfl,rfl⟩ := eq_of_span_rkVec_eq he
      exact Subtype.ext (hu'.symm.trans hv')
    · intro L
      obtain ⟨a,b,hab,he⟩ := exists_rkPtL_eq L.val L.property
      exact ⟨⟨_,rkOneU_mem h hab⟩,Subtype.ext ((rkOneU_zeroL h hab).trans he)⟩
  have hcard := (Nat.card_congr (Equiv.ofBijective φ hφ)).symm
  rw [card_rkOneUStar, Nat.card_eq_fintype_card,
    show Fintype.card {L : hypIsotropicLines h 1 1 // L ≠ infL h} =
      Fintype.card (hypIsotropicLines h 1 1) - 1 by
      rw [Fintype.card_subtype_compl (fun L => L = infL h),Fintype.card_subtype_eq]] at hcard
  rw [Nat.card_eq_fintype_card]
  have hpos : 0 < Fintype.card (hypIsotropicLines h 1 1) :=
    Fintype.card_pos_iff.mpr ⟨infL h⟩
  omega

/-- The root center in the actual point permutation group has order (q). -/
theorem card_unitary_three_root_center : Nat.card (rkOneC h) = p^f := by
  let φ := (hypProjLineAction h 1 1).comp ((hypProj h 1 1).comp (rkOneCHomSU h))
  have hi : Function.Injective φ := by
    intro x y he
    change rkOneU h 0 x.toAdd.val (norm_zero_add_trace x.toAdd.property) =
      rkOneU h 0 y.toAdd.val (norm_zero_add_trace y.toAdd.property) at he
    exact congrArg Multiplicative.ofAdd (Subtype.ext (rkOneU_injective he).2)
  change Nat.card φ.range = p^f
  rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv]
  exact h.card_traceZero

/-- A literal torus element in the point action inverts the whole
central long-root subgroup. -/
theorem unitary_three_root_center_inversion :
    ∃ s : rkOneG h, ∀ x ∈ rkOneC h, s.val * x * s.val⁻¹ = x⁻¹ := by
  obtain ⟨t,ht⟩ := h.normHom_surjective ⟨-1,by simp⟩
  have hNorm : h.norm t = -1 := congrArg Subtype.val ht
  have ht0 : t ≠ 0 := by
    intro he
    rw [he,UnitaryFieldData.norm,map_zero,zero_mul] at hNorm
    exact neg_ne_zero.mpr one_ne_zero hNorm.symm
  let u : Kˣ := Units.mk0 t ht0
  refine ⟨⟨rkOneTElt h u,rkOneT_le_rkOneG h ⟨u,rfl⟩⟩,?_⟩
  intro x hx
  obtain ⟨b,hb,rfl⟩ := (mem_rkOneC h).mp hx
  have hNeg : -b ∈ h.traceZero := neg_mem hb
  have he : rkOneU h 0 (-b) (norm_zero_add_trace hNeg) =
      (rkOneU h 0 b (norm_zero_add_trace hb))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [rkOneU_mul]
    refine (rkOneU_congr h _ (a' := 0) (b' := 0) (by ring) (by simp)).trans
      (rkOneU_zero_zero h)
  rw [rkOneTElt_conj]
  calc
    _ = rkOneU h 0 (-b) (norm_zero_add_trace hNeg) := by
      apply rkOneU_congr h
      · simp
      · change h.norm t * b = -b
        rw [hNorm, neg_one_mul]
    _ = _ := he

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
