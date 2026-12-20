import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherOrthogonality

/-! The nonorthogonal entry of the squared isotropic-line incidence matrix. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open Module Submodule CFSG.LinearGroups
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {p f r ε : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)
local notation "V" => (HypIndex r ε → K)
local notation "B" => hypForm h r ε
local notation "I" => hypIsotropicLines h r ε

private def commonPerpIsoLines (a b : V) :=
  {M : TotIsoSubspaces B 1 // ∀ x ∈ M.val, B a x = 0 ∧ B b x = 0}

private def commonPerpComplementEquiv (a b : V) :
    commonPerpIsoLines h a b ≃
      TotIsoSubspaces ((B).domRestrict₁₂ (pairOrth B a b) (pairOrth B a b)) 1 := by
  let W := pairOrth B a b
  have hw (x : V) : x ∈ W ↔ B a x = 0 ∧ B b x = 0 := by
    rw [Submodule.mem_orthogonalBilin]
    refine ⟨fun hx => ⟨hx a (Submodule.subset_span (by simp)),
      hx b (Submodule.subset_span (by simp))⟩,?_⟩
    intro hx y hy
    obtain ⟨u,v,rfl⟩ := Submodule.mem_span_pair.mp hy
    simp [map_smulₛₗ,LinearMap.smul_apply,hx.1,hx.2]
  refine
    { toFun := fun M => ⟨M.val.val.comap W.subtype, ?_, ?_⟩
      invFun := fun L => ⟨⟨L.val.map W.subtype, ?_, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hle : M.val.val ≤ W := fun x hx => (hw x).mpr (M.property x hx)
    rw [finrank_comap_subtype,inf_eq_left.mpr hle,M.val.property.1]
  · intro x hx y hy
    exact M.val.property.2 x.val hx y.val hy
  · rw [← (Submodule.equivMapOfInjective W.subtype W.injective_subtype L.val).finrank_eq,
      L.property.1]
  · rintro x ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩
    exact L.property.2 u hu v hv
  · rintro x ⟨u,hu,rfl⟩
    exact (hw u.val).mp u.property
  · intro M
    apply Subtype.ext
    apply Subtype.ext
    change (M.val.val.comap W.subtype).map W.subtype = M.val.val
    have hle : M.val.val ≤ W := fun x hx => (hw x).mpr (M.property x hx)
    rw [Submodule.map_comap_subtype,inf_eq_right.mpr hle]
  · intro L
    apply Subtype.ext
    exact Submodule.comap_map_eq_of_injective W.injective_subtype L.val

/-- Nonorthogonal isotropic lines form a hyperbolic plane. Their common
perpendicular points are the isotropic lines in its nondegenerate complement. -/
theorem card_common_perp_of_not_orth (hr : 2 ≤ r) {L M : I} (hLM : ¬ LineOrth h L M) :
    (Nat.card {U : I // LineOrth h L U ∧ LineOrth h M U} : ℤ) *
        (((p^f : ℕ) : ℤ)^2-1) =
      ((((p^f : ℕ) : ℤ)^(2*r+ε-2))-(-1)^(2*r+ε-2)) *
        ((((p^f : ℕ) : ℤ)^(2*r+ε-3))-(-1)^(2*r+ε-3)) := by
  obtain ⟨a,ha₀,haa,hLa⟩ := exists_eq_span_of_mem_hypIsotropicLines h L.property
  obtain ⟨b,hb₀,hbb,hMb⟩ := exists_eq_span_of_mem_hypIsotropicLines h M.property
  have hab : B a b ≠ 0 := by
    intro hz
    apply hLM
    rw [show LineOrth h L M ↔ SubOrtho B (K ∙ a) (K ∙ b) by
      unfold LineOrth
      rw [hLa,hMb],subOrtho_span_left_iff h]
    intro y hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [hz]
  let b' := (B a b)⁻¹ • b
  have hab' : B a b' = 1 := by
    change B a ((B a b)⁻¹ • b) = 1
    simp [hab,smul_eq_mul]
  have hb'b' : B b' b' = 0 := by simp [b',hbb,map_smulₛₗ,LinearMap.smul_apply]
  have hMb' : M.val = K ∙ b' := by
    rw [hMb]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hab)) b).symm
  have hB := hypForm_isSymm h (r := r) (ε := ε)
  have hBl := hypForm_separatingLeft h (r := r) (ε := ε)
  obtain ⟨-, -, -, hUsep, hUdim⟩ :=
    (hermitian_hyperbolic_splitting h hB hBl ha₀ haa).2 b' hab' hb'b'
  let e : {U : I // LineOrth h L U ∧ LineOrth h M U} ≃ commonPerpIsoLines h a b' :=
    (hypLinesEquiv h).subtypeEquiv fun U => by
      change (SubOrtho B L.val U.val ∧ SubOrtho B M.val U.val) ↔ _
      rw [hLa,hMb',subOrtho_span_left_iff h,subOrtho_span_left_iff h]
      exact ⟨fun H x hx => ⟨H.1 x hx,H.2 x hx⟩,fun H => ⟨fun x hx => (H x hx).1,
        fun x hx => (H x hx).2⟩⟩
  rw [Nat.card_congr (e.trans (commonPerpComplementEquiv h a b'))]
  have hUdim' : finrank K (pairOrth B a b') = 2*r+ε-2 := by
    rw [hUdim,finrank_hypIndex_fun]
  simpa only [show 2*r+ε-2-1=2*r+ε-3 by omega] using
    card_isoLines_mul h (hB.domRestrict _) hUsep hUdim' (by omega)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
