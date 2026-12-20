import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherOrthogonality
import Mathlib.Tactic

/-! Cardinalities for the adjacency algebra of the actual binary unitary
polar space, with orthogonality including the diagonal. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.ClassicalGroups.UnitaryFlag CFSG.LinearGroups
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open Module
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {r ε : ℕ}

abbrev UnitaryLines (h : UnitaryFieldData 2 1 K) (r ε : ℕ) :=
  hypIsotropicLines h r ε

theorem unitary_lineOrth_comm (h : UnitaryFieldData 2 1 K)
    (L M : UnitaryLines h r ε) : LineOrth h L M ↔ LineOrth h M L := by
  have hB := hypForm_isSymm (r := r) (ε := ε) h
  constructor <;> intro hor x hx y hy
  all_goals
    rw [← hB.eq y x, hor y hy x hx, map_zero]

/-- A line orthogonal to two nonorthogonal isotropic lines is a line in
their nondegenerate hyperbolic-plane complement. -/
theorem unitaryLines_card_common_of_not_orth (h : UnitaryFieldData 2 1 K) (hr : 2 ≤ r)
    {L M : UnitaryLines h r ε} (hLM : ¬ LineOrth h L M) :
    (Nat.card {T : UnitaryLines h r ε // LineOrth h L T ∧ LineOrth h T M} : ℤ) * 3 =
      ((2 : ℤ) ^ (2*r+ε-2) - (-1) ^ (2*r+ε-2)) *
        ((2 : ℤ) ^ (2*r+ε-3) - (-1) ^ (2*r+ε-3)) := by
  let B := hypForm h r ε
  have hB := hypForm_isSymm (r := r) (ε := ε) h
  have hBl := hypForm_separatingLeft (r := r) (ε := ε) h
  obtain ⟨a, ha0, haa, hLa⟩ := exists_eq_span_of_mem_hypIsotropicLines h L.2
  obtain ⟨c, hc0, hcc, hMc⟩ := exists_eq_span_of_mem_hypIsotropicLines h M.2
  have hac : B a c ≠ 0 := by
    intro heq
    apply hLM
    change SubOrtho B (L : Submodule K (HypIndex r ε → K)) M
    rw [hLa, hMc]
    exact (orth_span_iff a c).2 heq
  let b := (B a c)⁻¹ • c
  have hM' : (M : Submodule K (HypIndex r ε → K)) = K ∙ b := by
    rw [hMc]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hac)) c).symm
  have hab : B a b = 1 := by
    simp only [b, map_smul, smul_eq_mul, inv_mul_cancel₀ hac]
  have hbb : B b b = 0 := by
    change B ((B a c)⁻¹ • c) ((B a c)⁻¹ • c) = 0
    simp [show B c c = 0 from hcc]
  let U := pairOrth B a b
  obtain ⟨-, -, -, hUsep, hUdim⟩ := (hermitian_hyperbolic_splitting h hB hBl ha0 haa).2 b hab hbb
  have hU (T : UnitaryLines h r ε) :
      LineOrth h L T ∧ LineOrth h T M ↔ (T : Submodule K (HypIndex r ε → K)) ≤ U := by
    rw [unitary_lineOrth_comm h T M]
    change SubOrtho B (L : Submodule K (HypIndex r ε → K)) T ∧
      SubOrtho B (M : Submodule K (HypIndex r ε → K)) T ↔ _
    rw [hLa, hM', subOrtho_span_left_iff h, subOrtho_span_left_iff h]
    constructor
    · rintro ⟨h₁, h₂⟩ y hy
      refine Submodule.mem_orthogonalBilin.mpr ?_
      intro x hx
      have hker : Submodule.span K {a,b} ≤ LinearMap.ker (B.flip y) := by
        apply Submodule.span_le.mpr
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact h₁ y hy
        · have hz' : z = b := Set.mem_singleton_iff.mp hz
          subst z
          exact h₂ y hy
      exact hker hx
    · intro ht
      exact ⟨fun y hy => (Submodule.mem_orthogonalBilin.mp (ht hy)) a (Submodule.subset_span (by simp)),
        fun y hy => (Submodule.mem_orthogonalBilin.mp (ht hy)) b (Submodule.subset_span (by simp))⟩
  let toU : {T : UnitaryLines h r ε // (T : Submodule K (HypIndex r ε → K)) ≤ U} →
      TotIsoSubspaces (B.domRestrict₁₂ U U) 1 := fun T => by
    refine ⟨(T.1 : Submodule K (HypIndex r ε → K)).comap U.subtype, ?_, ?_⟩
    · rw [finrank_comap_subtype, inf_eq_left.mpr T.2]
      exact T.1.prop.1
    · intro x hx y hy
      exact (lineOrth_self h T.1) x.val hx y.val hy
  let fromU : TotIsoSubspaces (B.domRestrict₁₂ U U) 1 →
      {T : UnitaryLines h r ε // (T : Submodule K (HypIndex r ε → K)) ≤ U} := fun S => by
    refine ⟨⟨S.1.map U.subtype, ?_, ?_⟩, Submodule.map_subtype_le U S.1⟩
    · rw [← (Submodule.equivMapOfInjective U.subtype U.injective_subtype S.1).finrank_eq]
      exact S.2.1
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hx
      have hSt : ∀ a ∈ S.1, ∀ b ∈ S.1, (B.domRestrict₁₂ U U) a b = 0 := S.2.2
      exact hSt t ht t ht
  let eqU : {T : UnitaryLines h r ε // (T : Submodule K (HypIndex r ε → K)) ≤ U} ≃
      TotIsoSubspaces (B.domRestrict₁₂ U U) 1 :=
    { toFun := toU
      invFun := fromU
      left_inv := fun T => Subtype.ext (Subtype.ext (by
        change ((T.1 : Submodule K (HypIndex r ε → K)).comap U.subtype).map U.subtype = T.1.val
        rw [Submodule.map_comap_subtype, inf_eq_right.mpr T.2]))
      right_inv := fun S => Subtype.ext (Submodule.comap_map_eq_of_injective U.injective_subtype S.1) }
  rw [Nat.card_congr (Equiv.subtypeEquivRight hU), Nat.card_congr eqU]
  have hc := card_isoLines_mul h (hB.domRestrict U) hUsep
    (m := 2*r+ε-2) (by rw [hUdim, finrank_hypIndex_fun]) (by omega)
  rw [show 2*r+ε-2-1 = 2*r+ε-3 by omega] at hc
  norm_num at hc
  exact hc

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
