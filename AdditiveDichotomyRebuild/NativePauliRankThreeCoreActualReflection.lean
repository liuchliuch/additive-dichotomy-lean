import AdditiveDichotomyRebuild.NativeParityActualRankThree
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreReductionReflection

/-! An actual trace witness for a reflection in a rank-three Pauli
quotient, with orthogonal recognition on the original label group. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace NativePauliRankThreeCore
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open QuadraticMap Module

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]

private theorem actual_hyperbolic_finrank (d : ℕ) :
    finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
  rw [Module.finrank_prod]
  simp [BinarySpace,two_mul]

private def canonicalFixedLabelsEquivKer (g : HyperbolicLinear d) :
    fixedLabels (labelAut g) ≃ (g.toLinearMap - LinearMap.id).ker where
  toFun p := ⟨p.val.toAdd, by
    apply LinearMap.mem_ker.mpr
    change g p.val.toAdd - p.val.toAdd = 0
    exact sub_eq_zero.mpr (congrArg Multiplicative.toAdd p.property)⟩
  invFun x := ⟨Multiplicative.ofAdd x.val, by
    have h := LinearMap.mem_ker.mp x.property
    change g x.val - x.val = 0 at h
    have hfixed : g x.val = x.val := sub_eq_zero.mp h
    exact congrArg Multiplicative.ofAdd hfixed⟩
  left_inv p := Subtype.ext rfl
  right_inv p := Subtype.ext rfl

/-- The trace computes displacement rank directly in the canonical
quadratic coordinates, without supplied lifts or their phases. -/
theorem canonicalLabelAction_displacement_rank_of_trace
    (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (g : Γ) (hU : FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    {r : ℕ} (hr : r ≤ 2*d)
    (ht : ‖Matrix.trace (u g : Mat ι)‖^2 = (2 : ℝ)^(2*d-r)) :
    finrank (ZMod 2) ((canonicalLabelAction s u hn g).toLinearMap - LinearMap.id).range = r := by
  let v := canonicalLabelAction s u hn g
  let D := v.toLinearMap - LinearMap.id
  have ha : RealizesAction s (u g) (labelAut v) :=
    canonicalLabelProjection_realizes s u hn g
  have he := norm_trace_sq_zero_or_fixedLabels s (u g) (labelAut v) ha hU
  have hc : Nat.card (fixedLabels (labelAut v)) = 2^finrank (ZMod 2) D.ker := by
    rw [Nat.card_congr (canonicalFixedLabelsEquivKer v),
      Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
  have hpos : 0 < (2 : ℝ)^(2*d-r) := by positivity
  have h := he.resolve_left (fun hz => hpos.ne' (ht.symm.trans hz))
  rw [ht,hc] at h
  have hnat : (2 : ℕ)^(2*d-r) = 2^finrank (ZMod 2) D.ker := by exact_mod_cast h
  have hker := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hnat
  have hdim := D.finrank_range_add_finrank_ker
  rw [actual_hyperbolic_finrank] at hdim
  change finrank (ZMod 2) D.range = r
  omega

/-- An actual element with squared trace equal to half the squared
sector dimension is a reflection on the binary labels. Moment three
then forces the full orthogonal quotient and its nonabelian simple core. -/
theorem canonical_rank_three_orthogonal_of_reflection_trace [Fintype Γ]
    {k : ℕ} (hk : 2 ≤ k) {ε : Bool}
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (g : Γ) (ht : ‖Matrix.trace (u g : Mat ι)‖^2 = (2 : ℝ)^(2*(k+1)-1)) :
    canonicalLabelQuotient s u hn = TauCeti.QuadraticMap.orthogonalGroup A ∧
      HasSimpleCore (canonicalLabelQuotient s u hn) := by
  have htrans := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k)
    hA s u hn hO hU hm
  have hnonzero (x y : HyperbolicSpace (k+1)) (hx : A x ≠ 0) (hy : A y ≠ 0) :
      ∃ a : canonicalLabelQuotient s u hn, a.val x = y := by
    have hx0 : x ≠ 0 := fun h => hx (h ▸ map_zero A)
    have hy0 : y ≠ 0 := fun h => hy (h ▸ map_zero A)
    exact htrans x y hx0 hy0 (((zero_or_one_zmod (A x)).resolve_left hx).trans
      ((zero_or_one_zmod (A y)).resolve_left hy).symm)
  have hnd := standard_quadratic_nondegenerate (by omega : 1 ≤ k) hA
  have hdim : 5 ≤ finrank (ZMod 2) (HyperbolicSpace (k+1)) := by
    rw [actual_hyperbolic_finrank]
    omega
  have h := eq_orthogonalGroup_of_rank_one_displacement hnd hdim hO hnonzero
    (g := canonicalLabelAction s u hn g) ⟨g,rfl⟩
    (canonicalLabelAction_displacement_rank_of_trace s u hn g (hU g) (by omega) ht)
  exact ⟨h,rank_three_hasSimpleCore_of_elementary hk hA
    (h.symm ▸ elementaryGroup_le_orthogonalGroup A) hO⟩

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
