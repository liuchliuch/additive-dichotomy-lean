import AdditiveDichotomyRebuild.NativeProductRayDeficit
import AdditiveDichotomyRebuild.NativeResidualSymmetryArithmetic

/-! The trace-zero cases of the product-ray exclusion use the actual
trivial multiplicity of the finite unary lift and its discarded Hom space. -/
namespace AdditiveDichotomyRebuild.NativeResidualTrivialDefect

open GateSemantics ProjectiveTower HomogeneousRayReflection TensorSquareReduction
open FiniteCharacterAsymptotics FiniteCharacterMultiplicity FiniteCharacterConjugation
open NativeUnaryBootstrapAssembly NativeProductRayDeficit ExceptionalThresholdStability
open SparseDegreeArithmetic NativeResidualSymmetryArithmetic
open Representation Filter
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem trivial_isIrreducible (L : Type*) [Group L] :
    IsIrreducible (Representation.trivial ℂ L ℂ) := by
  let : IsSimpleOrder (Submodule ℂ ℂ) := inferInstance
  let : Nontrivial (Subrepresentation (Representation.trivial ℂ L ℂ)) :=
    ⟨⟨⊥,⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro P hP
  apply Subrepresentation.toSubmodule_injective
  exact (eq_bot_or_eq_top P.toSubmodule).resolve_left
    (fun h => hP (Subrepresentation.toSubmodule_injective h))

theorem full_trivial_multiplicity_of_trace_zero (L : Subgroup U2) [Fintype L] (k : ℕ)
    (hk : 0 < k) (hzero : ∀ a : L, a ∉ scalarKernel L → Matrix.trace (matrix a.val) = 0) :
    (Module.finrank ℂ (multiplicitySpace (Representation.trivial ℂ L ℂ)
      (Fintype.card L * k)) : ℝ) =
      (1 / Nat.card (projectiveImage L) : ℝ) * 2 ^ (Fintype.card L * k) := by
  classical
  let τ := Representation.trivial ℂ L ℂ
  let n := Fintype.card L * k
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos Fintype.card_pos hk)
  have hr : nonscalarRemainder τ n = 0 := by
    unfold nonscalarRemainder
    rw [Finset.sum_eq_zero, mul_zero]
    intro a ha
    rw [hzero a (Finset.mem_filter.mp ha).2, zero_pow hn, mul_zero]
  have hc := characterAverage_eq_leading_add_remainder τ (trivial_allowedAt_card_mul L k)
  rw [characterAverage_eq_multiplicity, hr, add_zero, Module.finrank_self, Nat.cast_one] at hc
  apply Complex.ofReal_injective
  push_cast
  exact hc

private theorem subexponential_div_two_pow {w : ℕ → ℕ} (hw : Subexponential w) :
    Tendsto (fun n : ℕ => (w n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have hb : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (3 / 4 : ℝ) < 1 by norm_num)
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ hlim
  filter_upwards [hw (Real.log (3 / 2)) hb] with n hn
  have he : Real.exp (Real.log (3 / 2) * n) = (3 / 2 : ℝ) ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (3 / 2 : ℝ))]
  calc
    _ ≤ (3 / 2 : ℝ) ^ n / 2 ^ n :=
      div_le_div_of_nonneg_right (hn.trans_eq he) (by positivity)
    _ = (3 / 4 : ℝ) ^ n := by rw [← div_pow]; norm_num

theorem no_product_ray_of_traceless_nonscalars
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)
    (κ : ℝ) (hκpos : 0 < κ) (hκ : κ < Real.log 2)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℝ)
    (hzero : ∀ a : characterLift G hf hm, a ∉ scalarKernel (characterLift G hf hm) →
      Matrix.trace (matrix a.val) = 0)
    (hnum :
      let L := characterLift G hf hm
      let source := sourceHypotheses G hf hm he
      ∀ᶠ k : ℕ in atTop, NumericDegreeAlternatives P B
        (Module.finrank ℂ (IntertwiningMap (Representation.trivial ℂ L ℂ)
          (source.liftBulk κ (Fintype.card L * k)).toRepresentation))) :
    homogeneousRaySet G = ∅ := by
  let L := characterLift G hf hm
  let source := sourceHypotheses G hf hm he
  let τ := Representation.trivial ℂ L ℂ
  let w := source.discardedMultiplicity κ τ
  let d (k : ℕ) := (Module.finrank ℂ
    (IntertwiningMap τ (source.liftBulk κ (Fintype.card L * k)).toRepresentation) : ℝ)
  let c := (1 / Nat.card (projectiveImage L) : ℝ)
  let : IsIrreducible τ := trivial_isIrreducible L
  let : Finite (projectiveImage L) :=
    Finite.of_surjective (projectiveMap L).rangeRestrict (projectiveMap L).rangeRestrict_surjective
  have hw : Subexponential w := source.discardedMultiplicity_subexponential κ hκpos hκ τ
  have hc : 0 < c :=
    div_pos one_pos (Nat.cast_pos.mpr (Nat.card_pos (α := projectiveImage L)))
  have hcard : 0 < Fintype.card L := Fintype.card_pos
  have hd : ∀ᶠ k in atTop, d k = c * (2 : ℝ) ^ (0 + Fintype.card L * k) + (0 - w
      (0 + Fintype.card L * k)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hfull := full_trivial_multiplicity_of_trace_zero L k hk hzero
    have hs := source.multiplicity_split κ τ (Fintype.card L * k)
    rw [hs, Nat.cast_add] at hfull
    simp only [zero_add, zero_sub]
    change _ = _ at hfull
    change d k = c * (2 : ℝ) ^ (Fintype.card L * k) - w (Fintype.card L * k)
    linarith only [hfull]
  have hlim := ((subexponential_div_two_pow hw).comp (progression_tendsto 0 hcard)).neg
  have hlim' : Tendsto (fun k => (0 - w (0 + Fintype.card L * k) : ℝ) /
      (2 : ℝ) ^ (0 + Fintype.card L * k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_sub, neg_div, neg_zero] using hlim
  have hbad := positive_defect_impossible P hP B 0 hcard hc (a := 0) le_rfl
    (fun k => w (0 + Fintype.card L * k)) hd hlim' hnum
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨v,hv,_⟩ := hr
  let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 v
  have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr
    (fun hz => hv.1 (congrArg WithLp.ofLp hz))
  let u := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, hz]
  have hueig : CommonHomogeneousEigenray G u.ofLp := by
    change CommonHomogeneousEigenray G (((‖z‖⁻¹ : ℝ) : ℂ) • v)
    exact commonHomogeneousEigenray_smul hv (by exact_mod_cast inv_ne_zero hz)
  exact hbad (by simpa only [zero_add] using
    (eventually_trivial_discardedMultiplicity_pos G hf hm he hueig hu κ hκpos.le))

end
end AdditiveDichotomyRebuild.NativeResidualTrivialDefect
