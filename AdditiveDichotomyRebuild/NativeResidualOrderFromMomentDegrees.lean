import AdditiveDichotomyRebuild.NativeResidualLargeProjectiveOrder
import AdditiveDichotomyRebuild.NativeResidualTrivialDefect

/-! Convert the large projective order witness into the original residual
contradiction using numerical degrees on one even progression. -/
namespace AdditiveDichotomyRebuild.NativeResidualOrderFromMomentDegrees

open GateSemantics ProjectiveTower TensorSquareReduction UnaryCharacterExactification
open FiniteCharacterAsymptotics FiniteCharacterMultiplicity FiniteCharacterUnaryAdapter
open NativeUnaryBootstrapAssembly NativeResidualCharacterTrace NativeProductRayDeficit
open NativeResidualSymmetryArithmetic NativeResidualLargeProjectiveOrder
open SparseDegreeArithmetic ExceptionalThresholdStability Representation Filter
open scoped Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem actual_large_trace_of_large_exact_unary_order
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (g : UnarySymmetryGroups.K G) (hg : 4 ≤ orderOf g) :
    ∃ b : characterLift G hf hm, b ∉ scalarKernel (characterLift G hf hm) ∧
      1 < |(Matrix.trace (matrix b.val)).re| := by
  let L₀ := NativeFiniteUnaryLift.lift G
  have hmem : g.val ∈ L₀.map UnarySymmetryGroups.projectivize := by
    rw [NativeFiniteUnaryLift.lift_projective_image_K hexact]
    exact g.property
  obtain ⟨u, hu, hproj⟩ := hmem
  have hd : (UnarySymmetryGroups.matrix u).det = 1 := hu.1
  have hU : 4 ≤ orderOf (UnarySymmetryGroups.projectivize u) := by
    rw [hproj, Subgroup.orderOf_coe]
    exact hg
  obtain ⟨k, hk, htrace⟩ := exists_nonscalar_power_large_trace u hd hU
  let b : characterLift G hf hm := (pullbackLiftEquiv L₀).symm ⟨u^k, L₀.pow_mem hu k⟩
  have hb : UnarySymmetryGroups.matrix (u^k) = matrix b.val :=
    (unaryUnitaryEquiv_symm_matrix (u^k)).symm
  refine ⟨b, fun hs => hk ((UnarySymmetryGroups.projectivize_eq_one_iff _).2 ?_), ?_⟩
  · obtain ⟨z, hz⟩ := (mem_scalarKernel_iff _ _).mp hs
    exact ⟨z, hb.trans hz⟩
  · rw [← hb]
    exact htrace

private theorem remainder_re_div_dim_tendsto_zero (L : Subgroup U2) [Fintype L]
    (τ : Representation ℂ L ℂ) :
    Tendsto (fun n : ℕ => (nonscalarRemainder τ n).re / (2 : ℝ)^n) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ0, hρ2, hρ⟩ := finite_lift_trace_gap L
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ ρ/2 by positivity)
    (show ρ/2 < 1 by linarith)
  have hlim' : Tendsto (fun n : ℕ => remainderConstant τ * (ρ/2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (remainderConstant τ)
  apply squeeze_zero_norm (fun n => ?_) hlim'
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n), Real.norm_eq_abs]
  calc
    _ ≤ (remainderConstant τ * ρ^n) / 2^n :=
      div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
        (nonscalarRemainder_norm_le τ n hρ)) (by positivity)
    _ = _ := by rw [mul_div_assoc, ← div_pow]

private theorem subexponential_over_dimension {w : ℕ → ℕ} (hw : Subexponential w) :
    Tendsto (fun n : ℕ => (w n : ℝ) / (2 : ℝ)^n) atTop (𝓝 0) := by
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (3/4 : ℝ) by norm_num) (show (3/4 : ℝ) < 1 by norm_num)
  refine squeeze_zero' (.of_forall (fun _ => by positivity)) ?_ hlim
  have hb : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  filter_upwards [hw (Real.log (3/2)) hb] with n hn
  have he : Real.exp (Real.log (3/2) * n) = (3/2 : ℝ)^n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (3/2 : ℝ))]
  calc
    _ ≤ (3/2 : ℝ)^n / 2^n := div_le_div_of_nonneg_right (hn.trans_eq he) (by positivity)
    _ = _ := by rw [← div_pow]; norm_num

/-- The residual numerical degree criterion rules out order at least four
in the original exact unary group. The dimensions refer to its actual
bulk multiplicity space on the even, scalar-compatible progression. -/
theorem exact_unary_order_le_three_of_trivial_multiplicity_degrees
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ < Real.log 2)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℝ)
    (hnum :
      let L := characterLift G hf hm
      let s := sourceHypotheses G hf hm hexact
      ∀ᶠ k : ℕ in atTop, NumericDegreeAlternatives P B
        (Module.finrank ℂ (IntertwiningMap (Representation.trivial ℂ L ℂ)
          (s.liftBulk κ ((2 * Fintype.card L) * k)).toRepresentation))) :
    ∀ g : UnarySymmetryGroups.K G, orderOf g ≤ 3 := by
  intro g
  by_contra! hg
  obtain ⟨b, hb, htrace⟩ := actual_large_trace_of_large_exact_unary_order G hf hm hexact g (by omega)
  let L := characterLift G hf hm
  let s := sourceHypotheses G hf hm hexact
  let τ := Representation.trivial ℂ L ℂ
  letI : IsIrreducible τ := NativeResidualTrivialDefect.trivial_isIrreducible L
  let h := 2 * Fintype.card L
  let w := s.discardedMultiplicity κ τ
  let R (k : ℕ) := (nonscalarRemainder τ (h*k)).re
  let d (k : ℕ) := (Module.finrank ℂ (IntertwiningMap τ (s.liftBulk κ (h*k)).toRepresentation) : ℝ)
  let c := (1 / Nat.card (projectiveImage L) : ℝ)
  let t := (Fintype.card L : ℝ)⁻¹
  let β := |(Matrix.trace (matrix b.val)).re|
  let : Finite (projectiveImage L) :=
    Finite.of_surjective (projectiveMap L).rangeRestrict (projectiveMap L).rangeRestrict_surjective
  have hc : 0 < c := div_pos one_pos (Nat.cast_pos.mpr (Nat.card_pos (α := projectiveImage L)))
  have ht : 0 < t := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hh : 0 < h := Nat.mul_pos (by decide) Fintype.card_pos
  have hw : Subexponential w := s.discardedMultiplicity_subexponential κ hκ0 hκ2 τ
  have hcor (k : ℕ) : t * β^(h*k) ≤ R k := by
    have he : Even (h*k) := ⟨Fintype.card L * k, by dsimp [h]; rw [mul_assoc, two_mul]⟩
    exact even_trivial_remainder_lower_bound L (characterLift_trace_re G hf hm) hb (h*k) he
  have hd (k : ℕ) : d k = c * (2 : ℝ)^(h*k) + (R k - w (h*k)) := by
    have hn : h*k = Fintype.card L * (2*k) := by dsimp [h]; ac_rfl
    have hAllowed : AllowedAt τ (h*k) := hn.symm ▸ trivial_allowedAt_card_mul L (2*k)
    have hchar := characterAverage_eq_leading_add_remainder τ hAllowed
    rw [FiniteCharacterConjugation.characterAverage_eq_multiplicity,
      s.multiplicity_split κ τ (h*k), Nat.cast_add,
      Module.finrank_self, Nat.cast_one] at hchar
    have hc' : ((w (h*k) : ℝ) : ℂ) +
        ((Module.finrank ℂ (IntertwiningMap τ (s.liftBulk κ (h*k)).toRepresentation) : ℝ) : ℂ) =
        ((c * (2 : ℝ)^(h*k) : ℝ) : ℂ) + nonscalarRemainder τ (h*k) := by
      dsimp only [c,w]
      push_cast
      exact hchar
    have hr := congrArg Complex.re hc'
    simp only [Complex.add_re, Complex.ofReal_re] at hr
    change w (h*k) + d k = c * (2 : ℝ)^(h*k) + R k at hr
    linarith
  have hRlim := (remainder_re_div_dim_tendsto_zero L τ).comp (progression_tendsto 0 hh)
  have hwlim := (subexponential_over_dimension hw).comp (progression_tendsto 0 hh)
  have hlim : Tendsto (fun k : ℕ => (R k - w (0+h*k)) / (2:ℝ)^(0+h*k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_add, ← sub_div, sub_zero, R] using hRlim.sub hwlim
  exact positive_character_correction_impossible P hP B 0 hh hc ht htrace hw
    (.of_forall (fun k => by simpa only [zero_add] using hcor k))
    (.of_forall (fun k => by simpa only [zero_add] using hd k))
    hlim hnum

/-- The trivial, one-axis and two-axis groups have traceless nonscalar
lifts. In these three cases the exact numerical criterion removes all
homogeneous product eigenrays of the original library. -/
theorem no_product_ray_of_exact_unary_exponent_two
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hExp : ∀ g : UnarySymmetryGroups.K G, g^2 = 1)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ < Real.log 2)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℝ)
    (hnum :
      let L := characterLift G hf hm
      let s := sourceHypotheses G hf hm hexact
      ∀ᶠ k : ℕ in atTop, NumericDegreeAlternatives P B
        (Module.finrank ℂ (IntertwiningMap (Representation.trivial ℂ L ℂ)
          (s.liftBulk κ (Fintype.card L*k)).toRepresentation))) :
    HomogeneousRayReflection.homogeneousRaySet G = ∅ := by
  apply NativeResidualTrivialDefect.no_product_ray_of_traceless_nonscalars
    G hf hm hexact κ hκ0 hκ2 P hP B ?_ hnum
  intro a ha
  let u := unaryUnitaryEquiv a.val
  let q := UnarySymmetryGroups.projectivize u
  have hq : q ∈ UnarySymmetryGroups.K G := by
    rw [← NativeFiniteUnaryLift.lift_projective_image_K hexact]
    exact ⟨u, a.property, rfl⟩
  have hne : q ≠ 1 := by
    intro h
    obtain ⟨z,hz⟩ := (UnarySymmetryGroups.projectivize_eq_one_iff u).mp h
    exact ha ((mem_scalarKernel_iff _ _).mpr ⟨z, hz⟩)
  have htwo : q^2 = 1 := congrArg Subtype.val (hExp ⟨q,hq⟩)
  exact projective_involution_trace_zero u hne htwo

/-- The exact multiplicity formula and an eventual discarded copy of
one finite-lift representation suffice to exclude an actual product ray. -/
theorem no_product_ray_of_full_multiplicity_and_discarded_copy
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ < Real.log 2)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (characterLift G hf hm) V) [IsIrreducible τ]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℝ)
    (r h : ℕ) (hh : 0 < h) (c a : ℝ) (hc : 0 < c) (ha : a ≤ 0)
    (hfull : ∀ᶠ k : ℕ in atTop,
      (Module.finrank ℂ (multiplicitySpace τ (r+h*k)) : ℝ) =
        c * 2^(r+h*k) + a)
    (hdefect : ∀ v : UnaryState, HomogeneousRayReflection.CommonHomogeneousEigenray G v →
      ‖WithLp.toLp 2 v‖ = 1 → ∀ᶠ k : ℕ in atTop,
      0 < (sourceHypotheses G hf hm hexact).discardedMultiplicity κ τ (r+h*k))
    (hnum : ∀ᶠ k : ℕ in atTop, NumericDegreeAlternatives P B
      (Module.finrank ℂ (IntertwiningMap τ
        ((sourceHypotheses G hf hm hexact).liftBulk κ (r+h*k)).toRepresentation))) :
    HomogeneousRayReflection.homogeneousRaySet G = ∅ := by
  let source := sourceHypotheses G hf hm hexact
  let w := source.discardedMultiplicity κ τ
  let d (k : ℕ) := (Module.finrank ℂ (IntertwiningMap τ
    (source.liftBulk κ (r+h*k)).toRepresentation) : ℝ)
  have hw : Subexponential w := source.discardedMultiplicity_subexponential κ hκ0 hκ2 τ
  have hd : ∀ᶠ k : ℕ in atTop, d k = c * 2^(r+h*k) + (a - w (r+h*k)) := by
    filter_upwards [hfull] with k hk
    rw [source.multiplicity_split κ τ (r+h*k), Nat.cast_add] at hk
    change w (r+h*k) + d k = c * 2^(r+h*k) + a at hk
    linarith
  have hwlim := (subexponential_over_dimension hw).comp (progression_tendsto r hh)
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (show (2:ℝ)⁻¹ < 1 by norm_num)
  have halim : Tendsto (fun k : ℕ => a / (2:ℝ)^(r+h*k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, inv_pow, mul_zero] using
      (hb.comp (progression_tendsto r hh)).const_mul a
  have hlim : Tendsto (fun k : ℕ => (a-w (r+h*k)) / (2:ℝ)^(r+h*k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ← sub_div, sub_zero] using halim.sub hwlim
  have hbad := positive_defect_impossible P hP B r hh hc ha (fun k => w (r+h*k)) hd hlim hnum
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro ray hray
  obtain ⟨v,hv,_⟩ := hray
  let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 v
  have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr
    (fun h => hv.1 (congrArg WithLp.ofLp h))
  let u := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hz]
  have heig : HomogeneousRayReflection.CommonHomogeneousEigenray G u.ofLp := by
    change HomogeneousRayReflection.CommonHomogeneousEigenray G (((‖z‖⁻¹ : ℝ) : ℂ) • v)
    exact HomogeneousRayReflection.commonHomogeneousEigenray_smul hv (by exact_mod_cast inv_ne_zero hz)
  exact hbad (hdefect _ heig hu)

end
end AdditiveDichotomyRebuild.NativeResidualOrderFromMomentDegrees
