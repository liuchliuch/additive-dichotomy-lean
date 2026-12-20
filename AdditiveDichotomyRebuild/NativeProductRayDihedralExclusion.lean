import AdditiveDichotomyRebuild.NativeProductRayDihedralDeficit
import AdditiveDichotomyRebuild.NativeProductRayDihedralOddMultiplicity
import AdditiveDichotomyRebuild.NativeResidualSymmetryArithmetic

/-! The actual odd dihedral degree deficit rules out an invariant
homogeneous product ray under the residual numerical degree condition. -/
namespace AdditiveDichotomyRebuild.NativeProductRayDihedral

open GateSemantics ProjectiveTower HomogeneousRayReflection TensorSquareReduction
open NativeDihedralSocleExtraction NativeProductRayDeficit NativeUnaryBootstrapAssembly
open FiniteCharacterAsymptotics FiniteCharacterMultiplicity Representation Filter
open NativeResidualSymmetryArithmetic SparseDegreeArithmetic ExceptionalThresholdStability
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem subexponential_div_two_pow {w : ℕ → ℕ} (hw : Subexponential w) :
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

/-- The selected character need only have the residual numerical
degrees when it is allowed at the actual physical width. -/
theorem no_product_ray_of_dihedral_of_degrees
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)
    (e : UnarySymmetryGroups.K G ≃* D3Perm)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ < Real.log 2)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℝ)
    (hnum :
      let L := characterLift G hf hm
      let source := sourceHypotheses G hf hm he
      ∀ χ : L →* ℂˣ, ∀ᶠ k : ℕ in atTop,
        AllowedAt (unaryCharacterRepresentation χ) (3+Fintype.card L*k) →
        NumericDegreeAlternatives P B (Module.finrank ℂ (IntertwiningMap
          (unaryCharacterRepresentation χ)
          (source.liftBulk κ (3+Fintype.card L*k)).toRepresentation))) :
    homogeneousRaySet G = ∅ := by
  let L := characterLift G hf hm
  let source := sourceHypotheses G hf hm he
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro ray hr
  obtain ⟨v,hv,_⟩ := hr
  let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 v
  have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr
    (fun hz => hv.1 (congrArg WithLp.ofLp hz))
  let u := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hz]
  have heig : CommonHomogeneousEigenray G u.ofLp := by
    change CommonHomogeneousEigenray G (((‖z‖⁻¹ : ℝ) : ℂ) • v)
    exact commonHomogeneousEigenray_smul hv (by exact_mod_cast inv_ne_zero hz)
  obtain ⟨χ,hRot,hScalar,hAllowed,hDefect⟩ :=
    native_dihedral_product_ray_character G hf hm he e heig hu κ hκ0.le
  let τ := unaryCharacterRepresentation χ
  let : IsIrreducible τ := isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
  let n (k : ℕ) := 3+Fintype.card L*k
  let w := source.discardedMultiplicity κ τ
  let d (k : ℕ) := (Module.finrank ℂ (IntertwiningMap τ
    (source.liftBulk κ (n k)).toRepresentation) : ℝ)
  have hh : 0 < Fintype.card L := Fintype.card_pos
  have hnum' : ∀ᶠ k : ℕ in atTop, NumericDegreeAlternatives P B (d k) := by
    filter_upwards [hnum χ] with k hk
    exact hk (hAllowed k).2
  have hsplit (k : ℕ) : d k = (1/6) * 2^(n k) + (-1/3 - w (n k)) := by
    have hn : Odd (n k) := by
      rw [Nat.odd_iff]
      have hm := (hAllowed k).1
      change (n k)%6 = 3 at hm
      omega
    have hc := odd_dihedral_character_multiplicity
      (nativeDihedralProjectiveEquiv G hf hm he e) (fun a : L => a.property.1)
      χ hScalar hRot hn
    have h : (Module.finrank ℂ (multiplicitySpace τ (n k)) : ℝ) =
        ((2:ℝ)^(n k)-2)/6 := by
      apply Complex.ofReal_injective
      push_cast
      exact hc
    rw [source.multiplicity_split κ τ (n k),Nat.cast_add] at h
    change w (n k) + d k = _ at h
    linarith
  have hw := ((subexponential_div_two_pow
    (source.discardedMultiplicity_subexponential κ hκ0 hκ2 τ)).comp
      (progression_tendsto 3 hh))
  have hconst : Tendsto (fun k : ℕ => (-1/3 : ℝ) / (2 : ℝ)^(n k)) atTop (𝓝 0) := by
    have hb := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (show (2:ℝ)⁻¹ < 1 by norm_num)
    simpa only [Function.comp_def,div_eq_mul_inv,inv_pow,mul_zero,n] using
      (hb.comp (progression_tendsto 3 hh)).const_mul (-1/3 : ℝ)
  have hlim : Tendsto (fun k : ℕ => (-1/3 - w (n k) : ℝ) / (2:ℝ)^(n k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,← sub_div,sub_zero,n,w] using hconst.sub hw
  exact (positive_defect_impossible P hP B 3 hh (c:=1/6) (by norm_num)
    (a := -1/3) (by norm_num) (fun k => w (n k)) (.of_forall hsplit) hlim hnum') hDefect

end
end AdditiveDichotomyRebuild.NativeProductRayDihedral
