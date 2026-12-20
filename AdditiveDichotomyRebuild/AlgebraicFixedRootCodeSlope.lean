import AdditiveDichotomyRebuild.Reconstruction.AlgebraicDesignatedTable
import Mathlib

/-! Completeness near a positive simple root of the existing executable
rational slope certificate. No interval or accepted certificate is supplied. -/
namespace AdditiveDichotomyRebuild.AlgebraicFixedRootCodeSlope
noncomputable section
open AdditiveDichotomyReconstruction.AlgebraicHorner
open AdditiveDichotomyReconstruction.AlgebraicBisection
open AdditiveDichotomyReconstruction.AlgebraicComplexCoordinates
open AdditiveDichotomyReconstruction.AlgebraicSlopeCertificate
open AdditiveDichotomyReconstruction.AlgebraicDesignatedTable
set_option maxHeartbeats 800000
local notation "certSlope" => AdditiveDichotomyReconstruction.AlgebraicSlopeCertificate.slope

/-- Real extension of the radius computed by the rational Horner ball program. -/
def rangeRadius : List ℚ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | _ :: as, c, r => |c| * rangeRadius as c r + |evalR as c| * r + r * rangeRadius as c r

/-- Real extension of the radius computed by the divided-slope ball program. -/
def slopeRadius : List ℚ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | _ :: as, c, r => rangeRadius as c r +
      (|c| * slopeRadius as c r + |certSlope as c c| * r + r * slopeRadius as c r)

theorem range_center (p : List ℚ) (b : Ball) :
    ((range p b).center : ℝ) = evalR p (b.center : ℝ) := by
  induction p with
  | nil => simp [range, exactBall, evalR]
  | cons a as ih => simp [range, addBall, exactBall, mulBall, evalR, ih]

theorem range_radius (p : List ℚ) (b : Ball) :
    ((range p b).radius : ℝ) = rangeRadius p b.center b.radius := by
  induction p with
  | nil => simp [range, exactBall, rangeRadius]
  | cons a as ih => simp [range, addBall, exactBall, mulBall, rangeRadius, ih, range_center]

theorem slope_center (p : List ℚ) (b : Ball) :
    ((slopeRange p b).center : ℝ) = certSlope p b.center b.center := by
  induction p with
  | nil => simp [slopeRange, exactBall, AdditiveDichotomyReconstruction.AlgebraicSlopeCertificate.slope]
  | cons a as ih => simp [slopeRange, addBall, mulBall, AdditiveDichotomyReconstruction.AlgebraicSlopeCertificate.slope, ih, range_center]

theorem slope_radius (p : List ℚ) (b : Ball) :
    ((slopeRange p b).radius : ℝ) = slopeRadius p b.center b.radius := by
  induction p with
  | nil => simp [slopeRange, exactBall, slopeRadius]
  | cons a as ih => simp [slopeRange, addBall, mulBall, slopeRadius, ih,
      range_radius, slope_center]

@[simp] theorem rangeRadius_zero (p : List ℚ) (c : ℝ) : rangeRadius p c 0 = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [rangeRadius, ih]

@[simp] theorem slopeRadius_zero (p : List ℚ) (c : ℝ) : slopeRadius p c 0 = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [slopeRadius, ih]

@[fun_prop] theorem continuous_evalR (p : List ℚ) : Continuous (evalR p) := by
  simpa only [eval_polynomial] using (polynomial p).continuous

@[fun_prop] theorem continuous_slopeDiag (p : List ℚ) : Continuous (fun x => certSlope p x x) := by
  induction p with
  | nil => simpa [AdditiveDichotomyReconstruction.AlgebraicSlopeCertificate.slope] using continuous_const (y := (0 : ℝ))
  | cons a as ih =>
      change Continuous (fun x : ℝ => evalR as x + x * certSlope as x x)
      fun_prop

@[fun_prop] theorem continuous_rangeRadius (p : List ℚ) :
    Continuous (fun z : ℝ × ℝ => rangeRadius p z.1 z.2) := by
  induction p with
  | nil => simpa [rangeRadius] using continuous_const (y := (0 : ℝ))
  | cons a as ih =>
      simp only [rangeRadius]
      exact ((continuous_fst.abs.mul ih).add
        (((continuous_evalR as).comp continuous_fst).abs.mul continuous_snd)).add
          (continuous_snd.mul ih)

@[fun_prop] theorem continuous_slopeRadius (p : List ℚ) :
    Continuous (fun z : ℝ × ℝ => slopeRadius p z.1 z.2) := by
  induction p with
  | nil => simpa [slopeRadius] using continuous_const (y := (0 : ℝ))
  | cons a as ih =>
      simp only [slopeRadius]
      exact (continuous_rangeRadius as).add
        (((continuous_fst.abs.mul ih).add
          (((continuous_slopeDiag as).comp continuous_fst).abs.mul continuous_snd)).add
            (continuous_snd.mul ih))

/-- The real extension of the precise lower bound tested by `accepts`. -/
def lowerSlope (p : List ℚ) (a b : ℝ) : ℝ :=
  certSlope p ((a + b) / 2) ((a + b) / 2) -
    slopeRadius p ((a + b) / 2) (|b - a| / 2)

@[simp] theorem lowerSlope_self (p : List ℚ) (x : ℝ) : lowerSlope p x x = certSlope p x x := by
  simp [lowerSlope, show (x + x) / 2 = x by ring]

@[fun_prop] theorem continuous_lowerSlope (p : List ℚ) :
    Continuous (fun z : ℝ × ℝ => lowerSlope p z.1 z.2) := by
  unfold lowerSlope
  exact ((continuous_slopeDiag p).comp
    ((continuous_fst.add continuous_snd).div_const 2)).sub
    ((continuous_slopeRadius p).comp
      (((continuous_fst.add continuous_snd).div_const 2).prodMk
        ((continuous_snd.sub continuous_fst).abs.div_const 2)))

theorem lowerSlope_interval (p : List ℚ) (a b : ℚ) :
    lowerSlope p (a : ℝ) (b : ℝ) =
      ((slopeRange p (intervalBall (a,b))).center : ℝ) -
      ((slopeRange p (intervalBall (a,b))).radius : ℝ) := by
  rw [slope_center, slope_radius]
  simp [lowerSlope, intervalBall]

/-- Rational intervals surrounding a positive simple root eventually pass
exactly the existing slope-range positivity test. -/
theorem exists_rational_slope_interval (p : List ℚ) (x : ℝ)
    (hpos : 0 < certSlope p x x) :
    ∃ a b : ℚ, (a : ℝ) < x ∧ x < (b : ℝ) ∧
      (slopeRange p (intervalBall (a,b))).radius <
        (slopeRange p (intervalBall (a,b))).center := by
  have ho : IsOpen {z : ℝ × ℝ | 0 < lowerSlope p z.1 z.2} :=
    isOpen_lt continuous_const (continuous_lowerSlope p)
  have hx : (x,x) ∈ {z : ℝ × ℝ | 0 < lowerSlope p z.1 z.2} := by simpa using hpos
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho (x,x) hx
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (show x - ε < x by linarith)
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (show x < x + ε by linarith)
  refine ⟨a, b, ha₂, hb₁, ?_⟩
  have hab : ((a : ℝ), (b : ℝ)) ∈ Metric.ball (x,x) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha₂)]; linarith
    · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hb₁)]; linarith
  have hp := hball hab
  change 0 < lowerSlope p (a : ℝ) (b : ℝ) at hp
  rw [lowerSlope_interval] at hp
  exact_mod_cast sub_pos.mp hp


/-- The rational checker certifies positivity at every pair of points in its interval. -/
theorem slope_pos_of_test (p : List ℚ) (a b : ℚ) (hab : a ≤ b)
    (htest : (slopeRange p (intervalBall (a,b))).radius <
      (slopeRange p (intervalBall (a,b))).center)
    (u v : ℝ) (hu : u ∈ Set.Icc (a : ℝ) (b : ℝ))
    (hv : v ∈ Set.Icc (a : ℝ) (b : ℝ)) : 0 < certSlope p u v := by
  have hs := slope_contains p (intervalBall (a,b)) u v
    (interval_contains (a,b) hab u hu) (interval_contains (a,b) hab v hv)
  have ht : ((slopeRange p (intervalBall (a,b))).radius : ℝ) <
      (slopeRange p (intervalBall (a,b))).center := by exact_mod_cast htest
  have hlo := (abs_le.mp hs).1
  linarith

/-- A specified positive simple root has an accepted finite rational code.
Its semantic identification and validity are derived, not assumed. -/
theorem exists_accepted_of_positive_slope (p : List ℚ) (x : ℝ)
    (hroot : evalR p x = 0) (hpos : 0 < certSlope p x x) :
    ∃ c : RealCode, accepts c = true ∧ RealDescribes c x ∧ c.ValidFor x := by
  obtain ⟨a,b,ha,hb,htest⟩ := exists_rational_slope_interval p x hpos
  have habR : (a : ℝ) ≤ (b : ℝ) := ha.le.trans hb.le
  have hab : a ≤ b := by exact_mod_cast habR
  have hx : x ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨ha.le,hb.le⟩
  have hs₁ := slope_pos_of_test p a b hab htest x a hx ⟨le_rfl,habR⟩
  have hs₂ := slope_pos_of_test p a b hab htest x b hx ⟨habR,le_rfl⟩
  have hdiff₁ := difference p x (a : ℝ)
  have hdiff₂ := difference p x (b : ℝ)
  have hn₁ := mul_neg_of_neg_of_pos (sub_neg.mpr ha) hs₁
  have hn₂ := mul_pos (sub_pos.mpr hb) hs₂
  have he₁ : evalR p (a : ℝ) ≤ 0 := by linarith
  have he₂ : 0 ≤ evalR p (b : ℝ) := by linarith
  have hq₁ : evalQ p a ≤ 0 := by rw [← cast_evalQ] at he₁; exact_mod_cast he₁
  have hq₂ : 0 ≤ evalQ p b := by rw [← cast_evalQ] at he₂; exact_mod_cast he₂
  let c : RealCode := ⟨p,(a,b)⟩
  have hc : accepts c = true := by
    simp only [accepts, c, decide_eq_true_eq]
    exact ⟨hab,hq₁,hq₂,htest⟩
  have hd : RealDescribes c x := ⟨ha.le,hb.le, by simpa [c, eval_polynomial] using hroot⟩
  exact ⟨c,hc,hd,designated_real_valid c x hc hd⟩

end
end AdditiveDichotomyRebuild.AlgebraicFixedRootCodeSlope
