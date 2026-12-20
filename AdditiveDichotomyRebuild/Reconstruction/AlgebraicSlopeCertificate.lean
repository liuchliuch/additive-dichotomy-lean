import AdditiveDichotomyRebuild.Reconstruction.AlgebraicComplexCoordinates

/-! A sufficient rational test for isolating a real root. Rational ball
arithmetic encloses all divided differences on the proposed interval. A
positive lower bound on the slopes together with the endpoint signs certifies
exactly one root. Failure of the test is inconclusive. -/
namespace AdditiveDichotomyReconstruction.AlgebraicSlopeCertificate
open AdditiveDichotomyReconstruction.AlgebraicHorner
open AdditiveDichotomyReconstruction.AlgebraicBisection
open AdditiveDichotomyReconstruction.AlgebraicIsolatedRoot
open AdditiveDichotomyReconstruction.AlgebraicComplexCoordinates

structure Ball where
  center : ℚ
  radius : ℚ
  nonneg : 0 ≤ radius

def Ball.Contains (b : Ball) (x : ℝ) : Prop :=
  |x - (b.center : ℝ)| ≤ (b.radius : ℝ)

def exactBall (q : ℚ) : Ball := ⟨q, 0, le_rfl⟩
def addBall (a b : Ball) : Ball :=
  ⟨a.center + b.center, a.radius + b.radius, add_nonneg a.nonneg b.nonneg⟩
def mulBall (a b : Ball) : Ball :=
  ⟨a.center * b.center,
   |a.center| * b.radius + |b.center| * a.radius + a.radius * b.radius,
   add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) b.nonneg)
     (mul_nonneg (abs_nonneg _) a.nonneg)) (mul_nonneg a.nonneg b.nonneg)⟩

theorem exact_contains (q : ℚ) : (exactBall q).Contains (q : ℝ) := by
  simp [Ball.Contains, exactBall]

theorem add_contains (a b : Ball) (x y : ℝ)
    (hx : a.Contains x) (hy : b.Contains y) :
    (addBall a b).Contains (x + y) := by
  dsimp [Ball.Contains] at *
  dsimp [addBall]
  push_cast
  calc
    |x + y - ((a.center : ℝ) + b.center)| =
        |(x - a.center) + (y - b.center)| := by congr 1; ring
    _ ≤ |x - a.center| + |y - b.center| := abs_add_le _ _
    _ ≤ _ := add_le_add hx hy

theorem mul_contains (a b : Ball) (x y : ℝ)
    (hx : a.Contains x) (hy : b.Contains y) :
    (mulBall a b).Contains (x * y) := by
  have ha : (0 : ℝ) ≤ a.radius := by exact_mod_cast a.nonneg
  have hb : (0 : ℝ) ≤ b.radius := by exact_mod_cast b.nonneg
  dsimp [Ball.Contains] at *
  dsimp [mulBall]
  push_cast
  calc
    |x * y - (a.center : ℝ) * b.center| =
        |(a.center : ℝ) * (y - b.center) +
          (b.center : ℝ) * (x - a.center) +
          (x - a.center) * (y - b.center)| := by congr 1; ring
    _ ≤ |(a.center : ℝ) * (y - b.center)| +
        |(b.center : ℝ) * (x - a.center)| +
        |(x - a.center) * (y - b.center)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [abs_mul]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
        (mul_le_mul hx hy (abs_nonneg _) ha)

/-- Horner interval arithmetic, evaluated entirely over rationals. -/
def range (p : List ℚ) (b : Ball) : Ball :=
  match p with
  | [] => exactBall 0
  | a :: as => addBall (exactBall a) (mulBall b (range as b))

theorem range_contains (p : List ℚ) (b : Ball) (x : ℝ)
    (hx : b.Contains x) : (range p b).Contains (evalR p x) := by
  induction p with
  | nil => simpa [range, evalR] using exact_contains 0
  | cons a as ih =>
      exact add_contains _ _ _ _ (exact_contains a)
        (mul_contains _ _ _ _ hx ih)

/-- The divided difference without division, including coincident arguments. -/
def slope (p : List ℚ) (x y : ℝ) : ℝ :=
  match p with
  | [] => 0
  | _ :: as => evalR as x + y * slope as x y

theorem difference (p : List ℚ) (x y : ℝ) :
    evalR p y - evalR p x = (y - x) * slope p x y := by
  induction p with
  | nil => simp [evalR, slope]
  | cons a as ih =>
      dsimp [evalR, slope]
      linear_combination y * ih

def slopeRange (p : List ℚ) (b : Ball) : Ball :=
  match p with
  | [] => exactBall 0
  | _ :: as => addBall (range as b) (mulBall b (slopeRange as b))

theorem slope_contains (p : List ℚ) (b : Ball) (x y : ℝ)
    (hx : b.Contains x) (hy : b.Contains y) :
    (slopeRange p b).Contains (slope p x y) := by
  induction p with
  | nil => simpa [slopeRange, slope] using exact_contains 0
  | cons a as ih =>
      exact add_contains _ _ _ _ (range_contains as b x hx)
        (mul_contains _ _ _ _ hy ih)

/-- The interval radius is nonnegative even on malformed inputs. The checker
separately rejects reversed endpoints. -/
def intervalBall (I : Interval) : Ball :=
  ⟨(I.1 + I.2) / 2, |I.2 - I.1| / 2, div_nonneg (abs_nonneg _) (by norm_num)⟩

theorem interval_contains (I : Interval) (h : I.1 ≤ I.2) (x : ℝ)
    (hx : x ∈ Set.Icc (I.1 : ℝ) (I.2 : ℝ)) : (intervalBall I).Contains x := by
  have hq : 0 ≤ I.2 - I.1 := sub_nonneg.mpr h
  dsimp [Ball.Contains, intervalBall]
  rw [abs_of_nonneg hq]
  push_cast
  exact abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩

/-- Decidable, executable acceptance condition. No real oracle or supplied
uniqueness proof is part of the input. -/
def accepts (c : RealCode) : Bool :=
  decide (c.interval.1 ≤ c.interval.2 ∧
    evalQ c.coefficients c.interval.1 ≤ 0 ∧
    0 ≤ evalQ c.coefficients c.interval.2 ∧
    (slopeRange c.coefficients (intervalBall c.interval)).radius <
      (slopeRange c.coefficients (intervalBall c.interval)).center)

theorem accepts_sound (c : RealCode) (h : accepts c = true) :
    ∃ x : ℝ, c.ValidFor x := by
  have hc : c.interval.1 ≤ c.interval.2 ∧
      evalQ c.coefficients c.interval.1 ≤ 0 ∧
      0 ≤ evalQ c.coefficients c.interval.2 ∧
      (slopeRange c.coefficients (intervalBall c.interval)).radius <
        (slopeRange c.coefficients (intervalBall c.interval)).center := by
    simpa only [accepts, decide_eq_true_eq] using h
  have hb : bracket c.coefficients c.interval := ⟨hc.1, hc.2.1, hc.2.2.1⟩
  have hm : StrictMonoOn (fun x : ℝ => (polynomial c.coefficients).eval x)
      (Set.Icc (c.interval.1 : ℝ) (c.interval.2 : ℝ)) := by
    intro x hx y hy hxy
    have hs := slope_contains c.coefficients (intervalBall c.interval) x y
      (interval_contains _ hc.1 x hx) (interval_contains _ hc.1 y hy)
    have hp : ((slopeRange c.coefficients (intervalBall c.interval)).radius : ℝ) <
        (slopeRange c.coefficients (intervalBall c.interval)).center := by
      exact_mod_cast hc.2.2.2
    have hpos : 0 < slope c.coefficients x y := by
      have hlo := (abs_le.mp hs).1
      linarith
    change (polynomial c.coefficients).eval x < (polynomial c.coefficients).eval y
    rw [eval_polynomial, eval_polynomial]
    have hd := difference c.coefficients x y
    have hm := mul_pos (sub_pos.mpr hxy) hpos
    linarith
  obtain ⟨x, hx⟩ := isolates_of_strictMonoOn c.coefficients c.interval hb hm
  exact ⟨x, hb, hx⟩

/-- Both coordinate checks use finite rational data only. This does not check
that the resulting complex number is a root of a separate gate polynomial. -/
def acceptsComplex (c : ComplexCode) : Bool :=
  accepts c.realCode && accepts c.imagCode

theorem acceptsComplex_sound (c : ComplexCode) (h : acceptsComplex c = true) :
    ∃ z : ℂ, c.ValidFor z := by
  have hc : accepts c.realCode = true ∧ accepts c.imagCode = true := by
    simpa only [acceptsComplex, Bool.and_eq_true] using h
  obtain ⟨x, hx⟩ := accepts_sound c.realCode hc.1
  obtain ⟨y, hy⟩ := accepts_sound c.imagCode hc.2
  refine ⟨⟨x, y⟩, ?_⟩
  exact ⟨hx, hy⟩

end AdditiveDichotomyReconstruction.AlgebraicSlopeCertificate
