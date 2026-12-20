import AdditiveDichotomyRebuild.MixtureSamplerBridge

/-!
# Finite dyadic sampling and distributional error

Rounding each scaled mass down and assigning the remainder to one
outcome gives integer weights summing to `2^B`. A deterministic map
from a uniform index in `Fin (2^B)` realizes the resulting law.

Finite laws are represented as Mathlib probability mass functions.
An explicit coupling matches the common mass on the diagonal and
pairs the residual masses independently. The total variation bounds
cover pushforwards, finite products, independent repetitions, and the
per-sample error allocation `δ / (4N)` for N > 0.

The sampling table uses noncomputable real floors and a choice of
finite enumeration. The results concern the distributional error,
leaving coordinate approximation and bit complexity outside their scope.
-/

noncomputable section

open scoped BigOperators NNReal ENNReal
open AdditiveDichotomyRebuild.MixtureEstimator
open AdditiveDichotomyRebuild.MixtureConcentration
open AdditiveDichotomyRebuild.MixtureSamplerBridge

namespace AdditiveDichotomyRebuild.DyadicSamplingApproximation

attribute [local instance] Classical.propDecidable

variable {α β : Type*} [Fintype α] [Fintype β]

/-- A finite real probability mass, with no oracle fields. -/
structure FiniteLaw (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : (∑ x, mass x) = 1

namespace FiniteLaw

/-- Conversion to mathlib's normalized PMF, rather than a new probability
axiom or a renormalization which changes the mass. -/
def toPMF (p : FiniteLaw α) : PMF α := by
  classical
  refine PMF.ofFintype (fun x => ((NNReal.mk (p.mass x) (p.nonneg x)) : ℝ≥0∞)) ?_
  have h : (∑ x, (NNReal.mk (p.mass x) (p.nonneg x))) = 1 := by
    apply NNReal.coe_injective
    simpa using p.total
  exact_mod_cast h

@[simp] theorem toPMF_apply (p : FiniteLaw α) (x : α) :
    p.toPMF x = ((NNReal.mk (p.mass x) (p.nonneg x)) : ℝ≥0∞) := by
  simp [toPMF]

@[simp] theorem toPMF_toReal (p : FiniteLaw α) (x : α) :
    (p.toPMF x).toReal = p.mass x := by
  simp

@[ext] theorem ext {p q : FiniteLaw α} (h : ∀ x, p.mass x = q.mass x) : p = q := by
  cases p
  cases q
  congr
  exact funext h

/-- Finite expectation of a real observable. -/
def expect (p : FiniteLaw α) (f : α → ℝ) : ℝ := ∑ x, p.mass x * f x

/-- Events are ordinary predicates on the actual finite sample space. -/
def event (p : FiniteLaw α) (E : α → Prop) : ℝ :=
  ∑ x, if E x then p.mass x else 0

/-- The overlap formula for finite total variation. -/
def tv (p q : FiniteLaw α) : ℝ := 1 - ∑ x, min (p.mass x) (q.mass x)

theorem tv_nonneg (p q : FiniteLaw α) : 0 ≤ p.tv q := by
  have h : (∑ x, min (p.mass x) (q.mass x)) ≤ 1 := by
    calc
      _ ≤ ∑ x, p.mass x := Finset.sum_le_sum (fun x _ => min_le_left _ _)
      _ = 1 := p.total
  exact sub_nonneg.mpr h

theorem tv_symm (p q : FiniteLaw α) : p.tv q = q.tv p := by
  simp [tv, min_comm]

@[simp] theorem tv_self (p : FiniteLaw α) : p.tv p = 0 := by
  simp [tv, p.total]

/-- Identification with the standard half-L1 definition. -/
theorem tv_eq_half_l1 (p q : FiniteLaw α) :
    p.tv q = (∑ x, |p.mass x - q.mass x|) / 2 := by
  have habs (x : α) :
      |p.mass x - q.mass x| = p.mass x + q.mass x - 2 * min (p.mass x) (q.mass x) := by
    rcases le_total (p.mass x) (q.mass x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [habs]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, p.total, q.total]
  unfold tv
  ring

theorem tv_le_one (p q : FiniteLaw α) : p.tv q ≤ 1 := by
  have h := Finset.sum_nonneg (fun x (_ : x ∈ Finset.univ) =>
    le_min (p.nonneg x) (q.nonneg x))
  unfold tv
  linarith

/-- Summation along a genuinely bijective finite reindexing. -/
theorem sum_equiv {R : Type*} [AddCommMonoid R]
    (e : α ≃ β) (f : β → R) : (∑ x, f (e x)) = ∑ y, f y := by
  classical
  refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_univ _
  · intro x hx y hy h
    exact e.injective h
  · intro y hy
    exact ⟨e.symm y, Finset.mem_univ _, e.apply_symm_apply y⟩
  · intro x hx
    rfl

/-- Actual pushforward masses, including noninjective maps. -/
def map (p : FiniteLaw α) (f : α → β) : FiniteLaw β where
  mass y := ∑ x, if y = f x then p.mass x else 0
  nonneg y := Finset.sum_nonneg (fun x _ => by split_ifs; exact p.nonneg x; exact le_rfl)
  total := by
    classical
    rw [Finset.sum_comm]
    simpa using p.total

@[simp] theorem map_mass (p : FiniteLaw α) (f : α → β) (y : β) :
    (p.map f).mass y = ∑ x, if y = f x then p.mass x else 0 := rfl

/-- This mass pushforward agrees with the actual PMF functor. -/
theorem toPMF_map (p : FiniteLaw α) (f : α → β) :
    (p.map f).toPMF = PMF.map f p.toPMF := by
  classical
  apply PMF.ext
  intro y
  rw [PMF.map_apply, tsum_fintype]
  simp only [toPMF_apply]
  have h : (NNReal.mk ((p.map f).mass y) ((p.map f).nonneg y)) =
      ∑ x, if y = f x then (NNReal.mk (p.mass x) (p.nonneg x)) else 0 := by
    apply NNReal.coe_injective
    simp [map, apply_ite]
  simpa [apply_ite] using congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) h

theorem map_event (p : FiniteLaw α) (f : α → β) (E : β → Prop) :
    (p.map f).event E = p.event (fun x => E (f x)) := by
  classical
  unfold event
  simp only [map_mass]
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  calc
    _ = ∑ y, if y = f x then (if E (f x) then p.mass x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h : y = f x
      · subst y
        simp
      · simp [h]
    _ = _ := by simp

/-- Deterministic processing cannot increase total variation. -/
theorem tv_map_le (p q : FiniteLaw α) (f : α → β) :
    (p.map f).tv (q.map f) ≤ p.tv q := by
  classical
  rw [tv_eq_half_l1, tv_eq_half_l1]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    (∑ y, |(p.map f).mass y - (q.map f).mass y|) =
        ∑ y, |∑ x, if y = f x then p.mass x - q.mass x else 0| := by
      apply Finset.sum_congr rfl
      intro y hy
      congr 1
      change (∑ x, if y = f x then p.mass x else 0) -
        (∑ x, if y = f x then q.mass x else 0) = _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> simp
    _ ≤ ∑ y, ∑ x, if y = f x then |p.mass x - q.mass x| else 0 := by
      apply Finset.sum_le_sum
      intro y hy
      calc
        _ ≤ ∑ x, |if y = f x then p.mass x - q.mass x else 0| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro x hx
          split_ifs <;> simp
    _ = ∑ x, |p.mass x - q.mass x| := by
      rw [Finset.sum_comm]
      simp

theorem map_equiv_mass (r : FiniteLaw α) (e : α ≃ β) (y : β) :
    (r.map e).mass y = r.mass (e.symm y) := by
  classical
  have hiff (x : α) : y = e x ↔ x = e.symm y := by
    constructor
    · intro h
      apply e.injective
      simpa using h.symm
    · intro h
      rw [h, e.apply_symm_apply]
  simp [map, hiff]

theorem tv_map_equiv (p q : FiniteLaw α) (e : α ≃ β) :
    (p.map e).tv (q.map e) = p.tv q := by
  classical
  rw [tv_eq_half_l1, tv_eq_half_l1]
  simp_rw [map_equiv_mass]
  rw [sum_equiv e.symm (fun x => |p.mass x - q.mass x|)]

/-- Independent pairing is constructed from multiplication and normalization. -/
def prod (p : FiniteLaw α) (q : FiniteLaw β) : FiniteLaw (α × β) where
  mass xy := p.mass xy.1 * q.mass xy.2
  nonneg xy := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, q.total, mul_one, p.total]

theorem tv_prod_le (p p' : FiniteLaw α) (q q' : FiniteLaw β) :
    (p.prod q).tv (p'.prod q') ≤ p.tv p' + q.tv q' := by
  classical
  have h (x : α) (y : β) :
      |p.mass x * q.mass y - p'.mass x * q'.mass y| ≤
        |p.mass x - p'.mass x| * q.mass y +
          p'.mass x * |q.mass y - q'.mass y| := by
    calc
      _ = |(p.mass x - p'.mass x) * q.mass y +
          p'.mass x * (q.mass y - q'.mass y)| := by congr 1; ring
      _ ≤ |(p.mass x - p'.mass x) * q.mass y| +
          |p'.mass x * (q.mass y - q'.mass y)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (q.nonneg y),
        abs_of_nonneg (p'.nonneg x)]
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => h x y))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    q.total, p'.total, mul_one, one_mul] at hsum
  rw [tv_eq_half_l1, tv_eq_half_l1, tv_eq_half_l1]
  simp only [prod, Fintype.sum_prod_type]
  linarith

end FiniteLaw

/-! ## Constructed finite couplings -/

/-- Both marginals and nonnegativity are checked. Normalization of the joint
law is derived from the first marginal below. -/
structure Coupling (p q : FiniteLaw α) where
  mass : α → α → ℝ
  nonneg : ∀ x y, 0 ≤ mass x y
  left : ∀ x, (∑ y, mass x y) = p.mass x
  right : ∀ y, (∑ x, mass x y) = q.mass y

namespace Coupling

def joint {p q : FiniteLaw α} (c : Coupling p q) : FiniteLaw (α × α) where
  mass xy := c.mass xy.1 xy.2
  nonneg xy := c.nonneg _ _
  total := by simp only [Fintype.sum_prod_type, c.left, p.total]

def failure {p q : FiniteLaw α} (c : Coupling p q) : ℝ :=
  ∑ x, ∑ y, if x = y then 0 else c.mass x y

theorem failure_eq_one_sub_diagonal {p q : FiniteLaw α} (c : Coupling p q) :
    c.failure = 1 - ∑ x, c.mass x x := by
  classical
  have h (x : α) :
      (∑ y, if x = y then 0 else c.mass x y) + c.mass x x = p.mass x := by
    calc
      _ = ∑ y, ((if x = y then 0 else c.mass x y) +
          (if x = y then c.mass x y else 0)) := by simp [Finset.sum_add_distrib]
      _ = ∑ y, c.mass x y := by
        apply Finset.sum_congr rfl
        intro y hy
        split_ifs <;> simp
      _ = p.mass x := c.left x
  have hs := congrArg (fun f : α → ℝ => ∑ x, f x) (funext h)
  simp only [Finset.sum_add_distrib, p.total] at hs
  unfold failure
  linarith

/-- Coupling comparison for every event, with no coupling assumed to exist. -/
theorem event_transfer {p q : FiniteLaw α} (c : Coupling p q) (E : α → Prop) :
    q.event E ≤ p.event E + c.failure := by
  classical
  have hxy (x y : α) :
      (if E y then c.mass x y else 0) ≤
        (if E x then c.mass x y else 0) + (if x = y then 0 else c.mass x y) := by
    by_cases h : x = y
    · subst y
      simp
    · by_cases hx : E x <;> by_cases hy : E y <;>
        simp [h, hx, hy] <;> linarith [c.nonneg x y]
  have h := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hxy x y))
  have hl : (∑ x, ∑ y, if E y then c.mass x y else 0) = q.event E := by
    rw [Finset.sum_comm]
    simp only [← Finset.ite_sum_zero, c.right, FiniteLaw.event]
  have hr : (∑ x, ∑ y, if E x then c.mass x y else 0) = p.event E := by
    simp only [← Finset.ite_sum_zero, c.left, FiniteLaw.event]
  simpa only [Finset.sum_add_distrib, hl, hr, failure] using h

end Coupling

/-- The unmatched mass after taking the pointwise overlap. -/
def residual (p q : FiniteLaw α) (x : α) : ℝ := p.mass x - min (p.mass x) (q.mass x)

theorem residual_nonneg (p q : FiniteLaw α) (x : α) : 0 ≤ residual p q x :=
  sub_nonneg.mpr (min_le_left _ _)

theorem sum_residual (p q : FiniteLaw α) : (∑ x, residual p q x) = p.tv q := by
  simp [residual, Finset.sum_sub_distrib, p.total, FiniteLaw.tv]

theorem residual_eq_zero_of_tv_eq_zero (p q : FiniteLaw α)
    (h : p.tv q = 0) (x : α) : residual p q x = 0 := by
  have hle : residual p q x ≤ ∑ y, residual p q y :=
    Finset.single_le_sum (fun y _ => residual_nonneg p q y) (Finset.mem_univ x)
  rw [sum_residual, h] at hle
  exact le_antisymm hle (residual_nonneg p q x)

/-- A concrete maximal coupling. The residual product is totalized at TV zero;
the zero case is verified from vanishing nonnegative residuals. -/
def maximalCoupling (p q : FiniteLaw α) : Coupling p q where
  mass x y := (if x = y then min (p.mass x) (q.mass x) else 0) +
    residual p q x * residual q p y / p.tv q
  nonneg x y := by
    apply add_nonneg
    · split_ifs
      · exact le_min (p.nonneg x) (q.nonneg x)
      · exact le_rfl
    · exact div_nonneg (mul_nonneg (residual_nonneg _ _ _) (residual_nonneg _ _ _))
        (FiniteLaw.tv_nonneg _ _)
  left x := by
    classical
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      sum_residual, FiniteLaw.tv_symm q p]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases h : p.tv q = 0
    · have hx := residual_eq_zero_of_tv_eq_zero p q h x
      simp only [h, div_zero, add_zero]
      unfold residual at hx
      linarith
    · rw [mul_div_cancel_right₀ _ h]
      unfold residual
      ring
  right y := by
    classical
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      sum_residual]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : p.tv q = 0
    · have hy := residual_eq_zero_of_tv_eq_zero q p
        (by simpa [FiniteLaw.tv_symm] using h) y
      simp only [h, zero_mul, zero_div, add_zero]
      unfold residual at hy
      rw [min_comm] at hy
      linarith
    · rw [mul_div_cancel_left₀ _ h]
      unfold residual
      rw [min_comm (q.mass y)]
      ring

theorem maximalCoupling_diagonal (p q : FiniteLaw α) (x : α) :
    (maximalCoupling p q).mass x x = min (p.mass x) (q.mass x) := by
  simp only [maximalCoupling]
  rcases le_total (p.mass x) (q.mass x) with h | h
  · simp [residual, min_eq_left h, min_eq_right h]
  · simp [residual, min_eq_right h, min_eq_left h]

/-- Exact mismatch probability of the constructed coupling, not an input. -/
theorem maximalCoupling_failure (p q : FiniteLaw α) :
    (maximalCoupling p q).failure = p.tv q := by
  rw [Coupling.failure_eq_one_sub_diagonal]
  simp only [maximalCoupling_diagonal, FiniteLaw.tv]

theorem event_le_add_tv (p q : FiniteLaw α) (E : α → Prop) :
    q.event E ≤ p.event E + p.tv q := by
  simpa only [maximalCoupling_failure] using (maximalCoupling p q).event_transfer E

/-! ## Integer rounding and fixed finite random input -/

/-- An integer probability table whose denominator is literally `2^B`. -/
structure DyadicWeights (α : Type*) [Fintype α] (B : ℕ) where
  weight : α → ℕ
  total : (∑ x, weight x) = 2 ^ B

namespace DyadicWeights

def law {B : ℕ} (w : DyadicWeights α B) : FiniteLaw α where
  mass x := (w.weight x : ℝ) / (2 ^ B : ℕ)
  nonneg x := by positivity
  total := by
    rw [← Finset.sum_div, ← Nat.cast_sum, w.total]
    exact div_self (by positivity)

/-- Exactly one ticket for each integer unit of mass. -/
abbrev Ticket {B : ℕ} (w : DyadicWeights α B) := Σ x : α, Fin (w.weight x)

theorem card_ticket {B : ℕ} (w : DyadicWeights α B) :
    Fintype.card w.Ticket = 2 ^ B := by
  simpa only [Ticket, Fintype.card_sigma, Fintype.card_fin] using w.total

/-- A finite lookup table. Its construction uses an enumeration, not a
randomized search. A later executable refinement must choose that enumeration. -/
def ticketEquiv {B : ℕ} (w : DyadicWeights α B) : Fin (2 ^ B) ≃ w.Ticket :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_ticket])

/-- One call consumes one uniform `B`-bit index, with no retries. -/
def sample {B : ℕ} (w : DyadicWeights α B) (u : Fin (2 ^ B)) : α :=
  (w.ticketEquiv u).1

def uniformIndex (B : ℕ) : FiniteLaw (Fin (2 ^ B)) where
  mass _ := 1 / (2 ^ B : ℕ)
  nonneg _ := by positivity
  total := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- The law of the actual index-to-output map is derived by counting tickets. -/
theorem sample_law {B : ℕ} (w : DyadicWeights α B) :
    (uniformIndex B).map w.sample = w.law := by
  classical
  apply FiniteLaw.ext
  intro x
  change (∑ u : Fin (2 ^ B),
      if x = (w.ticketEquiv u).1 then (1 : ℝ) / (2 ^ B : ℕ) else 0) =
    (w.weight x : ℝ) / (2 ^ B : ℕ)
  rw [FiniteLaw.sum_equiv w.ticketEquiv
    (fun t : w.Ticket => if x = t.1 then (1 : ℝ) / (2 ^ B : ℕ) else 0)]
  rw [Fintype.sum_sigma]
  simp [nsmul_eq_mul, div_eq_mul_inv]

/-- Equality with the mathlib PMF pushforward of a uniform finite index. -/
theorem sample_pmf {B : ℕ} (w : DyadicWeights α B) :
    PMF.map w.sample (uniformIndex B).toPMF = w.law.toPMF := by
  rw [← FiniteLaw.toPMF_map, sample_law]

/-- `Fin (2^B)` has the same finite random input as a length-`B` binary word.
The input law is uniform over all words, so its coordinates are fair bits. -/
def binaryIndexEquiv (B : ℕ) : (Fin B → Fin 2) ≃ Fin (2 ^ B) :=
  Fintype.equivOfCardEq (by simp)

def sampleBits {B : ℕ} (w : DyadicWeights α B) (bits : Fin B → Fin 2) : α :=
  w.sample (binaryIndexEquiv B bits)

end DyadicWeights

def floorWeight (p : FiniteLaw α) (B : ℕ) (x : α) : ℕ :=
  Nat.floor ((2 ^ B : ℕ) * p.mass x)

theorem sum_floorWeight_le (p : FiniteLaw α) (B : ℕ) :
    (∑ x, floorWeight p B x) ≤ 2 ^ B := by
  have h : (∑ x, (floorWeight p B x : ℝ)) ≤ (2 ^ B : ℕ) := by
    calc
      _ ≤ ∑ x, (2 ^ B : ℕ) * p.mass x := by
        exact Finset.sum_le_sum (fun x _ => Nat.floor_le
          (mul_nonneg (Nat.cast_nonneg _) (p.nonneg x)))
      _ = (2 ^ B : ℕ) := by rw [← Finset.mul_sum, p.total, mul_one]
  exact_mod_cast h

/-- Round every mass down, and place all remaining tickets at one fixed point.
The point is needed only to make the construction total on a nonempty alphabet. -/
def roundDyadic (p : FiniteLaw α) (B : ℕ) (anchor : α) : DyadicWeights α B where
  weight x := floorWeight p B x +
    if x = anchor then 2 ^ B - ∑ y, floorWeight p B y else 0
  total := by
    classical
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Nat.add_sub_of_le (sum_floorWeight_le p B)

def floorMass (p : FiniteLaw α) (B : ℕ) (x : α) : ℝ :=
  (floorWeight p B x : ℝ) / (2 ^ B : ℕ)

theorem floorMass_le (p : FiniteLaw α) (B : ℕ) (x : α) :
    floorMass p B x ≤ p.mass x := by
  unfold floorMass floorWeight
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ B : ℕ))).mpr
  simpa [mul_comm] using Nat.floor_le
    (mul_nonneg (Nat.cast_nonneg (2 ^ B)) (p.nonneg x))

theorem mass_sub_floorMass_le (p : FiniteLaw α) (B : ℕ) (x : α) :
    p.mass x - floorMass p B x ≤ 1 / (2 ^ B : ℕ) := by
  have h := Nat.lt_floor_add_one ((2 ^ B : ℕ) * p.mass x)
  have hM : (0 : ℝ) < (2 ^ B : ℕ) := by positivity
  unfold floorMass floorWeight
  apply (le_div_iff₀ hM).mpr
  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hM)]
  nlinarith

theorem floorMass_le_round (p : FiniteLaw α) (B : ℕ) (anchor x : α) :
    floorMass p B x ≤ (roundDyadic p B anchor).law.mass x := by
  unfold floorMass DyadicWeights.law roundDyadic
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.le_add_right (floorWeight p B x)
    (if x = anchor then 2 ^ B - ∑ y, floorWeight p B y else 0)

/-- Concrete error bound. It is deliberately the simple `card α / 2^B` bound,
not the sharper `(card α - 1) / 2^B` obtainable with a longer calculation. -/
theorem roundDyadic_tv_le (p : FiniteLaw α) (B : ℕ) (anchor : α) :
    p.tv (roundDyadic p B anchor).law ≤ (Fintype.card α : ℝ) / (2 ^ B : ℕ) := by
  classical
  have hm : (∑ x, floorMass p B x) ≤
      ∑ x, min (p.mass x) ((roundDyadic p B anchor).law.mass x) := by
    exact Finset.sum_le_sum (fun x _ => le_min (floorMass_le p B x)
      (floorMass_le_round p B anchor x))
  calc
    p.tv (roundDyadic p B anchor).law ≤ 1 - ∑ x, floorMass p B x := by
      unfold FiniteLaw.tv
      linarith
    _ = ∑ x, (p.mass x - floorMass p B x) := by
      rw [Finset.sum_sub_distrib, p.total]
    _ ≤ ∑ _x : α, (1 : ℝ) / (2 ^ B : ℕ) := by
      exact Finset.sum_le_sum (fun x _ => mass_sub_floorMass_le p B x)
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

/-- The quantification over a fixed finite library is uniform: the rounding
function is constructed for every entry, with one common bit budget. -/
theorem finite_library_rounding {ι : Type*} [Fintype ι]
    (p : ι → FiniteLaw α) (B : ℕ) (anchor : α) :
    ∀ j, (p j).tv (roundDyadic (p j) B anchor).law ≤
      (Fintype.card α : ℝ) / (2 ^ B : ℕ) := by
  intro j
  exact roundDyadic_tv_le (p j) B anchor

/-! ## Finite products, iid samples, and actual product couplings -/

/-- A transparent head/tail equivalence, fixing the finite product convention. -/
def headTailEquiv (α : Type*) (n : ℕ) :
    (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun xs := (xs 0, fun i => xs i.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv xs := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := by
    rcases z with ⟨x, xs⟩
    rfl

theorem sum_headTail {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : (Fin (n + 1) → α) → R) :
    (∑ xs, f xs) = ∑ x, ∑ ys : Fin n → α, f (Fin.cons x ys) := by
  rw [← FiniteLaw.sum_equiv (headTailEquiv α n).symm f]
  rw [Fintype.sum_prod_type]
  rfl

/-- Finite distributivity, proved from head/tail rather than product-law input. -/
theorem sum_pi_product {R : Type*} [CommSemiring R]
    (n : ℕ) (f : Fin n → α → R) :
    (∑ xs : Fin n → α, ∏ i, f i (xs i)) = ∏ i, ∑ x, f i x := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_headTail]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [← Finset.mul_sum, ih, ← Finset.sum_mul]

namespace FiniteLaw

/-- The actual independent product on `Fin n → α`. -/
def pi {n : ℕ} (p : Fin n → FiniteLaw α) : FiniteLaw (Fin n → α) where
  mass xs := ∏ i, (p i).mass (xs i)
  nonneg xs := Finset.prod_nonneg (fun i _ => (p i).nonneg (xs i))
  total := by rw [sum_pi_product]; simp only [FiniteLaw.total, Finset.prod_const_one]

theorem pi_succ_map {n : ℕ} (p : Fin (n + 1) → FiniteLaw α) :
    (pi p).map (headTailEquiv α n) = (p 0).prod (pi (fun i => p i.succ)) := by
  apply FiniteLaw.ext
  intro z
  rw [map_equiv_mass]
  simp [pi, prod, headTailEquiv, Fin.prod_univ_succ]

/-- All coordinate errors add, without assuming independence as a hypothesis. -/
theorem tv_pi_le (n : ℕ) (p q : Fin n → FiniteLaw α) :
    (pi p).tv (pi q) ≤ ∑ i, (p i).tv (q i) := by
  classical
  induction n with
  | zero => simp [tv_eq_half_l1, pi]
  | succ n ih =>
    rw [← tv_map_equiv (pi p) (pi q) (headTailEquiv α n), pi_succ_map, pi_succ_map]
    calc
      _ ≤ (p 0).tv (q 0) + (pi (fun i => p i.succ)).tv (pi (fun i => q i.succ)) :=
        tv_prod_le _ _ _ _
      _ ≤ (p 0).tv (q 0) + ∑ i : Fin n, (p i.succ).tv (q i.succ) :=
        add_le_add le_rfl (ih _ _)
      _ = _ := (Fin.sum_univ_succ (fun i => (p i).tv (q i))).symm

def iid (p : FiniteLaw α) (N : ℕ) : FiniteLaw (Fin N → α) := pi (fun _ => p)

theorem tv_iid_le (p q : FiniteLaw α) (N : ℕ) :
    (p.iid N).tv (q.iid N) ≤ (N : ℝ) * p.tv q := by
  simpa [iid, nsmul_eq_mul] using tv_pi_le N (fun _ => p) (fun _ => q)

/-- A fair coin selects one of two constructed laws. -/
def halfMix (p q : FiniteLaw α) : FiniteLaw α where
  mass x := (p.mass x + q.mass x) / 2
  nonneg x := div_nonneg (add_nonneg (p.nonneg x) (q.nonneg x)) (by norm_num)
  total := by rw [← Finset.sum_div, Finset.sum_add_distrib, p.total, q.total]; norm_num

theorem tv_halfMix_le (p p' q q' : FiniteLaw α) :
    (p.halfMix q).tv (p'.halfMix q') ≤ (p.tv p' + q.tv q') / 2 := by
  have h (x : α) :
      |(p.halfMix q).mass x - (p'.halfMix q').mass x| ≤
        (|p.mass x - p'.mass x| + |q.mass x - q'.mass x|) / 2 := by
    change |(p.mass x + q.mass x) / 2 - (p'.mass x + q'.mass x) / 2| ≤ _
    calc
      _ = |((p.mass x - p'.mass x) + (q.mass x - q'.mass x)) / 2| := by
        congr 1
        ring
      _ = |(p.mass x - p'.mass x) + (q.mass x - q'.mass x)| / 2 := by
        rw [abs_div]; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => h x)
  rw [← Finset.sum_div, Finset.sum_add_distrib] at hs
  rw [tv_eq_half_l1, tv_eq_half_l1, tv_eq_half_l1]
  linarith

end FiniteLaw

/-- Explicit product coupling, obtained by applying the constructed maximal
coupling to the actual product laws. It need not be the sitewise coupling. -/
def productCoupling {n : ℕ} (p q : Fin n → FiniteLaw α) :
    Coupling (FiniteLaw.pi p) (FiniteLaw.pi q) :=
  maximalCoupling (FiniteLaw.pi p) (FiniteLaw.pi q)

theorem productCoupling_failure_le {n : ℕ} (p q : Fin n → FiniteLaw α) :
    (productCoupling p q).failure ≤ ∑ i, (p i).tv (q i) := by
  rw [productCoupling, maximalCoupling_failure]
  exact FiniteLaw.tv_pi_le n p q

def iidCoupling (p q : FiniteLaw α) (N : ℕ) : Coupling (p.iid N) (q.iid N) :=
  maximalCoupling (p.iid N) (q.iid N)

theorem iidCoupling_failure_le (p q : FiniteLaw α) (N : ℕ) :
    (iidCoupling p q N).failure ≤ (N : ℝ) * p.tv q := by
  rw [iidCoupling, maximalCoupling_failure]
  exact FiniteLaw.tv_iid_le p q N

namespace DyadicWeights

/-- Products remain dyadic, with the fixed random-bit count `B*n`. -/
def pi {n B : ℕ} (w : Fin n → DyadicWeights α B) :
    DyadicWeights (Fin n → α) (B * n) where
  weight xs := ∏ i, (w i).weight (xs i)
  total := by
    rw [sum_pi_product]
    simp only [DyadicWeights.total, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (pow_mul 2 B n).symm

theorem pi_law {n B : ℕ} (w : Fin n → DyadicWeights α B) :
    (pi w).law = FiniteLaw.pi (fun i => (w i).law) := by
  apply FiniteLaw.ext
  intro xs
  simp [law, pi, FiniteLaw.pi, Finset.prod_div_distrib, pow_mul, Nat.cast_prod]

/-- The product sampler's actual pushforward law, with no fresh random input
on any branch: one index of `B*n` bits suffices. -/
theorem pi_sample_law {n B : ℕ} (w : Fin n → DyadicWeights α B) :
    (uniformIndex (B * n)).map (pi w).sample = FiniteLaw.pi (fun i => (w i).law) := by
  rw [sample_law, pi_law]

def permute {B : ℕ} (w : DyadicWeights α B) (e : Equiv.Perm α) : DyadicWeights α B where
  weight x := w.weight (e.symm x)
  total := by rw [FiniteLaw.sum_equiv e.symm, w.total]

theorem permute_law {B : ℕ} (w : DyadicWeights α B) (e : Equiv.Perm α) :
    (w.permute e).law = w.law.map e := by
  apply FiniteLaw.ext
  intro x
  rw [FiniteLaw.map_equiv_mass]
  rfl

/-- The fair branch bit costs one extra random bit. -/
def halfMix {B : ℕ} (w v : DyadicWeights α B) : DyadicWeights α (B + 1) where
  weight x := w.weight x + v.weight x
  total := by rw [Finset.sum_add_distrib, w.total, v.total, pow_succ]; omega

theorem halfMix_law {B : ℕ} (w v : DyadicWeights α B) :
    (w.halfMix v).law = w.law.halfMix v.law := by
  apply FiniteLaw.ext
  intro x
  simp only [law, halfMix, FiniteLaw.halfMix, Nat.cast_add, pow_succ, Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp

end DyadicWeights

/-! ## Unary product mixtures, permutation, and the source's error budget -/

/-- The source's two product branches, including its inverse permutation. -/
def productMixture {n : ℕ} (p q : Fin n → FiniteLaw α)
    (π : Equiv.Perm (Fin n → α)) : FiniteLaw (Fin n → α) :=
  (FiniteLaw.pi p).halfMix ((FiniteLaw.pi q).map π.symm)

def roundedProductMixture {n : ℕ} (p q : Fin n → FiniteLaw α)
    (π : Equiv.Perm (Fin n → α)) (B : ℕ) (anchor : α) :
    DyadicWeights (Fin n → α) (B * n + 1) :=
  (DyadicWeights.pi (fun i => roundDyadic (p i) B anchor)).halfMix
    ((DyadicWeights.pi (fun i => roundDyadic (q i) B anchor)).permute π.symm)

theorem roundedProductMixture_law {n : ℕ} (p q : Fin n → FiniteLaw α)
    (π : Equiv.Perm (Fin n → α)) (B : ℕ) (anchor : α) :
    (roundedProductMixture p q π B anchor).law =
      productMixture (fun i => (roundDyadic (p i) B anchor).law)
        (fun i => (roundDyadic (q i) B anchor).law) π := by
  simp only [roundedProductMixture, DyadicWeights.halfMix_law,
    DyadicWeights.permute_law, DyadicWeights.pi_law, productMixture]

theorem productMixture_tv_le {n : ℕ} (p p' q q' : Fin n → FiniteLaw α)
    (π : Equiv.Perm (Fin n → α)) :
    (productMixture p q π).tv (productMixture p' q' π) ≤
      ((∑ i, (p i).tv (p' i)) + ∑ i, (q i).tv (q' i)) / 2 := by
  unfold productMixture
  refine (FiniteLaw.tv_halfMix_le _ _ _ _).trans ?_
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact add_le_add (FiniteLaw.tv_pi_le n p p')
    ((FiniteLaw.tv_map_le _ _ π.symm).trans (FiniteLaw.tv_pi_le n q q'))

theorem roundedProductMixture_tv_le {n : ℕ} (p q : Fin n → FiniteLaw α)
    (π : Equiv.Perm (Fin n → α)) (B : ℕ) (anchor : α) :
    (productMixture p q π).tv (roundedProductMixture p q π B anchor).law ≤
      (n : ℝ) * ((Fintype.card α : ℝ) / (2 ^ B : ℕ)) := by
  rw [roundedProductMixture_law]
  have hp := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    roundDyadic_tv_le (p i) B anchor)
  have hq := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    roundDyadic_tv_le (q i) B anchor)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hp hq
  exact (productMixture_tv_le p _ q _ π).trans (by linarith)

/-- Literal all-sample table: `N * (B*n+1)` bits including branch coins.
No sample depends on a stopping-time or an unbounded exact-sampling loop. -/
def roundedMixtureBatch {n : ℕ} (p q : Fin n → FiniteLaw α)
    (π : Equiv.Perm (Fin n → α)) (B : ℕ) (anchor : α) (N : ℕ) :
    DyadicWeights (Fin N → Fin n → α) ((B * n + 1) * N) :=
  DyadicWeights.pi (fun _ => roundedProductMixture p q π B anchor)

theorem roundedMixtureBatch_law {n : ℕ} (p q : Fin n → FiniteLaw α)
    (π : Equiv.Perm (Fin n → α)) (B : ℕ) (anchor : α) (N : ℕ) :
    (roundedMixtureBatch p q π B anchor N).law =
      (roundedProductMixture p q π B anchor).law.iid N := by
  exact DyadicWeights.pi_law _

theorem roundedMixtureBatch_tv_le {n : ℕ} (p q : Fin n → FiniteLaw α)
    (π : Equiv.Perm (Fin n → α)) (B : ℕ) (anchor : α) (N : ℕ) :
    ((productMixture p q π).iid N).tv (roundedMixtureBatch p q π B anchor N).law ≤
      (N : ℝ) * ((n : ℝ) * ((Fintype.card α : ℝ) / (2 ^ B : ℕ))) := by
  rw [roundedMixtureBatch_law]
  exact (FiniteLaw.tv_iid_le _ _ N).trans
    (mul_le_mul_of_nonneg_left (roundedProductMixture_tv_le p q π B anchor)
      (Nat.cast_nonneg N))

/-- The manuscript's `ζ ≤ δ/(4N)` allocation, with a nonzero-sample guard. -/
theorem iidCoupling_failure_le_quarter (p q : FiniteLaw α)
    (N : ℕ) (hN : 0 < N) (ζ δ : ℝ)
    (hclose : p.tv q ≤ ζ) (hbudget : ζ ≤ δ / (4 * (N : ℝ))) :
    (iidCoupling p q N).failure ≤ δ / 4 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ (N : ℝ) * p.tv q := iidCoupling_failure_le p q N
    _ ≤ (N : ℝ) * (δ / (4 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (hclose.trans hbudget) hNr.le
    _ = δ / 4 := by field_simp

/-- A direct bit-budget criterion, avoiding logarithm or asymptotic oracles. -/
theorem roundedMixtureBatch_failure_budget {n : ℕ} (p q : Fin n → FiniteLaw α)
    (π : Equiv.Perm (Fin n → α)) (B : ℕ) (anchor : α) (N : ℕ) (δ : ℝ)
    (hbits : 4 * (N : ℝ) * (n : ℝ) * Fintype.card α ≤ δ * (2 ^ B : ℕ)) :
    (maximalCoupling ((productMixture p q π).iid N)
      (roundedMixtureBatch p q π B anchor N).law).failure ≤ δ / 4 := by
  rw [maximalCoupling_failure]
  refine (roundedMixtureBatch_tv_le p q π B anchor N).trans ?_
  have hM : (0 : ℝ) < (2 ^ B : ℕ) := by positivity
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  have h := (div_le_iff₀ hM).mpr hbits
  convert h using 1; ring

/-- Any exact-sampling bad-event bound transfers with only `δ/4` extra failure.
No numerical-approximation claim is hidden in this distributional statement. -/
theorem roundedMixtureBatch_event_budget {n : ℕ} (p q : Fin n → FiniteLaw α)
    (π : Equiv.Perm (Fin n → α)) (B : ℕ) (anchor : α) (N : ℕ)
    (δ β : ℝ) (E : (Fin N → Fin n → α) → Prop)
    (hbits : 4 * (N : ℝ) * (n : ℝ) * Fintype.card α ≤ δ * (2 ^ B : ℕ))
    (hexact : ((productMixture p q π).iid N).event E ≤ β) :
    (roundedMixtureBatch p q π B anchor N).law.event E ≤ β + δ / 4 := by
  have h := (maximalCoupling ((productMixture p q π).iid N)
    (roundedMixtureBatch p q π B anchor N).law).event_transfer E
  exact h.trans (add_le_add hexact
    (roundedMixtureBatch_failure_budget p q π B anchor N δ hbits))

/-! ## Identification with the existing PMF/measure and estimator interfaces -/

namespace FiniteLaw

theorem pi_toPMF_apply {n : ℕ} (p : Fin n → FiniteLaw α) (xs : Fin n → α) :
    (pi p).toPMF xs = ∏ i, (p i).toPMF (xs i) := by
  simp only [toPMF_apply]
  have h : (NNReal.mk ((pi p).mass xs) ((pi p).nonneg xs)) =
      ∏ i, (NNReal.mk ((p i).mass (xs i)) ((p i).nonneg (xs i))) := by
    apply NNReal.coe_injective
    simp [pi]
  exact_mod_cast h

section Measure

open MeasureTheory
variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Agreement with mathlib's product measure is derived at each atom. -/
theorem pi_toMeasure {n : ℕ} (p : Fin n → FiniteLaw α) :
    (pi p).toPMF.toMeasure = Measure.pi (fun i => (p i).toPMF.toMeasure) := by
  apply (PMF.toMeasure_eq_iff_eq_toPMF _ _).mpr
  apply PMF.ext
  intro xs
  rw [Measure.toPMF_apply, Measure.pi_singleton, pi_toPMF_apply]
  apply Finset.prod_congr rfl
  intro i hi
  exact (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)).symm

theorem iid_toMeasure (p : FiniteLaw α) (N : ℕ) :
    (p.iid N).toPMF.toMeasure = iidLaw p.toPMF N := by
  exact pi_toMeasure (fun _ => p)

/-- Finite event probability is literally `Measure.real`, not a surrogate. -/
theorem event_toMeasure_real (p : FiniteLaw α) (E : α → Prop) :
    p.toPMF.toMeasure.real {x | E x} = p.event E := by
  classical
  rw [Measure.real, PMF.toMeasure_apply_fintype]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro x hx
    by_cases h : E x <;> simp [h]
  · intro x hx
    by_cases h : E x <;> simp [h]

end Measure

theorem event_mono (p : FiniteLaw α) {E F : α → Prop} (h : ∀ x, E x → F x) :
    p.event E ≤ p.event F := by
  classical
  apply Finset.sum_le_sum
  intro x hx
  by_cases he : E x
  · simp [he, h x he]
  · by_cases hf : F x <;> simp [he, hf, p.nonneg x]

end FiniteLaw

/-- Unary coordinate distributions are the actual normalized squared masses. -/
def squaredCoordinateLaw (a : α → ℂ) (ha : IsUnitVector a) : FiniteLaw α where
  mass x := ‖a x‖ ^ 2
  nonneg x := sq_nonneg _
  total := ha

theorem squaredCoordinateLaw_toPMF (a : α → ℂ) (ha : IsUnitVector a) :
    (squaredCoordinateLaw a ha).toPMF = squaredCoordinatePMF a ha := by
  apply PMF.ext
  intro x
  rw [FiniteLaw.toPMF_apply, squaredCoordinatePMF_apply]
  rfl

def mixtureLaw (a b : α → ℂ) (π : Equiv.Perm α)
    (ha : IsUnitVector a) (hb : IsUnitVector b) : FiniteLaw α where
  mass x := mixtureMass a b π x
  nonneg x := mixtureMass_nonneg a b π x
  total := mixtureMass_sum a b π ha hb

theorem mixtureLaw_toPMF (a b : α → ℂ) (π : Equiv.Perm α)
    (ha : IsUnitVector a) (hb : IsUnitVector b) :
    (mixtureLaw a b π ha hb).toPMF = mixtureSamplerPMF a b π ha hb := by
  apply PMF.ext
  intro x
  rw [FiniteLaw.toPMF_apply, mixtureSamplerPMF_eq, mixturePMF_apply]
  rfl

def tensorVector {n : ℕ} (a : Fin n → α → ℂ) (xs : Fin n → α) : ℂ :=
  ∏ i, a i (xs i)

theorem norm_tensorVector_sq {n : ℕ} (a : Fin n → α → ℂ) (xs : Fin n → α) :
    ‖tensorVector a xs‖ ^ 2 = ∏ i, ‖a i (xs i)‖ ^ 2 := by
  simp [tensorVector, norm_prod, Finset.prod_pow]

theorem tensorVector_unit {n : ℕ} (a : Fin n → α → ℂ)
    (ha : ∀ i, IsUnitVector (a i)) : IsUnitVector (tensorVector a) := by
  unfold IsUnitVector
  simp_rw [norm_tensorVector_sq]
  rw [sum_pi_product n (fun i x => ‖a i x‖ ^ 2)]
  have h (i : Fin n) : (∑ x, ‖a i x‖ ^ 2) = 1 := ha i
  simp only [h, Finset.prod_const_one]

/-- The two rounded product branches target the same actual mixture law as
the existing exact branch sampler and its concentration theorem. -/
theorem productMixture_eq_mixtureLaw {n : ℕ} (a b : Fin n → α → ℂ)
    (ha : ∀ i, IsUnitVector (a i)) (hb : ∀ i, IsUnitVector (b i))
    (π : Equiv.Perm (Fin n → α)) :
    productMixture (fun i => squaredCoordinateLaw (a i) (ha i))
      (fun i => squaredCoordinateLaw (b i) (hb i)) π =
    mixtureLaw (tensorVector a) (tensorVector b) π
      (tensorVector_unit a ha) (tensorVector_unit b hb) := by
  apply FiniteLaw.ext
  intro xs
  change ((FiniteLaw.pi (fun i => squaredCoordinateLaw (a i) (ha i))).mass xs +
    ((FiniteLaw.pi (fun i => squaredCoordinateLaw (b i) (hb i))).map π.symm).mass xs) / 2 = _
  rw [FiniteLaw.map_equiv_mass]
  simp only [FiniteLaw.pi, squaredCoordinateLaw, mixtureLaw, mixtureMass,
    norm_tensorVector_sq, Equiv.symm_symm]

/-- Uniform pointwise arithmetic error contributes only that same error to
the average. No coordinate-precision or cost theorem is assumed implicitly. -/
theorem empiricalMean_approx_error (f g : α → ℂ) (τ : ℝ)
    (hτ : 0 ≤ τ) (hfg : ∀ x, ‖g x - f x‖ ≤ τ)
    (N : ℕ) (hN : 0 < N) (xs : Fin N → α) :
    ‖empiricalMean g N xs - empiricalMean f N xs‖ ≤ τ := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hinv : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNr.le
  unfold empiricalMean
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hinv]
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖g (xs i) - f (xs i)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hinv
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, τ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hfg (xs i))) hinv
    _ = τ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNr), one_mul]

section ConcentrationTransfer

open MeasureTheory
variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Existing exact-sampler concentration survives a TV perturbation of its
one-sample law, with the derived `N * ζ` cost for the entire sample batch. -/
theorem approximate_mixture_tail (a b ω : α → ℂ) (π : Equiv.Perm α)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ x, ‖ω x‖ = 1)
    (q : FiniteLaw α) (ζ : ℝ) (hclose : (mixtureLaw a b π ha hb).tv q ≤ ζ)
    (N : ℕ) (hN : 0 < N) (η : ℝ) (hη : 0 ≤ η) :
    (q.iid N).event
      (fun xs => η < ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖) ≤
      4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) + (N : ℝ) * ζ := by
  have hexact : ((mixtureLaw a b π ha hb).iid N).event
      (fun xs => η < ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖) ≤
      4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) := by
    rw [← FiniteLaw.event_toMeasure_real, FiniteLaw.iid_toMeasure, mixtureLaw_toPMF]
    exact sampler_complex_tail a b ω π ha hb hω N hN η hη
  exact (event_le_add_tv _ _ _).trans (add_le_add hexact
    ((FiniteLaw.tv_iid_le _ _ N).trans
      (mul_le_mul_of_nonneg_left hclose (Nat.cast_nonneg N))))

/-- End-to-end error allocation at the finite-law level. The returned value
may be numerically approximate; its pointwise accuracy is an explicit premise.
The result is an actual bad-event probability, not a complexity assertion. -/
theorem approximate_mixture_numerical_budget
    (a b ω g : α → ℂ) (π : Equiv.Perm α)
    (ha : IsUnitVector a) (hb : IsUnitVector b) (hω : ∀ x, ‖ω x‖ = 1)
    (q : FiniteLaw α) (N : ℕ) (hN : 0 < N) (η δ ζ : ℝ) (hη : 0 ≤ η)
    (hclose : (mixtureLaw a b π ha hb).tv q ≤ ζ)
    (hbudget : ζ ≤ δ / (4 * (N : ℝ)))
    (hvalues : ∀ x, ‖g x - estimator a b ω π x‖ ≤ η / 4) :
    (q.iid N).event (fun xs => η < ‖empiricalMean g N xs - overlap a b ω π‖) ≤
      4 * Real.exp (-(N : ℝ) * (η / 2) ^ 2 / 8) + δ / 4 := by
  have hsub (xs : Fin N → α)
      (hbad : η < ‖empiricalMean g N xs - overlap a b ω π‖) :
      η / 2 < ‖empiricalMean (estimator a b ω π) N xs - overlap a b ω π‖ := by
    have hnum := empiricalMean_approx_error (estimator a b ω π) g (η / 4)
      (by positivity) hvalues N hN xs
    have htri := norm_add_le
      (empiricalMean g N xs - empiricalMean (estimator a b ω π) N xs)
      (empiricalMean (estimator a b ω π) N xs - overlap a b ω π)
    rw [sub_add_sub_cancel] at htri
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hbatch : (N : ℝ) * ζ ≤ δ / 4 := by
    calc
      _ ≤ (N : ℝ) * (δ / (4 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hbudget hNr.le
      _ = δ / 4 := by field_simp
  exact ((q.iid N).event_mono hsub).trans
    ((approximate_mixture_tail a b ω π ha hb hω q ζ hclose N hN (η / 2)
      (by positivity)).trans (add_le_add le_rfl hbatch))

end ConcentrationTransfer

end AdditiveDichotomyRebuild.DyadicSamplingApproximation


