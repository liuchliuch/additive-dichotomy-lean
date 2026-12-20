import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Finite excitation decay and coherent tails

This is the finite analytic step in `analytic:localization`. The estimate
assumes a numerical recurrence. Deriving the recurrence from polynomial
annihilation and proving coherent localization are separate steps.

The masses are squared Euclidean norms of coordinate projections.
Coherent vectors use tensor coordinates, and complex inner products are
conjugate-linear in the first argument.
-/

namespace AdditiveDichotomyRebuild.CoherentExcitationDecay

open scoped BigOperators
noncomputable section


/-! ## Bounded-jump recurrence, with natural exponents -/

/-- A convenient consequence of a numerical recurrence: every uniform bound
on the next `L` amplitudes contracts by `q`. It is not a localization axiom. -/
def StepBound (b : ℕ → ℝ) (M L : ℕ) (q : ℝ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ M → ∀ B : ℝ, 0 ≤ B →
    (∀ u ∈ Finset.range L, b (m + u + 1) ≤ B) → b m ≤ q * B

/-- The manuscript's weighted numerical recurrence implies `StepBound`.
The polynomial-to-numerical-recurrence derivation is not assumed proved. -/
theorem stepBound_of_weighted (b : ℕ → ℝ) (M L : ℕ) (q : ℝ)
    (c : ℕ → ℕ → ℝ)
    (hc : ∀ m u, 0 ≤ c m u)
    (hsum : ∀ m, 1 ≤ m → m ≤ M → ∑ u ∈ Finset.range L, c m u ≤ q)
    (hrec : ∀ m, 1 ≤ m → m ≤ M →
      b m ≤ ∑ u ∈ Finset.range L, c m u * b (m + u + 1)) :
    StepBound b M L q := by
  intro m hm hM B hB hb
  calc
    b m ≤ ∑ u ∈ Finset.range L, c m u * b (m + u + 1) := hrec m hm hM
    _ ≤ ∑ u ∈ Finset.range L, c m u * B :=
      Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hb u hu) (hc m u)
    _ = (∑ u ∈ Finset.range L, c m u) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ q * B := mul_le_mul_of_nonneg_right (hsum m hm hM) hB

/-- Iteration counts whole jumps. No real-power rounding is suppressed. -/
theorem amplitude_le_pow_of_steps (b : ℕ → ℝ) (M L : ℕ) (q : ℝ)
    (hq : 0 ≤ q) (hunit : ∀ m, b m ≤ 1) (hstep : StepBound b M L q)
    (k m : ℕ) (hm : 1 ≤ m) (hbudget : m + k * L ≤ M) :
    b m ≤ q ^ (k + 1) := by
  induction k generalizing m with
  | zero =>
      simpa using hstep m hm (by simpa using hbudget) 1 (by norm_num)
        (fun u hu => hunit _)
  | succ k ih =>
      have hB : 0 ≤ q ^ (k + 1) := pow_nonneg hq _
      have hh := hstep m hm (by omega) (q ^ (k + 1)) hB (by
        intro u hu
        have hu' : u < L := Finset.mem_range.mp hu
        apply ih (m + u + 1) (by omega)
        simp only [Nat.succ_mul] at hbudget
        omega)
      simpa [pow_succ, mul_comm] using hh

/-- `(M-m)/L+1` is the exact minimum number of bounded jumps required to
leave `[1,M]`, i.e. `ceil((M+1-m)/L)` for `m ≤ M` and positive `L`. -/
theorem amplitude_le_ceil_pow (b : ℕ → ℝ) (M L : ℕ) (q : ℝ)
    (hq : 0 ≤ q) (hunit : ∀ m, b m ≤ 1) (hstep : StepBound b M L q)
    (m : ℕ) (hm : 1 ≤ m) (hM : m ≤ M) :
    b m ≤ q ^ ((M - m) / L + 1) := by
  apply amplitude_le_pow_of_steps b M L q hq hunit hstep
    ((M - m) / L) m hm
  have h := Nat.div_mul_le_self (M - m) L
  omega

/-- A common integer exponential rate for every sector below a cutoff. -/
theorem amplitude_le_cutoff_pow (b : ℕ → ℝ) (M L K k : ℕ) (q : ℝ)
    (hq : 0 ≤ q) (hunit : ∀ m, b m ≤ 1) (hstep : StepBound b M L q)
    (hbudget : K + k * L ≤ M) :
    ∀ m, 1 ≤ m → m ≤ K → b m ≤ q ^ (k + 1) := by
  intro m hm hK
  apply amplitude_le_pow_of_steps b M L q hq hunit hstep k m hm
  omega

/-! ## Actual coordinate projections and sector masses -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonal coordinate projection onto a finite set. -/
def coordinateProjection (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι := by
  classical
  exact WithLp.toLp 2 (fun i => if i ∈ S then x i else 0)

@[simp] theorem coordinateProjection_apply (S : Finset ι)
    (x : EuclideanSpace ℂ ι) (i : ι) :
    coordinateProjection S x i = if i ∈ S then x i else 0 := by
  classical
  rfl

/-- Squared population of coordinates in `S`, with no abstract mass variable. -/
def coordinateMass (S : Finset ι) (x : EuclideanSpace ℂ ι) : ℝ :=
  ∑ i ∈ S, ‖x i‖ ^ 2

theorem coordinateMass_nonneg (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    0 ≤ coordinateMass S x := Finset.sum_nonneg fun i hi => sq_nonneg _

theorem coordinateProjection_norm_sq (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    ‖coordinateProjection S x‖ ^ 2 = coordinateMass S x := by
  classical
  simp [EuclideanSpace.norm_sq_eq, coordinateMass, coordinateProjection,
    apply_ite]

theorem coordinateMass_le_norm_sq (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    coordinateMass S x ≤ ‖x‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun i hi hnot => sq_nonneg _)

theorem coordinateProjection_norm_le (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    ‖coordinateProjection S x‖ ≤ ‖x‖ := by
  have h := coordinateMass_le_norm_sq S x
  rw [← coordinateProjection_norm_sq] at h
  nlinarith [norm_nonneg (coordinateProjection S x), norm_nonneg x]

/-- Coordinates are grouped by their actual integer sector label. -/
def sectorSet (s : ι → ℕ) (m : ℕ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => s i = m)

def lowSectorSet (s : ι → ℕ) (K : ℕ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => s i ≤ K)

def sectorAmplitude (s : ι → ℕ) (x : EuclideanSpace ℂ ι) (m : ℕ) : ℝ :=
  ‖coordinateProjection (sectorSet s m) x‖

theorem sectorAmplitude_nonneg (s : ι → ℕ) (x : EuclideanSpace ℂ ι) (m : ℕ) :
    0 ≤ sectorAmplitude s x m := norm_nonneg _

theorem sectorAmplitude_le_one (s : ι → ℕ) (x : EuclideanSpace ℂ ι)
    (hx : ‖x‖ = 1) (m : ℕ) : sectorAmplitude s x m ≤ 1 := by
  simpa [sectorAmplitude, hx] using coordinateProjection_norm_le (sectorSet s m) x

/-- The low-sector population is the sum of the squared sector amplitudes. -/
theorem lowSectorMass_eq_sum (s : ι → ℕ) (x : EuclideanSpace ℂ ι) (K : ℕ) :
    coordinateMass (lowSectorSet s K) x =
      ∑ m ∈ Finset.range (K + 1), (sectorAmplitude s x m) ^ 2 := by
  classical
  simp only [sectorAmplitude, coordinateProjection_norm_sq, coordinateMass,
    sectorSet, lowSectorSet, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : s i ≤ K
  · simp [h, Nat.lt_succ_iff, Finset.sum_ite_eq']
  · have hh : ¬ s i < K + 1 := by omega
    simp [h, hh, Finset.sum_ite_eq']

/-- A normalized vector with zero vacuum and a contractive numerical
recurrence has an explicit exponentially small actual low-sector mass. -/
theorem lowSectorMass_le (s : ι → ℕ) (x : EuclideanSpace ℂ ι)
    (hx : ‖x‖ = 1) (hzero : sectorAmplitude s x 0 = 0)
    (M L K k : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (hstep : StepBound (sectorAmplitude s x) M L q)
    (hbudget : K + k * L ≤ M) :
    coordinateMass (lowSectorSet s K) x ≤ (K : ℝ) * (q ^ (k + 1)) ^ 2 := by
  classical
  rw [lowSectorMass_eq_sum, Finset.sum_range_succ']
  simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  calc
    (∑ m ∈ Finset.range K, sectorAmplitude s x (m + 1) ^ 2) ≤
        ∑ m ∈ Finset.range K, (q ^ (k + 1)) ^ 2 := by
      apply Finset.sum_le_sum
      intro m hm
      have ha := amplitude_le_cutoff_pow (sectorAmplitude s x) M L K k q hq
        (sectorAmplitude_le_one s x hx) hstep hbudget (m + 1) (by omega)
        (by have := Finset.mem_range.mp hm; omega)
      exact pow_le_pow_left₀ (sectorAmplitude_nonneg s x (m + 1)) ha 2
    _ = _ := by simp


/-- The coordinate splitting respects the actual complex Hilbert pairing.
In particular the first coherent argument is conjugated, never silently
identified with a holomorphic polynomial evaluation. -/
theorem inner_coordinateProjection (S : Finset ι) (x y : EuclideanSpace ℂ ι) :
    inner ℂ y (coordinateProjection S x) = inner ℂ (coordinateProjection S y) x := by
  classical
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i ∈ S <;> simp [coordinateProjection, h]

theorem coordinateProjection_add_compl (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    coordinateProjection S x + coordinateProjection Sᶜ x = x := by
  classical
  ext i
  by_cases h : i ∈ S <;> simp [coordinateProjection, h]

/-- Cauchy–Schwarz after the low/high split, for actual unit vectors. -/
theorem coherent_overlap_le_split_mass (S : Finset ι) (x y : EuclideanSpace ℂ ι)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖inner ℂ y x‖ ^ 2 ≤ 2 * (coordinateMass S x + coordinateMass Sᶜ y) := by
  classical
  have hid : inner ℂ y x = inner ℂ y (coordinateProjection S x) +
      inner ℂ (coordinateProjection Sᶜ y) x := by
    rw [← inner_coordinateProjection, ← inner_add_right, coordinateProjection_add_compl]
  have hbound : ‖inner ℂ y x‖ ≤
      ‖coordinateProjection S x‖ + ‖coordinateProjection Sᶜ y‖ := by
    rw [hid]
    calc
      _ ≤ ‖inner ℂ y (coordinateProjection S x)‖ +
          ‖inner ℂ (coordinateProjection Sᶜ y) x‖ := norm_add_le _ _
      _ ≤ ‖y‖ * ‖coordinateProjection S x‖ +
          ‖coordinateProjection Sᶜ y‖ * ‖x‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ = _ := by rw [hx, hy]; ring
  rw [← coordinateProjection_norm_sq, ← coordinateProjection_norm_sq]
  nlinarith [norm_nonneg (inner ℂ y x), norm_nonneg (coordinateProjection S x),
    norm_nonneg (coordinateProjection Sᶜ y),
    sq_nonneg (‖coordinateProjection S x‖ - ‖coordinateProjection Sᶜ y‖)]

/-! ## Literal coherent tensors and their generating function -/

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev TensorHilbert (n : ℕ) (α : Type*) [Fintype α] :=
  EuclideanSpace ℂ (Fin n → α)

/-- The coordinates of the tensor power of `z` in the ordered orthonormal
basis. For `α = Bits t × Bits t` the ambient space agrees definitionally
with the bosonic coefficient space `TensorHilbert`. -/
def coherentTensor (n : ℕ) (z : EuclideanSpace ℂ α) : TensorHilbert n α :=
  WithLp.toLp 2 (fun w => ∏ i : Fin n, z (w i))

def excitationNumber {n : ℕ} (a₀ : α) (w : Fin n → α) : ℕ :=
  ∑ i : Fin n, if w i = a₀ then 0 else 1

def transverseMass (a₀ : α) (z : EuclideanSpace ℂ α) : ℝ :=
  ∑ a ∈ Finset.univ.erase a₀, ‖z a‖ ^ 2

theorem coherentTensor_coordinate_norm_sq (n : ℕ) (z : EuclideanSpace ℂ α)
    (w : Fin n → α) :
    ‖coherentTensor n z w‖ ^ 2 = ∏ i : Fin n, ‖z (w i)‖ ^ 2 := by
  simp [coherentTensor, norm_prod, Finset.prod_pow]

theorem coherentTensor_norm_sq (n : ℕ) (z : EuclideanSpace ℂ α) :
    ‖coherentTensor n z‖ ^ 2 = (‖z‖ ^ 2) ^ n := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro w hw
  exact coherentTensor_coordinate_norm_sq n z w

theorem coherentTensor_unit (n : ℕ) (z : EuclideanSpace ℂ α) (hz : ‖z‖ = 1) :
    ‖coherentTensor n z‖ = 1 := by
  have h := coherentTensor_norm_sq n z
  rw [hz] at h
  simp only [one_pow] at h
  nlinarith [norm_nonneg (coherentTensor n z)]

theorem transverseMass_nonneg (a₀ : α) (z : EuclideanSpace ℂ α) :
    0 ≤ transverseMass a₀ z := Finset.sum_nonneg fun a ha => sq_nonneg _

theorem vacuum_add_transverseMass (a₀ : α) (z : EuclideanSpace ℂ α) :
    ‖z a₀‖ ^ 2 + transverseMass a₀ z = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.add_sum_erase Finset.univ (fun a => ‖z a‖ ^ 2) (Finset.mem_univ a₀)

/-- Exact generating function of the excitation distribution. This is the
binomial generating function proved directly on actual tensor coordinates. -/
theorem coherent_excitation_generating_function (n : ℕ) (a₀ : α)
    (z : EuclideanSpace ℂ α) (r : ℝ) :
    (∑ w : Fin n → α, r ^ excitationNumber a₀ w * ‖coherentTensor n z w‖ ^ 2) =
      (‖z a₀‖ ^ 2 + r * transverseMass a₀ z) ^ n := by
  have hlocal : (∑ a : α, (r ^ (if a = a₀ then 0 else 1)) * ‖z a‖ ^ 2) =
      ‖z a₀‖ ^ 2 + r * transverseMass a₀ z := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    simp only [ite_true, pow_zero, one_mul]
    congr 1
    rw [transverseMass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    simp [Finset.ne_of_mem_erase ha]
  rw [← hlocal, Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro w hw
  rw [coherentTensor_coordinate_norm_sq, excitationNumber,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]

/-- Exponential Markov bound, with every integer cutoff retained. -/
theorem coherent_tail_le (n K : ℕ) (a₀ : α) (z : EuclideanSpace ℂ α)
    (r : ℝ) (hr : 1 ≤ r) :
    coordinateMass (lowSectorSet (excitationNumber (n := n) a₀) K)ᶜ
      (coherentTensor n z) ≤
      (‖z a₀‖ ^ 2 + r * transverseMass a₀ z) ^ n / r ^ (K + 1) := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  apply (le_div_iff₀ (pow_pos hr0 _)).mpr
  rw [coordinateMass, Finset.sum_mul]
  calc
    (∑ w ∈ (lowSectorSet (excitationNumber (n := n) a₀) K)ᶜ,
        ‖coherentTensor n z w‖ ^ 2 * r ^ (K + 1)) ≤
      ∑ w ∈ (lowSectorSet (excitationNumber (n := n) a₀) K)ᶜ,
        r ^ excitationNumber a₀ w * ‖coherentTensor n z w‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro w hw
      have hK : K + 1 ≤ excitationNumber a₀ w := by
        simp only [Finset.mem_compl, lowSectorSet, Finset.mem_filter, Finset.mem_univ,
          true_and, not_le] at hw
        omega
      nlinarith [pow_le_pow_right₀ hr hK, sq_nonneg ‖coherentTensor n z w‖]
    _ ≤ ∑ w : Fin n → α,
        r ^ excitationNumber a₀ w * ‖coherentTensor n z w‖ ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro w hw hnot
      exact mul_nonneg (pow_nonneg hr0.le _) (sq_nonneg _)
    _ = _ := coherent_excitation_generating_function n a₀ z r

/-- Specialized cap estimate: the unit tensor's high-excitation population
is at most `(1+p)^n / 2^(K+1)`, where `p` is its transverse one-site mass. -/
theorem coherent_tail_two_le (n K : ℕ) (a₀ : α) (z : EuclideanSpace ℂ α)
    (hz : ‖z‖ = 1) :
    coordinateMass (lowSectorSet (excitationNumber (n := n) a₀) K)ᶜ
      (coherentTensor n z) ≤
      (1 + transverseMass a₀ z) ^ n / (2 : ℝ) ^ (K + 1) := by
  have h := coherent_tail_le n K a₀ z 2 (by norm_num)
  have hlocal := vacuum_add_transverseMass a₀ z
  rw [hz] at hlocal
  have he : ‖z a₀‖ ^ 2 + 2 * transverseMass a₀ z = 1 + transverseMass a₀ z := by
    nlinarith
  simpa [he] using h

/-- Zero excitations really means the unique all-vacuum coordinate. -/
theorem excitationNumber_eq_zero_iff {n : ℕ} (a₀ : α) (w : Fin n → α) :
    excitationNumber a₀ w = 0 ↔ w = fun _ => a₀ := by
  constructor
  · intro h
    funext i
    have hi : (if w i = a₀ then 0 else 1 : ℕ) = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => Nat.zero_le _)).mp h
        i (Finset.mem_univ i)
    split_ifs at hi with he
    · exact he
  · rintro rfl
    simp [excitationNumber]

/-- Vacuum orthogonality forces the actual zero-excitation projection to
vanish. The vacuum here is its literal ordered-coordinate basis vector. -/
theorem sectorAmplitude_zero_of_vacuum_orthogonal {n : ℕ} (a₀ : α)
    (x : TensorHilbert n α)
    (horth : inner ℂ (EuclideanSpace.single (fun _ : Fin n => a₀) 1) x = 0) :
    sectorAmplitude (excitationNumber a₀) x 0 = 0 := by
  have hx : x (fun _ => a₀) = 0 := by
    simpa [EuclideanSpace.inner_single_left] using horth
  have hp : coordinateProjection (sectorSet (excitationNumber a₀) 0) x = 0 := by
    ext w
    by_cases hw : w = fun _ => a₀
    · subst w
      simp [coordinateProjection, hx]
    · simp [coordinateProjection, sectorSet, excitationNumber_eq_zero_iff, hw]
  simp [sectorAmplitude, hp]

/-- Finite combination of the recurrence bound and the actual coherent tail.
This is a genuine overlap theorem, not an assumed decay conclusion. -/
theorem coherent_overlap_le_recurrence_and_tail
    (n M L K k : ℕ) (a₀ : α) (x : TensorHilbert n α)
    (z : EuclideanSpace ℂ α) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hzero : sectorAmplitude (excitationNumber a₀) x 0 = 0)
    (q : ℝ) (hq : 0 ≤ q)
    (hstep : StepBound (sectorAmplitude (excitationNumber a₀) x) M L q)
    (hbudget : K + k * L ≤ M) :
    ‖inner ℂ (coherentTensor n z) x‖ ^ 2 ≤
      2 * ((K : ℝ) * (q ^ (k + 1)) ^ 2 +
        (1 + transverseMass a₀ z) ^ n / (2 : ℝ) ^ (K + 1)) := by
  have hsplit := coherent_overlap_le_split_mass
    (lowSectorSet (excitationNumber a₀) K) x (coherentTensor n z) hx
    (coherentTensor_unit n z hz)
  have hlow := lowSectorMass_le (excitationNumber a₀) x hx hzero
    M L K k q hq hstep hbudget
  have htail := coherent_tail_two_le n K a₀ z hz
  exact hsplit.trans (mul_le_mul_of_nonneg_left (add_le_add hlow htail) (by norm_num))


/-! ## Explicit real exponential rates -/

/-- Converts a natural power to a real exponential with the correct
inequality direction for a base in `(0,1)`. -/
theorem pow_le_exp_of_lower_exponent (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (j : ℕ) (a : ℝ) (ha : a ≤ j) :
    q ^ j ≤ Real.exp (Real.log q * a) := by
  rw [← Real.exp_log hq0, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp]
  exact mul_le_mul_of_nonpos_right ha (Real.log_neg hq0 hq1).le
    |>.trans_eq (mul_comm a (Real.log q))

/-- The exact coherent tail is exponentially small whenever the integer
cutoff is at least `γ*n` and the cap mass is below `γ*log 2`. -/
theorem coherent_tail_le_exp (n K : ℕ) (a₀ : α) (z : EuclideanSpace ℂ α)
    (hz : ‖z‖ = 1) (γ p : ℝ) (hp : transverseMass a₀ z ≤ p)
    (hK : γ * n ≤ K + 1) :
    coordinateMass (lowSectorSet (excitationNumber (n := n) a₀) K)ᶜ
      (coherentTensor n z) ≤ Real.exp (-(γ * Real.log 2 - p) * n) := by
  have hp0 := transverseMass_nonneg a₀ z
  have hpositive : 0 < 1 + transverseMass a₀ z := by linarith
  have hlog : Real.log (1 + transverseMass a₀ z) ≤ p := by
    have hh := Real.log_le_sub_one_of_pos hpositive
    linarith
  calc
    _ ≤ (1 + transverseMass a₀ z) ^ n / (2 : ℝ) ^ (K + 1) :=
      coherent_tail_two_le n K a₀ z hz
    _ = Real.exp ((n : ℝ) * Real.log (1 + transverseMass a₀ z) -
        (K + 1 : ℝ) * Real.log 2) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hpositive]
      norm_cast
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      push_cast
      rfl
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hlog hn,
        mul_le_mul_of_nonneg_right hK hlog2]

/-- A finite exponential estimate under the stated numerical recurrence. -/
theorem coherent_overlap_le_exp
    (n M L K k : ℕ) (a₀ : α) (x : TensorHilbert n α)
    (z : EuclideanSpace ℂ α) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hzero : sectorAmplitude (excitationNumber a₀) x 0 = 0)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hstep : StepBound (sectorAmplitude (excitationNumber a₀) x) M L q)
    (hbudget : K + k * L ≤ M)
    (η γ p : ℝ) (hk : η * n ≤ k + 1) (hK : γ * n ≤ K + 1)
    (hp : transverseMass a₀ z ≤ p) :
    ‖inner ℂ (coherentTensor n z) x‖ ^ 2 ≤
      2 * ((K : ℝ) * Real.exp (-(-2 * Real.log q * η) * n) +
        Real.exp (-(γ * Real.log 2 - p) * n)) := by
  have hs := coherent_overlap_le_split_mass
    (lowSectorSet (excitationNumber a₀) K) x (coherentTensor n z) hx
    (coherentTensor_unit n z hz)
  have hl := lowSectorMass_le (excitationNumber a₀) x hx hzero
    M L K k q hq0.le hstep hbudget
  have hpow : (q ^ (k + 1)) ^ 2 ≤ Real.exp (-(-2 * Real.log q * η) * n) := by
    have hh := pow_le_exp_of_lower_exponent q hq0 hq1 (k + 1) (η * n) (by exact_mod_cast hk)
    have hsq := pow_le_pow_left₀ (pow_nonneg hq0.le _) hh 2
    have he : Real.exp (Real.log q * (η * n)) ^ 2 =
        Real.exp (-(-2 * Real.log q * η) * n) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    exact hsq.trans_eq he
  have hlow := hl.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg K))
  have htail := coherent_tail_le_exp n K a₀ z hz γ p hp hK
  exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add hlow htail) (by norm_num))


/-- All rounding estimates needed for the manuscript's cutoff, proved with
natural division rather than suppressing the floors. -/
theorem floor_cutoff_parameters (n L : ℕ) (δ : ℝ)
    (hL : 0 < L) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hn : 2 ≤ δ * n) :
    let M := ⌊δ * n⌋₊
    let K := M / 2
    let k := (M - K) / L
    K + k * L ≤ M ∧ K ≤ n ∧
      (δ / (4 * L)) * n ≤ (k : ℝ) + 1 ∧
      (δ / 4) * n ≤ (K : ℝ) + 1 := by
  dsimp only
  let M := ⌊δ * n⌋₊
  let K := M / 2
  let k := (M - K) / L
  have hKM : K ≤ M := Nat.div_le_self M 2
  have hb : K + k * L ≤ M := by
    have hh := Nat.div_mul_le_self (M - K) L
    dsimp [k]
    omega
  have hMf : (M : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  have hfM : δ * n < (M : ℝ) + 1 := Nat.lt_floor_add_one (δ * n)
  have hMn : M ≤ n := by
    have hh : δ * (n : ℝ) ≤ n := by
      simpa using mul_le_mul_of_nonneg_right hδ1 (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)
    exact_mod_cast hMf.trans hh
  have hhalf : (2 : ℝ) * K ≤ M := by
    exact_mod_cast (show 2 * K ≤ M by dsimp [K]; omega)
  have hhalf' : (M : ℝ) ≤ 2 * K + 1 := by
    exact_mod_cast (show M ≤ 2 * K + 1 by dsimp [K]; omega)
  have hrem : ((M - K : ℕ) : ℝ) = (M : ℝ) - K := Nat.cast_sub hKM
  have hdiv : (M : ℝ) - K < (L : ℝ) * ((k : ℝ) + 1) := by
    have hh := Nat.lt_mul_div_succ (M - K) hL
    have hhh : ((M - K : ℕ) : ℝ) < (L : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast hh
    rwa [hrem] at hhh
  refine ⟨hb, hKM.trans hMn, ?_, ?_⟩
  · have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    have hh : δ * (n : ℝ) ≤ ((k : ℝ) + 1) * (4 * L) := by
      nlinarith only [hdiv, hhalf, hfM, hn]
    convert (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * L)).mpr hh using 1 <;> ring
  · nlinarith only [hfM, hhalf', hn]

/-- The manuscript's fixed cap and floor cutoff yield explicit positive
exponential rates, conditional only on the stated numerical recurrence. -/
theorem coherent_overlap_source_cutoff
    (n L : ℕ) (a₀ : α) (x : TensorHilbert n α) (z : EuclideanSpace ℂ α)
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hzero : sectorAmplitude (excitationNumber a₀) x 0 = 0)
    (δ q : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hL : 0 < L)
    (hq0 : 0 < q) (hq1 : q < 1) (hn : 2 ≤ δ * n)
    (hstep : StepBound (sectorAmplitude (excitationNumber a₀) x) ⌊δ * n⌋₊ L q)
    (hcap : transverseMass a₀ z ≤ δ / 8) :
    ‖inner ℂ (coherentTensor n z) x‖ ^ 2 ≤
      2 * ((n : ℝ) * Real.exp (-(-2 * Real.log q * (δ / (4 * L))) * n) +
        Real.exp (-((δ / 4) * Real.log 2 - δ / 8) * n)) := by
  obtain ⟨hbudget, hKn, hk, hK⟩ := floor_cutoff_parameters n L δ hL hδ.le hδ1 hn
  have hh := coherent_overlap_le_exp n ⌊δ * n⌋₊ L (⌊δ * n⌋₊ / 2)
    ((⌊δ * n⌋₊ - ⌊δ * n⌋₊ / 2) / L) a₀ x z hx hz hzero q hq0 hq1 hstep
    hbudget (δ / (4 * L)) (δ / 4) (δ / 8) hk hK hcap
  apply hh.trans
  gcongr

/-- Both rates in `coherent_overlap_source_cutoff` are strictly positive. -/
theorem source_cutoff_rates_positive (L : ℕ) (δ q : ℝ)
    (hL : 0 < L) (hδ : 0 < δ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < -2 * Real.log q * (δ / (4 * L)) ∧
      0 < (δ / 4) * Real.log 2 - δ / 8 := by
  have hlog := Real.log_neg hq0 hq1
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  constructor
  · exact mul_pos (by linarith) (div_pos hδ (by positivity))
  · have hh : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith

open Filter Topology

/-- Polynomial factors cannot defeat a strictly positive exponential rate. -/
theorem polynomial_mul_exp_neg_tendsto_zero (d : ℕ) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ d * Real.exp (-a * n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => a * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp ht
  have hdiv := hh.div_const (a ^ d)
  convert hdiv using 1
  · funext n
    simp only [Function.comp_apply, mul_pow, neg_mul]
    field_simp [ne_of_gt ha]
  · simp


/-- The explicit cap envelope vanishes even after any fixed polynomial
weight, such as a separately proved polynomial coherent-resolution factor. -/
theorem polynomial_weighted_envelope_tendsto_zero (d : ℕ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ d *
      (2 * ((n : ℝ) * Real.exp (-a * n) + Real.exp (-b * n)))) atTop (𝓝 0) := by
  have hh := ((polynomial_mul_exp_neg_tendsto_zero (d + 1) a ha).add
    (polynomial_mul_exp_neg_tendsto_zero d b hb)).const_mul 2
  convert hh using 1
  · funext n
    rw [pow_succ]
    ring
  · norm_num


/-- The polynomial prefactor can be absorbed into a slightly weaker
exponential rate. This is eventual exponential decay, not only a limit. -/
theorem envelope_eventually_le_exp (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      2 * ((n : ℝ) * Real.exp (-a * n) + Real.exp (-b * n)) ≤
        Real.exp (-c * n) := by
  let c := min a b / 2
  have hmin : 0 < min a b := lt_min ha hb
  have hc : 0 < c := div_pos hmin (by norm_num)
  have hac : 0 < a - c := by
    dsimp [c]
    have hh := min_le_left a b
    linarith
  have hbc : 0 < b - c := by
    dsimp [c]
    have hh := min_le_right a b
    linarith
  have ht := polynomial_weighted_envelope_tendsto_zero 0 (a - c) (b - c) hac hbc
  have hev : ∀ᶠ n : ℕ in atTop,
      2 * ((n : ℝ) * Real.exp (-(a - c) * n) + Real.exp (-(b - c) * n)) < 1 := by
    simpa using ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with n hn
  have hea : Real.exp (-a * n) =
      Real.exp (-(a - c) * n) * Real.exp (-c * n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have heb : Real.exp (-b * n) =
      Real.exp (-(b - c) * n) * Real.exp (-c * n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (2 * ((n : ℝ) * Real.exp (-(a - c) * n) +
        Real.exp (-(b - c) * n))) * Real.exp (-c * n) := by rw [hea, heb]; ring
    _ ≤ 1 * Real.exp (-c * n) :=
      mul_le_mul_of_nonneg_right hn.le (Real.exp_pos _).le
    _ = _ := one_mul _

/-- Fixed-cap decay is uniform in the unit input and coherent vector, once
the specified numerical recurrence is available at each width. -/
theorem coherent_overlap_eventually_exp
    (L : ℕ) (a₀ : α) (δ q : ℝ) (hL : 0 < L) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : TensorHilbert n α) (z : EuclideanSpace ℂ α),
        ‖x‖ = 1 → ‖z‖ = 1 →
        sectorAmplitude (excitationNumber a₀) x 0 = 0 →
        StepBound (sectorAmplitude (excitationNumber a₀) x) ⌊δ * n⌋₊ L q →
        transverseMass a₀ z ≤ δ / 8 →
        ‖inner ℂ (coherentTensor n z) x‖ ^ 2 ≤ Real.exp (-c * n) := by
  obtain ⟨ha, hb⟩ := source_cutoff_rates_positive L δ q hL hδ hq0 hq1
  obtain ⟨c, hc, hev⟩ := envelope_eventually_le_exp _ _ ha hb
  have hn : ∀ᶠ n : ℕ in atTop, 2 ≤ δ * (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually (eventually_ge_atTop 2)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev, hn] with n he hn
  intro x z hx hz hzero hstep hcap
  exact (coherent_overlap_source_cutoff n L a₀ x z hx hz hzero δ q hδ hδ1 hL
    hq0 hq1 hn hstep hcap).trans he

end
end AdditiveDichotomyRebuild.CoherentExcitationDecay
