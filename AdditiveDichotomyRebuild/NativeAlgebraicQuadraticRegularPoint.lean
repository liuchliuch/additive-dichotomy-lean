import AdditiveDichotomyRebuild.NativeAlgebraicMonomialDescentBinary
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.NhdsWithin

/-! A regular real zero of a ternary quadratic form over the actual real
algebraic numbers gives a regular zero over those numbers. The proof uses
rational density and a single univariate quadratic, rather than a general
real-closed-field transfer assumption. -/
namespace AdditiveDichotomyRebuild.NativeAlgebraicQuadraticRegularPoint
open scoped BigOperators
open NativeAlgebraicMonomialPolynomialSystem
open NativeAlgebraicMonomialDescentBinary
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def value {K : Type*} [CommRing K] (A : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) : K :=
  ∑ i, ∑ j, A i j * v i * v j

def polar {K : Type*} [CommRing K] (A : Matrix (Fin 3) (Fin 3) K)
    (v w : Fin 3 → K) : K :=
  ∑ i, ∑ j, A i j * (v i * w j + w i * v j)

theorem value_line {K : Type*} [CommRing K] (A : Matrix (Fin 3) (Fin 3) K)
    (v w : Fin 3 → K) (t : K) :
    value A (fun i => v i + t * w i) = value A v + t * polar A v w + t ^ 2 * value A w := by
  simp only [value, polar, Fin.sum_univ_succ]
  ring

theorem polar_line {K : Type*} [CommRing K] (A : Matrix (Fin 3) (Fin 3) K)
    (v w : Fin 3 → K) (t : K) :
    polar A (fun i => v i + t * w i) w = polar A v w + 2 * t * value A w := by
  simp only [value, polar, Fin.sum_univ_succ]
  ring

def realMatrix (A : Matrix (Fin 3) (Fin 3) RealAlgebraic) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (A i j : ℝ)

@[simp] theorem value_coe (A : Matrix (Fin 3) (Fin 3) RealAlgebraic)
    (v : Fin 3 → RealAlgebraic) :
    value (realMatrix A) (fun i => (v i : ℝ)) = (↑(value A v) : ℝ) := by
  simp [value, realMatrix]

@[simp] theorem polar_coe (A : Matrix (Fin 3) (Fin 3) RealAlgebraic)
    (v w : Fin 3 → RealAlgebraic) :
    polar (realMatrix A) (fun i => (v i : ℝ)) (fun i => (w i : ℝ)) = (↑(polar A v w) : ℝ) := by
  simp [polar, realMatrix]

theorem continuous_value (A : Matrix (Fin 3) (Fin 3) ℝ) : Continuous (value A) := by
  unfold value
  fun_prop

theorem regular_zero_has_both_signs (A : Matrix (Fin 3) (Fin 3) ℝ)
    (v w : Fin 3 → ℝ) (hv : value A v = 0) (hw : polar A v w ≠ 0) :
    (∃ p, 0 < value A p) ∧ (∃ n, value A n < 0) := by
  let b := polar A v w
  let c := value A w
  have hb : b ≠ 0 := hw
  by_cases hc : c = 0
  · have hp : value A (fun i => v i + (1:ℝ) * w i) = b := by
      rw [value_line,hv]; change 0 + 1 * b + 1 ^ 2 * c = b; rw [hc]; ring
    have hn : value A (fun i => v i + (-1:ℝ) * w i) = -b := by
      rw [value_line,hv]; change 0 + (-1) * b + (-1) ^ 2 * c = -b; rw [hc]; ring
    rcases lt_or_gt_of_ne hb with h | h
    · exact ⟨⟨_, by rw [hn]; linarith⟩,⟨_, by rw [hp]; exact h⟩⟩
    · exact ⟨⟨_, by rw [hp]; exact h⟩,⟨_, by rw [hn]; linarith⟩⟩
  · let t := -b / (2*c)
    have ht : value A (fun i => v i + t * w i) = -(b^2) / (4*c) := by
      rw [value_line,hv]
      change 0 + t * b + t ^ 2 * c = _
      dsimp [t]
      field_simp
      <;> ring
    have hb2 : 0 < b^2 := sq_pos_of_ne_zero hb
    rcases lt_or_gt_of_ne hc with h | h
    · refine ⟨⟨(fun i => v i + t * w i), ?_⟩,⟨w,h⟩⟩
      rw [ht]
      exact div_pos_of_neg_of_neg (neg_neg_of_pos hb2) (by linarith)
    · refine ⟨⟨w,h⟩,⟨(fun i => v i + t * w i), ?_⟩⟩
      rw [ht]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hb2) (by linarith)

theorem algebraic_sign_points (A : Matrix (Fin 3) (Fin 3) RealAlgebraic)
    (hp : ∃ p, 0 < value (realMatrix A) p) (hn : ∃ n, value (realMatrix A) n < 0) :
    ∃ p n : Fin 3 → RealAlgebraic, 0 < (↑(value A p) : ℝ) ∧ (↑(value A n) : ℝ) < 0 := by
  have hd : DenseRange (fun x : Fin 3 → ℚ => fun i => (x i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨p,hp⟩ := hd.exists_mem_open
    (isOpen_lt continuous_const (continuous_value (realMatrix A))) hp
  obtain ⟨n,hn⟩ := hd.exists_mem_open
    (isOpen_lt (continuous_value (realMatrix A)) continuous_const) hn
  refine ⟨fun i => (p i : RealAlgebraic),fun i => (n i : RealAlgebraic),?_,?_⟩
  · simpa [value,realMatrix] using hp
  · simpa [value,realMatrix] using hn

/-- Opposite signs already supply a regular algebraic point: along their
line a quadratic crosses zero, and a double root cannot change sign. -/
theorem regular_algebraic_zero_of_signs (A : Matrix (Fin 3) (Fin 3) RealAlgebraic)
    (p n : Fin 3 → RealAlgebraic) (hp : 0 < (↑(value A p) : ℝ))
    (hn : (↑(value A n) : ℝ) < 0) :
    ∃ z w : Fin 3 → RealAlgebraic, value A z = 0 ∧ polar A z w ≠ 0 := by
  let w : Fin 3 → RealAlgebraic := fun i => n i - p i
  let a : RealAlgebraic := value A p
  let b : RealAlgebraic := polar A p w
  let c : RealAlgebraic := value A w
  let F : ℝ → ℝ := fun t => (a : ℝ) + (b : ℝ) * t + (c : ℝ) * t^2
  have hF0 : F 0 = (a : ℝ) := by simp [F]
  have hend : (fun i => p i + (1:RealAlgebraic) * w i) = n := by
    funext i; dsimp [w]; ring
  have hF1 : F 1 = (↑(value A n) : ℝ) := by
    have h := congrArg (fun x : RealAlgebraic => (x : ℝ)) (value_line A p w 1)
    rw [hend] at h
    simpa [F,a,b,c] using h.symm
  have hcont : Continuous F := by unfold F; fun_prop
  obtain ⟨t,ht,ht0⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
    hcont.continuousOn (show (0:ℝ) ∈ Set.Icc (F 1) (F 0) by rw [hF0,hF1]; exact ⟨hn.le,hp.le⟩)
  have hder : (b : ℝ) + 2 * t * (c : ℝ) ≠ 0 := by
    intro he
    have het := congrArg (fun x : ℝ => x*t) he
    have hroot : (a:ℝ) + (b:ℝ)*t + (c:ℝ)*t^2 = 0 := ht0
    have ha : (a:ℝ) = (c:ℝ)*t^2 := by nlinarith
    have hc : 0 < (c:ℝ) := by
      by_contra hh
      have hh' : (c:ℝ) * t^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) (sq_nonneg t)
      dsimp [a] at ha
      linarith
    have hnonneg := mul_nonneg hc.le (sq_nonneg (1-t))
    have hn' : (a:ℝ) + (b:ℝ) + (c:ℝ) < 0 := by
      have hh : F 1 < 0 := hF1.trans_lt hn
      simpa [F] using hh
    nlinarith
  let P : Polynomial RealAlgebraic := Polynomial.C a + Polynomial.C b * Polynomial.X +
    Polynomial.C c * Polynomial.X^2
  have hP : P ≠ 0 := by
    intro he
    have hh := congrArg (fun Q : Polynomial RealAlgebraic => ((Q.eval 0 : RealAlgebraic) : ℝ)) he
    have ha0 : (a:ℝ) = 0 := by simpa [P] using hh
    exact (ne_of_gt hp) ha0
  have halg : IsAlgebraic RealAlgebraic t := by
    refine ⟨P,hP,?_⟩
    simpa [P,F] using ht0
  obtain ⟨s,hs⟩ := realAlgebraic_range_of_isAlgebraic halg
  let z : Fin 3 → RealAlgebraic := fun i => p i + s*w i
  refine ⟨z,w,?_,?_⟩
  · apply (algebraMap RealAlgebraic ℝ).injective
    rw [map_zero]
    change (↑(value A (fun i => p i + s*w i)) : ℝ) = 0
    rw [value_line]
    simpa [F,← hs,a,b,c,mul_comm] using ht0
  · intro he
    have hh := congrArg (fun x : RealAlgebraic => (x:ℝ)) he
    change (↑(polar A (fun i => p i + s*w i) w) : ℝ) = 0 at hh
    rw [polar_line] at hh
    apply hder
    have htwo : ((2:RealAlgebraic):ℝ) = 2 := by
      change (algebraMap RealAlgebraic ℝ) 2 = 2
      exact map_ofNat (algebraMap RealAlgebraic ℝ) 2
    simpa [← hs,b,c,htwo] using hh

/-- Actual algebraic regular-point descent for a ternary quadratic. -/
theorem regular_algebraic_zero (A : Matrix (Fin 3) (Fin 3) RealAlgebraic)
    (v w : Fin 3 → ℝ) (hv : value (realMatrix A) v = 0)
    (hw : polar (realMatrix A) v w ≠ 0) :
    ∃ z w : Fin 3 → RealAlgebraic, value A z = 0 ∧ polar A z w ≠ 0 := by
  obtain ⟨hp,hn⟩ := regular_zero_has_both_signs (realMatrix A) v w hv hw
  obtain ⟨p,n,hp,hn⟩ := algebraic_sign_points A hp hn
  exact regular_algebraic_zero_of_signs A p n hp hn

end
end AdditiveDichotomyRebuild.NativeAlgebraicQuadraticRegularPoint
