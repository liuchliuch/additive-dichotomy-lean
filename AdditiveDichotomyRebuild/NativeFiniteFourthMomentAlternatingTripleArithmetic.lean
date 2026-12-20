import Mathlib

/-! Exact comparisons of the signed and unsigned triple permutation
module dimensions used by the alternating-socle exclusion. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

noncomputable section

def TripleUnsignedDegree (n x : ℝ) : Prop :=
  x = n - 1 ∨ x = n * (n - 3) / 2 ∨ x = n * (n - 1) * (n - 5) / 6

def TripleSignedDegree (n x : ℝ) : Prop :=
  x = (n - 1) * (n - 2) / 2 ∨ x = (n - 1) * (n - 2) * (n - 3) / 6

private theorem triple_dimensions_order {n : ℝ} (hn : 8 ≤ n) :
    n - 1 < n * (n - 3) / 2 ∧
    n * (n - 3) / 2 < (n - 1) * (n - 2) / 2 ∧
    (n - 1) * (n - 2) / 2 + (n - 2) < n * (n - 1) * (n - 5) / 6 ∧
    n * (n - 1) * (n - 5) / 6 < (n - 1) * (n - 2) * (n - 3) / 6 := by
  have hA : 0 ≤ (n - 2) * (n - 3) := mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ n * (n - 1) * (n - 8) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The two modules have no common nontrivial constituent dimension
for alternating degree at least eight. -/
theorem triple_signed_unsigned_degree_disjoint {n x : ℝ} (hn : 8 ≤ n)
    (hU : TripleUnsignedDegree n x) (hS : TripleSignedDegree n x) : False := by
  obtain ⟨hA, hB, hC, hD⟩ := triple_dimensions_order hn
  rcases hU with h | h | h <;> rcases hS with h' | h' <;> linarith

/-- The orthogonal symmetric-traceless and antisymmetric dimensions
cannot occur in their respective triple permutation modules. -/
theorem triple_orthogonal_dimensions_incompatible {n d : ℝ} (hn : 8 ≤ n) (hd : 5 ≤ d)
    (hU : TripleUnsignedDegree n (d * (d + 1) / 2 - 1))
    (hS : TripleSignedDegree n (d * (d - 1) / 2)) : False := by
  obtain ⟨hA, hB, hC, hD⟩ := triple_dimensions_order hn
  rcases hS with hS | hS
  · have he : (d - (n - 1)) * (d + n - 2) = 0 := by linear_combination 2 * hS
    have hdn : d = n - 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by linarith))
    rw [hdn] at hU
    rcases hU with h | h | h <;> nlinarith
  · rcases hU with h | h | h <;> linarith

/-- Reversing the form sign also makes the two triple spectral
dimensions incompatible. -/
theorem triple_symplectic_dimensions_incompatible {n d : ℝ} (hn : 8 ≤ n) (hd : 5 ≤ d)
    (hU : TripleUnsignedDegree n (d * (d - 1) / 2 - 1))
    (hS : TripleSignedDegree n (d * (d + 1) / 2)) : False := by
  obtain ⟨hA,hB,hC,_⟩ := triple_dimensions_order hn
  have hsmall : 2*n < (n-2)*(n-3) := by
    have h := mul_pos (show 0 < n-6 by linarith) (show 0 < n-1 by linarith)
    nlinarith
  rcases hS with hS | hS
  · have he : (d-(n-2))*(d+n-1) = 0 := by linear_combination 2*hS
    have hdn := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by linarith))
    rw [show d = n-2 from hdn] at hU
    rcases hU with h | h | h
    · linarith
    · nlinarith
    · have hlt : (n-2)*(n-3)/2-1 < n*(n-3)/2 := by nlinarith
      linarith
  · have hgap : (n-1)*(n-2)*(n-3)/6 = n*(n-1)*(n-5)/6+(n-1) := by ring
    rw [hgap] at hS
    rcases hU with h | h | h
    · have hdn : n-2 ≤ d := by nlinarith
      have hbound : (n-2)*(n-3) ≤ d*(d-1) :=
        mul_le_mul hdn (by linarith) (by linarith) (by linarith)
      linarith
    · have he : (d-(n-1))*(d+n-2) = 0 := by linear_combination 2*h
      have hdn := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by linarith))
      have hgap' : n*(n-3)/2+1 < n*(n-1)*(n-5)/6 := by linarith
      rw [show d = n-1 from hdn] at h hS
      nlinarith
    · have hdn : d = n-2 := by nlinarith
      have hp : 0 < (n-1)*(n-2)*(n-6) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      rw [hdn] at hS
      nlinarith

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
