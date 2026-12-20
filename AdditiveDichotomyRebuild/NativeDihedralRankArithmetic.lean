import AdditiveDichotomyRebuild.SparseDegreeArithmetic

/-! The multiplicity dimensions force the ordinary binary unitary
Weil branch and its exact rank outside a density-zero set. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open Filter SparseDegreeArithmetic SparseWidthSeparation SparseDensityLimits
open ExactDyadicResonance

noncomputable section

/-- The physical multiplicity degree. The flag selects the standard
two-dimensional gauge carrier rather than a one-dimensional carrier. -/
def dihedralDegree (standard : Bool) (n : ℕ) : ℝ :=
  if standard then ((2 : ℝ) ^ n - 1) / 3 else ((2 : ℝ) ^ n + 2) / 6

/-- The binary ranks forced by the two dihedral degree sequences. -/
def dihedralBinaryRank (standard : Bool) (n : ℕ) : ℕ :=
  if standard then n else n - 1

private theorem type_abs_shift_le_two {τ : NumericalRepresentationType} {a : ℕ} {s : ℤ}
    (h : WeilTypeRestriction τ a s) : |(s : ℝ)| ≤ 2 := by
  apply WeilShift.abs_cast_le_two
  cases τ with
  | unitary =>
      change s = -((-1 : ℤ) ^ a) at h
      rcases neg_one_pow_eq_or ℤ a with h₁ | h₂
      · rw [h, h₁]
        exact Or.inr (Or.inl (by norm_num))
      · rw [h, h₂]
        exact Or.inr (Or.inr (Or.inl (by norm_num)))
  | orthogonal => exact Or.inr (Or.inr (Or.inr h.2))
  | symplectic => exact Or.inl h.2

/-- Bounded Weil corrections cannot shift a large dyadic exponent. -/
private theorem isolated_binary_rank {m a : ℕ} {s u : ℤ} (hm : 4 ≤ m)
    (hu : u = 1 ∨ u = -1) (hs : |(s : ℝ)| ≤ 2)
    (h : (2 : ℝ) ^ a + (s : ℝ) = (2 : ℝ) ^ m + (u : ℝ)) :
    a = m ∧ s = u := by
  have hu' : -(1 : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1 := by
    rcases hu with rfl | rfl <;> norm_num
  have hs' := abs_le.mp hs
  have hd : |(2 : ℝ) ^ a - (2 : ℝ) ^ m| ≤ 3 :=
    abs_le.mpr ⟨by linarith [hu'.1, hs'.2], by linarith [hu'.2, hs'.1]⟩
  have hm' : (16 : ℝ) ≤ (2 : ℝ) ^ m := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
  have hnear : |(2 : ℝ) ^ (a : ℤ) - (2 : ℝ) ^ (m : ℤ)| < (2 : ℝ) ^ (m : ℤ) / 4 := by
    simp only [zpow_natCast]
    exact hd.trans_lt (by linarith)
  have ha : a = m := by exact_mod_cast zpow_eq_of_close_to_zpow hnear
  refine ⟨ha, ?_⟩
  rw [ha] at h
  exact_mod_cast (show (s : ℝ) = (u : ℝ) by linarith)

/-- A binary Weil degree of a dihedral sector has exactly the stated
rank and must be of the unitary representation type. -/
theorem dihedral_binary_degree_forces_unitary (standard : Bool) {n a : ℕ} {s : ℤ}
    {τ : NumericalRepresentationType} (hn : 5 ≤ n)
    (ht : WeilTypeRestriction τ a s)
    (hd : dihedralDegree standard n = ((2 : ℝ) ^ a + (s : ℝ)) / 3) :
    a = dihedralBinaryRank standard n ∧ (s = if standard then -1 else 1) ∧ τ = .unitary := by
  have hn' : 4 ≤ dihedralBinaryRank standard n := by
    cases standard <;> simp [dihedralBinaryRank] <;> omega
  let u : ℤ := if standard then -1 else 1
  have hu : u = 1 ∨ u = -1 := by cases standard <;> simp [u]
  have he : (2 : ℝ) ^ a + (s : ℝ) =
      (2 : ℝ) ^ (dihedralBinaryRank standard n) + (u : ℝ) := by
    cases standard
    · have h2 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
        nth_rw 1 [show n = n - 1 + 1 by omega]
        rw [pow_succ]
      simp [dihedralDegree, dihedralBinaryRank, h2, u] at hd ⊢
      linarith
    · simp [dihedralDegree, dihedralBinaryRank, u] at hd ⊢
      linarith
  obtain ⟨hRank, hShift⟩ := isolated_binary_rank hn' hu (type_abs_shift_le_two ht) he
  refine ⟨hRank, hShift, ?_⟩
  cases τ
  · rfl
  · change Even a ∧ s = 2 at ht
    cases standard <;> simp_all [u]
  · change Odd a ∧ s = -2 at ht
    cases standard <;> simp_all [u]

/-- The exceptional odd-base occurrences for both multiplicity
sequences at once. -/
def dihedralDegreeExceptions (P : Finset ℕ) : Set ℕ :=
  oddDegreeExceptions P (dihedralDegree false) ∪ oddDegreeExceptions P (dihedralDegree true)

/-- The alternatives that cannot be used at a sufficiently large good
dihedral width. The finite prime set comes from the fixed field bound. -/
def DihedralNonBinaryDegree (P : Finset ℕ) (B : ℝ) (standard : Bool) (n : ℕ) : Prop :=
  n ∈ oddDegreeExceptions P (dihedralDegree standard) ∨
    dihedralDegree standard n ≤ B ∨ (∃ a : ℕ, dihedralDegree standard n = (2 : ℝ) ^ a)

private theorem dihedral_degree_asymptotics (standard : Bool) :
    ∃ c e : ℝ, 0 < c ∧ e ≠ 0 ∧
      (∀ n, dihedralDegree standard n = c * (2 : ℝ) ^ n + e) ∧
      Tendsto (fun n : ℕ => e / (2 : ℝ) ^ n) atTop (nhds 0) := by
  let c : ℝ := if standard then 1 / 3 else 1 / 6
  let e : ℝ := if standard then -1 / 3 else 1 / 3
  refine ⟨c, e, ?_, ?_, ?_, ?_⟩
  · cases standard <;> norm_num [c]
  · cases standard <;> norm_num [e]
  · intro n
    cases standard <;> simp [dihedralDegree, c, e] <;> ring
  · simpa only [div_eq_mul_inv, one_mul, mul_zero] using tendsto_one_div_two_pow.const_mul e

/-- A common full-density set on which both actual degree sequences
exclude every non-binary alternative. -/
theorem eventually_dihedral_only_binary (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℝ) :
    HasNaturalDensityZero (dihedralDegreeExceptions P) ∧
      ∀ᶠ n : ℕ in atTop, n ∉ dihedralDegreeExceptions P →
        ∀ standard : Bool, ¬ DihedralNonBinaryDegree P B standard n := by
  have single (standard : Bool) :
      HasNaturalDensityZero (oddDegreeExceptions P (dihedralDegree standard)) ∧
        ∀ᶠ n : ℕ in atTop, n ∉ oddDegreeExceptions P (dihedralDegree standard) →
          ¬ DihedralNonBinaryDegree P B standard n := by
    obtain ⟨c, e, hc, he0, hd, he⟩ := dihedral_degree_asymptotics standard
    have hd' : ∀ᶠ n : ℕ in atTop, dihedralDegree standard n = c * (2 : ℝ) ^ n + e :=
      Eventually.of_forall hd
    have hlimit := sparse_oddDegreeExceptions P hP 0 (h := 1) (by decide) hc
      (d := dihedralDegree standard) (e := fun _ => e)
      (by simpa only [zero_add, one_mul] using hd') (by simpa only [zero_add, one_mul] using he)
    refine ⟨hlimit, ?_⟩
    filter_upwards [eventually_dimension_gt id hc tendsto_id hd' he B,
      eventually_dyadic_occurrences_exact id hc hd' he] with n hn hy
    intro hgood
    rintro (h | h | h)
    · exact hgood h
    · exact hn.not_ge h
    · obtain ⟨_, _, _, _, herr⟩ := hy h
      exact he0 herr
  obtain ⟨hz₀, h₀⟩ := single false
  obtain ⟨hz₁, h₁⟩ := single true
  refine ⟨hasNaturalDensityZero_union hz₀ hz₁, ?_⟩
  filter_upwards [h₀, h₁] with n h₀ h₁
  intro hg standard
  cases standard
  · exact h₀ (fun h => hg (Or.inl h))
  · exact h₁ (fun h => hg (Or.inr h))

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
