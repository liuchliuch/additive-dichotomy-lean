import AdditiveDichotomyRebuild.NativeCanonicalWeilChargeRootFamily
import AdditiveDichotomyRebuild.SparseDegreeArithmetic

/-! Exact degrees and the common density-zero exceptional set for the
literal even cyclic charge sectors. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics NativeCanonicalWeilCenter
open Filter SparseDegreeArithmetic SparseWidthSeparation SparseDensityLimits ExactDyadicResonance
open scoped Matrix Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Both physical degrees at even width, indexed by the identity charge. -/
def cyclicDegree (identity : Bool) (n : ℕ) : ℝ :=
  ((2:ℝ)^n + (if identity then 2 else -1))/3

theorem identity_cubic_sector_degree_even {n : ℕ} (he : Even n) :
    (Module.finrank ℂ ((collectiveOperator canonicalCubicUnary n).eigenspace 1) : ℝ) =
      cyclicDegree true n := by
  have ht := identity_cubic_sector_degree n
  rw [he.neg_one_pow] at ht
  have hr : 3*(Module.finrank ℂ ((collectiveOperator canonicalCubicUnary n).eigenspace 1):ℝ) =
      (2:ℝ)^n+2 := by exact_mod_cast ht
  simp only [cyclicDegree,if_true]
  linarith

theorem nonreal_cubic_sector_degree_even {n : ℕ} (he : Even n) {ζ : ℂ} (hζ : ζ^3=1) (hz : ζ≠1) :
    (Module.finrank ℂ ((collectiveOperator canonicalCubicUnary n).eigenspace ζ) : ℝ) =
      cyclicDegree false n := by
  have ht := nonreal_cubic_sector_degree n ζ hζ hz
  rw [he.neg_one_pow] at ht
  have hr : 3*(Module.finrank ℂ ((collectiveOperator canonicalCubicUnary n).eigenspace ζ):ℝ) =
      (2:ℝ)^n-1 := by exact_mod_cast ht
  simp only [cyclicDegree,Bool.false_eq_true,if_false]
  linarith

private theorem cyclic_weil_shift_bound {τ : NumericalRepresentationType} {a : ℕ} {s : ℤ}
    (h : WeilTypeRestriction τ a s) : |(s:ℝ)| ≤ 2 := by
  apply WeilShift.abs_cast_le_two
  cases τ with
  | unitary =>
    change s = -((-1:ℤ)^a) at h
    rcases neg_one_pow_eq_or ℤ a with h₁ | h₂
    · rw [h,h₁]
      exact Or.inr (Or.inl (by norm_num))
    · rw [h,h₂]
      exact Or.inr (Or.inr (Or.inl (by norm_num)))
  | orthogonal => exact Or.inr (Or.inr (Or.inr h.2))
  | symplectic => exact Or.inl h.2

/-- The only binary Weil rank is the physical width. Its type is
orthogonal on the identity sector and unitary on the other two. -/
theorem cyclic_binary_degree_forces_type (identity : Bool) {n a : ℕ} {s : ℤ}
    {τ : NumericalRepresentationType} (hn : 5 ≤ n) (he : Even n)
    (hτ : WeilTypeRestriction τ a s)
    (hd : cyclicDegree identity n = ((2:ℝ)^a + (s:ℝ))/3) :
    a = n ∧ τ = if identity then .orthogonal else .unitary := by
  let u : ℤ := if identity then 2 else -1
  have hu : |(u:ℝ)| ≤ 2 := by cases identity <;> norm_num [u]
  have hs := abs_le.mp (cyclic_weil_shift_bound hτ)
  have hu' := abs_le.mp hu
  have hEq : (2:ℝ)^n + (u:ℝ) = (2:ℝ)^a + (s:ℝ) := by
    cases identity <;> simp only [cyclicDegree,Bool.false_eq_true,if_false,if_true,u,Int.cast_neg,
      Int.cast_one,Int.cast_ofNat] at hd ⊢ <;> linarith
  have hdiff : |(2:ℝ)^a-(2:ℝ)^n| ≤ 4 := abs_le.mpr ⟨by linarith [hu'.1,hs.2],by linarith [hu'.2,hs.1]⟩
  have hn' : (32:ℝ) ≤ (2:ℝ)^n := by
    rw [show (32:ℝ) = 2^(5:ℕ) by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hn
  have hnear : |(2:ℝ)^(a:ℤ)-(2:ℝ)^(n:ℤ)| < (2:ℝ)^(n:ℤ)/4 := by
    simp only [zpow_natCast]
    exact hdiff.trans_lt (by linarith)
  have ha : a=n := by exact_mod_cast zpow_eq_of_close_to_zpow hnear
  subst a
  have hsu : s=u := by exact_mod_cast (show (s:ℝ)=(u:ℝ) by linarith)
  refine ⟨rfl,?_⟩
  subst s
  cases τ with
  | unitary =>
    change u = -((-1:ℤ)^n) at hτ
    rw [he.neg_one_pow] at hτ
    cases identity <;> norm_num [u] at hτ
    all_goals norm_num [u]
  | orthogonal =>
    have ht : u=2 := hτ.2
    cases identity <;> norm_num [u] at ht
    all_goals norm_num [u]
  | symplectic => exact ((Nat.not_even_iff_odd.mpr hτ.1) he).elim

/-- The density-zero set excludes both odd-base degree sequences. -/
def cyclicDegreeExceptions (P : Finset ℕ) : Set ℕ :=
  oddDegreeExceptions P (cyclicDegree false) ∪ oddDegreeExceptions P (cyclicDegree true)

/-- At arbitrarily large common good widths all three physical degrees
exclude the bounded, extraspecial dyadic, and odd-base alternatives. -/
theorem eventually_cyclic_only_binary (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℝ) :
    HasNaturalDensityZero (cyclicDegreeExceptions P) ∧
      ∀ᶠ n : ℕ in atTop, n ∉ cyclicDegreeExceptions P → ∀ identity : Bool,
        B < cyclicDegree identity n ∧ ¬ ∃ a : ℕ, cyclicDegree identity n = (2:ℝ)^a := by
  have single (identity : Bool) :
      HasNaturalDensityZero (oddDegreeExceptions P (cyclicDegree identity)) ∧
        ∀ᶠ n in atTop, B < cyclicDegree identity n ∧ ¬ ∃ a : ℕ, cyclicDegree identity n = (2:ℝ)^a := by
    let e : ℝ := (if identity then 2 else -1)/3
    have he₀ : e ≠ 0 := by cases identity <;> norm_num [e]
    have hc : 0 < (1/3:ℝ) := by norm_num
    have hd : ∀ᶠ n : ℕ in atTop, cyclicDegree identity n = (1/3:ℝ)*(2:ℝ)^n+e := by
      apply Eventually.of_forall
      intro n
      dsimp [cyclicDegree,e]
      ring
    have he : Tendsto (fun n : ℕ => e/(2:ℝ)^n) atTop (nhds 0) :=
      by simpa only [div_eq_mul_inv,one_mul,mul_zero] using tendsto_one_div_two_pow.const_mul e
    refine ⟨sparse_oddDegreeExceptions P hP 0 (h:=1) (by decide) hc
      (d:=cyclicDegree identity) (e:=fun _ => e)
      (by simpa only [zero_add,one_mul] using hd) (by simpa only [zero_add,one_mul] using he),?_⟩
    filter_upwards [eventually_dimension_gt id hc tendsto_id hd he B,
      eventually_dyadic_occurrences_exact id hc hd he] with n hn hy
    refine ⟨hn,?_⟩
    intro h
    obtain ⟨_,_,_,_,hError⟩ := hy h
    exact he₀ hError
  obtain ⟨hz₀,h₀⟩ := single false
  obtain ⟨hz₁,h₁⟩ := single true
  refine ⟨hasNaturalDensityZero_union hz₀ hz₁,?_⟩
  filter_upwards [h₀,h₁] with n hn₀ hn₁
  intro _ identity
  cases identity
  · exact hn₀
  · exact hn₁

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
