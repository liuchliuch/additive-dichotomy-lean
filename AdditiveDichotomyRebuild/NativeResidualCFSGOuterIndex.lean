import AdditiveDichotomyRebuild.NativeSocleCFSGOuter
import AdditiveDichotomyRebuild.NativeResidualAlmostSimpleOuter
import AdditiveDichotomyRebuild.NativeWeilCFSGOuterAutomorphisms

/-! The actual projective almost-simple index is constrained by CFSG's
full PSU outer-automorphism formula. Identifying the actual simple core
with a PSU model is explicit; the outer order and actual quotient
embedding are theorems, rather than additional certificates. -/
namespace AdditiveDichotomyRebuild.NativeResidualCFSGOuterIndex
open NativeResidualAlmostSimple NativeSocleCFSGOuter
open NativeResidualAlmostSimpleOuter NativeWeilCFSGOuterAutomorphisms
open CFSG.Blueprint
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Q : Type*} [Group Q] [Finite Q]

/-- This is the index of the original source subgroup inside its actual
projective ambient group, not an order of an unrelated abstract extension. -/
theorem index_dvd_psu_outer (A : AlmostSimpleData Q) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n p a : ℕ} (hK : LieModel K .PSU n p a)
    (hn : 3 ≤ n) (hex : ¬ (n = 3 ∧ p ^ a = 2)) :
    A.simpleSubgroup.index ∣ 2 * a * Nat.gcd n (p ^ a + 1) := by
  rw [← outer_card_of_psu_model e hK hn hex]
  exact index_dvd_card_outer A

/-- At q = 2 the complete outer order is twice the diagonal order. The
possible field factor is retained until its representation action is
analyzed. -/
theorem index_dvd_psu_two_outer (A : AlmostSimpleData Q) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hK : LieModel K .PSU n 2 1)
    (hn : 16 ≤ n) : A.simpleSubgroup.index ∣ 2 * Nat.gcd n 3 := by
  simpa using index_dvd_psu_outer A e hK (by omega) (by omega)

theorem index_dvd_six (A : AlmostSimpleData Q) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hK : LieModel K .PSU n 2 1)
    (hn : 16 ≤ n) : A.simpleSubgroup.index ∣ 6 := by
  apply (index_dvd_psu_two_outer A e hK hn).trans
  have hg := Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_right n 3)
  exact hg

theorem index_one_two_three_or_six (A : AlmostSimpleData Q) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hK : LieModel K .PSU n 2 1)
    (hn : 16 ≤ n) :
    A.simpleSubgroup.index = 1 ∨ A.simpleSubgroup.index = 2 ∨
      A.simpleSubgroup.index = 3 ∨ A.simpleSubgroup.index = 6 := by
  have hd := index_dvd_six A e hK hn
  have hle : A.simpleSubgroup.index ≤ 6 := Nat.le_of_dvd (by decide) hd
  have hne := Subgroup.index_ne_zero_of_finite (H := A.simpleSubgroup)
  interval_cases h : A.simpleSubgroup.index <;> norm_num at *

theorem index_one_or_two_of_coprime (A : AlmostSimpleData Q) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hK : LieModel K .PSU n 2 1)
    (hn : 16 ≤ n) (hc : Nat.Coprime n 3) :
    A.simpleSubgroup.index = 1 ∨ A.simpleSubgroup.index = 2 := by
  have hd := index_dvd_psu_two_outer A e hK hn
  rw [hc.gcd_eq_one,mul_one] at hd
  exact (Nat.dvd_prime Nat.prime_two).mp hd

end
end AdditiveDichotomyRebuild.NativeResidualCFSGOuterIndex
