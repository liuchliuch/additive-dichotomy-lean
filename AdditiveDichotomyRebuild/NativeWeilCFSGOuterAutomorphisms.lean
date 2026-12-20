import CFSG.Adapters.LieModelUnitaryOuter
import CFSG.LocalAnalysis.ComponentInitial.UnitaryDiagonalOuterOrder

/-! Specialization of the pinned CFSG unitary outer-automorphism theorem
to the paper's q = 2 and large-rank regime. The diagonal quotient has odd
order gcd(n,3), whereas the full outer group has order 2*gcd(n,3).

The imported proof is AxiomMath/CFSG commit
69cb972f587a3ecc035e092253167ff2e303c962 (Apache-2.0). These statements
concern the actual projective unitary groups and their automorphisms.
Lifting automorphisms to SU and their action on Weil constituents remain
separate representation-theoretic statements. -/
namespace AdditiveDichotomyRebuild.NativeWeilCFSGOuterAutomorphisms

open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The unitary-induced outer quotient in the standard Gram model.
Its construction uses actual automorphism subgroups and a group quotient. -/
abbrev DiagonalOuter {K : Type} [Field K] (h : UnitaryFieldData 2 1 K) (n : ℕ) :=
  primeFormD h ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ⧸
    (inner (primeFormP h ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))).subgroupOf
      (primeFormD h ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))

theorem diagonal_isCyclic {K : Type} [Field K] (h : UnitaryFieldData 2 1 K)
    {n : ℕ} (hn : 16 ≤ n) : IsCyclic (DiagonalOuter h n) := by
  exact (unitary_full_diagonal_outer_order (n := n) h (by omega) (by omega)).2.1

theorem diagonal_card {K : Type} [Field K] (h : UnitaryFieldData 2 1 K)
    {n : ℕ} (hn : 16 ≤ n) : Nat.card (DiagonalOuter h n) = Nat.gcd n 3 := by
  simpa only [DiagonalOuter, pow_one, Nat.reduceAdd] using
    (unitary_full_diagonal_outer_order (n := n) h (by omega) (by omega)).2.2.1

/-- The complete outer group includes the field factor of order two. -/
theorem full_outer_card {K : Type} [Field K] (h : UnitaryFieldData 2 1 K)
    {n : ℕ} (hn : 16 ≤ n) :
    Nat.card (Outer (unitaryPSU h n)) = 2 * Nat.gcd n 3 := by
  simpa using (unitary_full_diagonal_outer_order (n := n) h (by omega) (by omega)).2.2.2.2.1

/-- The same exact conclusion for an actual group identified by CFSG's
projective special unitary model predicate. No outer-order certificate is
an input to this theorem. -/
theorem lieModel_full_outer_card {X : Type} [Group X] {n : ℕ}
    (h : CFSG.Blueprint.LieModel X .PSU n 2 1) (hn : 16 ≤ n) :
    Nat.card (Outer X) = 2 * Nat.gcd n 3 := by
  simpa using h.card_outer_psu (by omega) (by omega)

theorem gcd_three_eq_one_or_three (n : ℕ) : Nat.gcd n 3 = 1 ∨ Nat.gcd n 3 = 3 :=
  (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right n 3)

theorem diagonal_card_one_or_three {K : Type} [Field K] (h : UnitaryFieldData 2 1 K)
    {n : ℕ} (hn : 16 ≤ n) :
    Nat.card (DiagonalOuter h n) = 1 ∨ Nat.card (DiagonalOuter h n) = 3 := by
  rw [diagonal_card h hn]
  exact gcd_three_eq_one_or_three n

theorem diagonal_card_odd {K : Type} [Field K] (h : UnitaryFieldData 2 1 K)
    {n : ℕ} (hn : 16 ≤ n) : Odd (Nat.card (DiagonalOuter h n)) := by
  rcases diagonal_card_one_or_three h hn with he | he <;> rw [he] <;> decide

theorem diagonal_card_coprime {K : Type} [Field K] (h : UnitaryFieldData 2 1 K)
    {n : ℕ} (hn : 16 ≤ n) (hc : Nat.Coprime n 3) :
    Nat.card (DiagonalOuter h n) = 1 := by
  rw [diagonal_card h hn, hc.gcd_eq_one]

theorem diagonal_trivial_coprime {K : Type} [Field K] (h : UnitaryFieldData 2 1 K)
    {n : ℕ} (hn : 16 ≤ n) (hc : Nat.Coprime n 3) (a : DiagonalOuter h n) : a = 1 := by
  exact (Nat.card_eq_one_iff_unique.mp (diagonal_card_coprime h hn hc)).1.elim a 1

theorem full_outer_card_two_or_six {K : Type} [Field K] (h : UnitaryFieldData 2 1 K)
    {n : ℕ} (hn : 16 ≤ n) :
    Nat.card (Outer (unitaryPSU h n)) = 2 ∨ Nat.card (Outer (unitaryPSU h n)) = 6 := by
  rw [full_outer_card h hn]
  rcases gcd_three_eq_one_or_three n with he | he <;> simp [he]

theorem full_outer_card_coprime {K : Type} [Field K] (h : UnitaryFieldData 2 1 K)
    {n : ℕ} (hn : 16 ≤ n) (hc : Nat.Coprime n 3) :
    Nat.card (Outer (unitaryPSU h n)) = 2 := by
  rw [full_outer_card h hn, hc.gcd_eq_one]

theorem lieModel_full_outer_card_two_or_six {X : Type} [Group X] {n : ℕ}
    (h : CFSG.Blueprint.LieModel X .PSU n 2 1) (hn : 16 ≤ n) :
    Nat.card (Outer X) = 2 ∨ Nat.card (Outer X) = 6 := by
  rw [lieModel_full_outer_card h hn]
  rcases gcd_three_eq_one_or_three n with he | he <;> simp [he]

theorem lieModel_full_outer_card_coprime {X : Type} [Group X] {n : ℕ}
    (h : CFSG.Blueprint.LieModel X .PSU n 2 1) (hn : 16 ≤ n) (hc : Nat.Coprime n 3) :
    Nat.card (Outer X) = 2 := by
  rw [lieModel_full_outer_card h hn, hc.gcd_eq_one]

end
end AdditiveDichotomyRebuild.NativeWeilCFSGOuterAutomorphisms
