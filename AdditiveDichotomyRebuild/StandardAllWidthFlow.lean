import AdditiveDichotomyRebuild.StandardAllWidthFlowPauli
import AdditiveDichotomyRebuild.StandardPauliFlowSeeds
import AdditiveDichotomyRebuild.ProjectiveTracelessExponential

/-! Original standard gates generate the entire traceless skew-adjoint
Lie algebra on each register. The induction grows a Pauli support by one
actual physical port using a two-port direction and a single overlap. -/
namespace AdditiveDichotomyRebuild.StandardAllWidthFlow

open GateSemantics PauliSamplingCoordinates StandardUnaryFlow StandardPauliFlowSeeds
open ClosedMatrixFlowLie
open scoped BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private def activePorts {n : ℕ} (p : Label n) : Finset (Fin n) :=
  Finset.univ.filter (fun k => p k ≠ 0)

@[simp] private theorem mem_activePorts {n : ℕ} (p : Label n) (k : Fin n) :
    k ∈ activePorts p ↔ p k ≠ 0 := by simp [activePorts]

private def shortenedLabel {n : ℕ} (p : Label n) (i j : Fin n) (a : Fin 4) : Label n :=
  fun k => if k=i then a else if k=j then 0 else p k

private theorem activePorts_shortened_lt {n : ℕ} (p : Label n) {i j : Fin n}
    (hij : i ≠ j) (hi : p i ≠ 0) (hj : p j ≠ 0) (a : Fin 4) :
    (activePorts (shortenedLabel p i j a)).card < (activePorts p).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro k hk
    rw [mem_activePorts] at hk ⊢
    by_cases hki : k=i
    · simpa only [hki] using hi
    · by_cases hkj : k=j
      · subst k
        exact (hk (by simp [shortenedLabel, Ne.symm hij])).elim
      · simpa only [shortenedLabel, ite_eq_right hki, ite_eq_right hkj] using hk
  · intro he
    have hj' : j ∈ activePorts p := (mem_activePorts _ _).mpr hj
    rw [←he, mem_activePorts] at hj'
    exact hj' (by simp [shortenedLabel, Ne.symm hij])

private theorem pauli_extend {n : ℕ} (p : Label n) {i j : Fin n} (hij : i ≠ j)
    {b c : Fin 4} (hpq : unaryPauli b * unaryPauli c = Complex.I • unaryPauli (p i))
    (hqp : unaryPauli c * unaryPauli b = (-Complex.I) • unaryPauli (p i)) :
    ⁅Complex.I • pauli (shortenedLabel p i j b),
      Complex.I • pauli (pairLabel i j c (p j))⁆ = (-2 : ℝ) • (Complex.I • pauli p) := by
  apply pauli_skew_bracket_of_local_phase _ _ _ i
  · simpa only [shortenedLabel, pairLabel, ite_true] using hpq
  · simpa only [shortenedLabel, pairLabel, ite_true] using hqp
  · intro k hk
    by_cases hkj : k=j
    · subst k
      simp only [shortenedLabel, pairLabel, ite_eq_right (Ne.symm hij), ite_true]
      change (1 : UnaryMatrix) * unaryPauli (p j) = _ ∧ unaryPauli (p j) * 1 = _
      simp only [one_mul, mul_one, and_self]
    · simp only [shortenedLabel, pairLabel, ite_eq_right hk, ite_eq_right hkj]
      change unaryPauli (p k) * (1 : UnaryMatrix) = _ ∧ 1 * unaryPauli (p k) = _
      simp only [one_mul, mul_one, and_self]

/-- Every nonidentity Pauli tensor is an actual standard commutator flow
direction. At each step the second tensor has only two nonidentity factors. -/
theorem pauli_mem_standardCommFlow {n : ℕ} (p : Label n) (hp : p ≠ 0) :
    Complex.I • pauli p ∈ standardCommFlow n := by
  have inductionBySupport (k : ℕ) : ∀ p : Label n, (activePorts p).card = k → p ≠ 0 →
      Complex.I • pauli p ∈ standardCommFlow n := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro p hcard hp
      obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp hp
      by_cases htwo : ∃ j, j ≠ i ∧ p j ≠ 0
      · obtain ⟨j,hji,hj⟩ := htwo
        obtain ⟨b,c,hb,hc,hbc,hcb⟩ := unaryPauli_cyclic_factors hi
        let q := shortenedLabel p i j b
        let r := pairLabel i j c (p j)
        have hsmall : (activePorts q).card < k := by
          rw [←hcard]
          exact activePorts_shortened_lt p (Ne.symm hji) hi hj b
        have hqne : q ≠ 0 := by
          intro he
          have hi' := congrFun he i
          exact hb (by simpa only [q, shortenedLabel, ite_true, Pi.zero_apply] using hi')
        have hq := ih _ hsmall q rfl hqne
        have hr : Complex.I • pauli r ∈ standardCommFlow n := pair_mem i j (Ne.symm hji) hc hj
        have hbr := (standardCommFlow n).lie_mem hq hr
        rw [pauli_extend p (Ne.symm hji) hbc hcb] at hbr
        have hs := (standardCommFlow n).smul_mem (-1/2 : ℝ) hbr
        simpa only [smul_smul, show (-1/2 : ℝ)*(-2) = 1 by norm_num, one_smul] using hs
      · have he : p = singleLabel i (p i) := by
          funext j
          by_cases hji : j=i
          · subst j
            simp only [singleLabel, ite_true]
          · have hj : p j = 0 := Classical.byContradiction (fun hj => htwo ⟨j,hji,hj⟩)
            simpa only [singleLabel, ite_eq_right hji] using hj
        rw [he]
        exact single_mem i hi
  exact inductionBySupport (activePorts p).card p rfl hp

/-- Full physical Lie algebra at every width, including the vacuous
traceless direction at width zero. -/
theorem traceless_skew_mem_standardCommFlow {n : ℕ} {A : QubitMatrix n}
    (hskew : Aᴴ = -A) (htrace : Matrix.trace A = 0) : A ∈ standardCommFlow n := by
  obtain ⟨c, hc, hsum⟩ := traceless_skew_pauli_expansion hskew htrace
  rw [hsum]
  apply (standardCommFlow n).toSubmodule.sum_mem
  intro p _
  by_cases hp : p=0
  · subst p
    rw [hc, zero_smul]
    exact (standardCommFlow n).zero_mem
  · exact (standardCommFlow n).smul_mem _ (pauli_mem_standardCommFlow p hp)

theorem mem_standardCommFlow_iff {n : ℕ} {A : QubitMatrix n} :
    A ∈ standardCommFlow n ↔ Aᴴ = -A ∧ Matrix.trace A = 0 :=
  ⟨fun h => ⟨((mem_matrixFlowLieSubalgebra _ _ _).mp h).1, nativeCommFlow_trace_zero h⟩,
    fun ⟨hs,ht⟩ => traceless_skew_mem_standardCommFlow hs ht⟩

/-- The same conclusion on actual exponentials, in the pure standard
commutator closure used by the verified native compiler. -/
theorem exp_smul_mem_standardCommGroup {n : ℕ} {A : QubitMatrix n}
    (hskew : Aᴴ = -A) (htrace : Matrix.trace A = 0) (t : ℝ) :
    NormedSpace.exp (t • A) ∈ standardCommGroup n :=
  ((mem_matrixFlowLieSubalgebra _ _ _).mp (traceless_skew_mem_standardCommFlow hskew htrace)).2 t

/-- The fixed-target compiler may use an algebraic, phase-adjusted
representative of any algebraic unitary at its given width. -/
theorem exists_algebraic_phase_mem_standardCommGroup {n : ℕ} (U : QubitMatrix n)
    (hU : IsUnitary U) (hAlg : CollectiveConservation.AlgebraicMatrix U) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ IsAlgebraic ℚ z ∧ CollectiveConservation.AlgebraicMatrix (z • U) ∧
      z • U ∈ standardCommGroup n :=
  ProjectiveTracelessExponential.exists_algebraic_phase_mem_commutatorClosure
    (standardGroup n) (ClosedMatrixIdentityComponent.nativeMatrixMonoid_unitary
      StandardQuantumGateLibrary.standardLibrary n)
    (fun _ hskew htrace => traceless_skew_mem_standardCommFlow hskew htrace) U hU hAlg

end
end AdditiveDichotomyRebuild.StandardAllWidthFlow
