import AdditiveDichotomyRebuild.StandardRepeatedTrials

/-! Exact joint Born law for the output flags of the disjoint repetitions.
The result can be used with any Boolean predicate on the tuple of flags. -/
namespace AdditiveDichotomyRebuild.StandardRepeatedTrials

open GateSemantics MainDichotomySpecification
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

def trialFlag {M : ℕ} (q : QuantumInstance) (r : Fin M) : Fin (1+M*q.val.width) :=
  trialWire r ⟨0,q.property⟩

@[simp] theorem trialFlag_val {M : ℕ} (q : QuantumInstance) (r : Fin M) :
    (trialFlag q r).val = 1 + r.val*q.val.width := by simp [trialFlag]

def trialOutcomes {M : ℕ} (q : QuantumInstance) (y : Bits (1+M*q.val.width)) : Fin M → Bool :=
  fun r => decide (y (trialFlag q r) = 1)

def trialMass (q : QuantumInstance) (b : Bool) : ℝ :=
  if b then acceptance q else 1 - acceptance q

private def localMass (q : QuantumInstance) (z : Bits q.val.width) : ℝ :=
  ‖quantumMatrix q z (fun _ => 0)‖^2

private def localFlag (q : QuantumInstance) (z : Bits q.val.width) : Bool :=
  decide (z ⟨0,q.property⟩ = 1)

private theorem sum_localMass (q : QuantumInstance) : ∑ z, localMass q z = 1 :=
  (quantumMatrix_isUnitary q).sum_norm_sq _

private theorem sum_localFlag_mass (q : QuantumInstance) (b : Bool) :
    (∑ z, if localFlag q z = b then localMass q z else 0) = trialMass q b := by
  have hc : (∑ z, if localFlag q z = true then localMass q z else 0) = acceptance q := by
    simp only [localMass, localFlag, acceptance, decide_eq_true_eq]
    rfl
  cases b with
  | true => exact hc
  | false =>
      have h := sum_localMass q
      have hs : (∑ z, if localFlag q z = false then localMass q z else 0) +
          (∑ z, if localFlag q z = true then localMass q z else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← h]
        apply Finset.sum_congr rfl
        intro z _
        cases localFlag q z <;> simp
      rw [hc] at hs
      exact eq_sub_of_add_eq hs

private theorem repeated_basis_mass (M : ℕ) (q : QuantumInstance) (y : Bits (1+M*q.val.width)) :
    ‖evaluate (repeatedCircuit M q) y (fun _ => 0)‖^2 =
      if y 0 = 0 then ∏ r, localMass q (restrict (trialWire r) y) else 0 := by
  rw [evaluate_repeatedCircuit]
  by_cases hy : y 0 = 0
  · simp only [hy, ite_true, one_mul, norm_prod, localMass]
    exact (Finset.prod_pow _ _ _).symm
  · simp [hy]

@[simp] theorem trialOutcomes_trialIndex_symm {M : ℕ} (q : QuantumInstance)
    (z : Bit × (Fin M → Bits q.val.width)) :
    trialOutcomes q ((trialIndex M q.val.width).symm z) = fun r => localFlag q (z.2 r) := by
  funext r
  have h := congrArg (fun a : Bit × (Fin M → Bits q.val.width) => a.2 r ⟨0,q.property⟩)
    ((trialIndex M q.val.width).apply_symm_apply z)
  have h' : ((trialIndex M q.val.width).symm z) (trialFlag q r) = z.2 r ⟨0,q.property⟩ := by
    simpa only [trialIndex_snd, restrict, trialFlag] using h
  simp [trialOutcomes, localFlag, h']

private theorem repeated_basis_mass_trialIndex_symm (M : ℕ) (q : QuantumInstance)
    (z : Bit × (Fin M → Bits q.val.width)) :
    ‖evaluate (repeatedCircuit M q) ((trialIndex M q.val.width).symm z) (fun _ => 0)‖^2 =
      if z.1 = 0 then ∏ r, localMass q (z.2 r) else 0 := by
  rw [repeated_basis_mass]
  have hf := congrArg Prod.fst ((trialIndex M q.val.width).apply_symm_apply z)
  have hs := congrArg Prod.snd ((trialIndex M q.val.width).apply_symm_apply z)
  simp only [trialIndex_fst] at hf
  rw [hf]
  by_cases h : z.1 = 0
  · simp only [h, ite_true]
    apply Finset.prod_congr rfl
    intro r _
    rw [← trialIndex_snd, hs]
  · simp [h]

private theorem prod_mass_with_flags {M : ℕ} (q : QuantumInstance)
    (z : Fin M → Bits q.val.width) (b : Fin M → Bool) :
    (if (fun r => localFlag q (z r)) = b then ∏ r, localMass q (z r) else 0) =
      ∏ r, if localFlag q (z r) = b r then localMass q (z r) else 0 := by
  by_cases h : (fun r => localFlag q (z r)) = b
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun r _ => (ite_eq_left (congrFun h r)).symm
  · have hr : ∃ r, localFlag q (z r) ≠ b r := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨r,hr⟩ := hr
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)).symm

/-- The probability of any exact flag string is the product of individual
Bernoulli masses with parameter equal to the original trial acceptance. -/
theorem repeated_outcome_mass {M : ℕ} (q : QuantumInstance) (b : Fin M → Bool) :
    (∑ y : Bits (1+M*q.val.width),
      if trialOutcomes q y = b then ‖evaluate (repeatedCircuit M q) y (fun _ => 0)‖^2 else 0) =
      ∏ r, trialMass q (b r) := by
  classical
  let e := trialIndex M q.val.width
  let f : Bits (1+M*q.val.width) → ℝ := fun y =>
    if trialOutcomes q y = b then ‖evaluate (repeatedCircuit M q) y (fun _ => 0)‖^2 else 0
  change (∑ y, f y) = _
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Bit)]
  · simp only [f, e, trialOutcomes_trialIndex_symm, repeated_basis_mass_trialIndex_symm, ite_true]
    simp_rw [prod_mass_with_flags]
    rw [← Fintype.prod_sum (fun (r : Fin M) (z : Bits q.val.width) =>
      if localFlag q z = b r then localMass q z else 0)]
    exact Finset.prod_congr rfl fun r _ => sum_localFlag_mass q (b r)
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro z _
    simp [f, e, repeated_basis_mass_trialIndex_symm, ha]
  · simp

/-- Summing over the accepting flag strings computes the Born mass of
any predicate on all flags, including a threshold predicate. -/
theorem repeated_predicate_mass (M : ℕ) (q : QuantumInstance) (p : (Fin M → Bool) → Bool) :
    (∑ y : Bits (1+M*q.val.width),
      if p (trialOutcomes q y) then ‖evaluate (repeatedCircuit M q) y (fun _ => 0)‖^2 else 0) =
      ∑ b : Fin M → Bool, if p b then ∏ r, trialMass q (b r) else 0 := by
  classical
  let B : Bits (1+M*q.val.width) → ℝ :=
    fun y => ‖evaluate (repeatedCircuit M q) y (fun _ => 0)‖^2
  calc
    _ = ∑ y, ∑ b : Fin M → Bool,
        if p b then (if trialOutcomes q y = b then B y else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      symm
      rw [Finset.sum_eq_single (trialOutcomes (M := M) q y)]
      · simp [B]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    _ = ∑ b : Fin M → Bool, if p b then
        (∑ y, if trialOutcomes q y = b then B y else 0) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun b _ => by cases p b <;> simp)
    _ = _ := by simp only [B, repeated_outcome_mass]

end
end AdditiveDichotomyRebuild.StandardRepeatedTrials
