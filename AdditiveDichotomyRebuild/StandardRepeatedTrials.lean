import AdditiveDichotomyRebuild.StandardQuantumGateLibrary
import AdditiveDichotomyRebuild.NativeFreshAncillaComposition

/-! Literal independent copies of a standard quantum circuit on disjoint
trailing registers. Wire zero is kept fresh for a later reversible
predicate circuit. -/
namespace AdditiveDichotomyRebuild.StandardRepeatedTrials

open GateSemantics MainDichotomySpecification StandardQuantumGateLibrary
open NativeFreshAncillaComposition
open scoped BigOperators Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def trialWire {M n : ℕ} (r : Fin M) : Placement n (1 + M*n) where
  toFun j := Fin.natAdd 1 (finProdFinEquiv (r,j))
  inj' := by
    intro a b e
    exact congrArg Prod.snd
      (finProdFinEquiv.injective ((Fin.natAddEmb 1).injective e))

@[simp] theorem trialWire_val {M n : ℕ} (r : Fin M) (j : Fin n) :
    (trialWire r j).val = 1 + r.val*n + j.val := by
  change 1 + (j.val + n*r.val) = _
  ac_rfl

theorem trialWire_injective {M n : ℕ} {r s : Fin M} {i j : Fin n}
    (h : trialWire r i = trialWire s j) : (r,i) = (s,j) :=
  finProdFinEquiv.injective ((Fin.natAddEmb 1).injective h)

theorem trialWire_ne_zero {M n : ℕ} (r : Fin M) (j : Fin n) :
    trialWire r j ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  simp only [trialWire_val, Fin.val_zero] at hval
  omega

/-- The first product component is wire zero. Every remaining wire
occurs once in the trial coordinates, in the original order within a trial. -/
def trialIndex (M n : ℕ) : Bits (1+M*n) ≃ Bit × (Fin M → Bits n) :=
  (bitsEquiv 1 (M*n)).trans
    (oneBitEquiv.prodCongr
      ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bit)).trans (Equiv.curry _ _ _)))

@[simp] theorem trialIndex_fst {M n : ℕ} (x : Bits (1+M*n)) :
    (trialIndex M n x).1 = x 0 := rfl

@[simp] theorem trialIndex_snd {M n : ℕ} (x : Bits (1+M*n)) (r : Fin M) :
    (trialIndex M n x).2 r = restrict (trialWire r) x := rfl

theorem agreeOff_trialWire {M n : ℕ} (r : Fin M) (y x : Bits (1+M*n)) :
    AgreeOff (trialWire r) y x ↔
      y 0 = x 0 ∧ ∀ s : Fin M, s ≠ r →
        restrict (trialWire s) y = restrict (trialWire s) x := by
  constructor
  · intro h
    refine ⟨h 0 ?_, fun s hs => ?_⟩
    · rintro ⟨i, hi⟩
      exact trialWire_ne_zero r i hi
    · funext j
      apply h
      rintro ⟨i, hi⟩
      exact hs (congrArg Prod.fst (trialWire_injective hi)).symm
  · rintro ⟨hzero, hrest⟩ w hw
    revert hw
    refine Fin.addCases (fun i => ?_) (fun p => ?_) w
    · intro _
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hzero
    · intro hw
      obtain ⟨⟨s,j⟩, rfl⟩ := finProdFinEquiv.surjective p
      have hne : s ≠ r := by
        rintro rfl
        exact hw ⟨j, rfl⟩
      exact congrFun (hrest s hne) j

private def tensorFactors {M n : ℕ} (A : Fin M → QubitMatrix n) :
    Matrix (Fin M → Bits n) (Fin M → Bits n) ℂ :=
  fun y x => ∏ r, A r (y r) (x r)

private theorem tensorFactors_mul {M n : ℕ} (A B : Fin M → QubitMatrix n) :
    tensorFactors (fun i => A i * B i) = tensorFactors A * tensorFactors B := by
  classical
  ext y x
  simp only [tensorFactors, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib

private theorem tensorFactors_one (M n : ℕ) :
    tensorFactors (fun _ : Fin M => (1 : QubitMatrix n)) = 1 := by
  classical
  ext y x
  by_cases he : y = x
  · subst y
    simp [tensorFactors]
  · have hw : ∃ r, y r ≠ x r := by
      by_contra hn
      push Not at hn
      exact he (funext hn)
    obtain ⟨r, hr⟩ := hw
    simp only [tensorFactors, Matrix.one_apply, ite_eq_right he]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private def fullTensor {M n : ℕ} (A : Fin M → QubitMatrix n) : QubitMatrix (1+M*n) :=
  ((1 : UnaryMatrix) ⊗ₖ tensorFactors A).submatrix (trialIndex M n) (trialIndex M n)

private theorem fullTensor_mul {M n : ℕ} (A B : Fin M → QubitMatrix n) :
    fullTensor (fun i => A i * B i) = fullTensor A * fullTensor B := by
  unfold fullTensor
  rw [tensorFactors_mul, Matrix.submatrix_mul_equiv _ _ (trialIndex M n)
    (trialIndex M n) (trialIndex M n), ← Matrix.mul_kronecker_mul, one_mul]

private theorem fullTensor_one (M n : ℕ) :
    fullTensor (fun _ : Fin M => (1 : QubitMatrix n)) = 1 := by
  rw [fullTensor, tensorFactors_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private theorem fullTensor_apply {M n : ℕ} (A : Fin M → QubitMatrix n)
    (y x : Bits (1+M*n)) :
    fullTensor A y x =
      (if y 0 = x 0 then 1 else 0) *
        ∏ r, A r (restrict (trialWire r) y) (restrict (trialWire r) x) := by
  simp [fullTensor, tensorFactors, Matrix.submatrix_apply, Matrix.one_apply]

private theorem place_trialWire {M n : ℕ} (r : Fin M) (U : QubitMatrix n) :
    place (trialWire r) U = fullTensor (fun s => if s = r then U else 1) := by
  classical
  ext y x
  rw [fullTensor_apply]
  by_cases h : AgreeOff (trialWire r) y x
  · rcases (agreeOff_trialWire r y x).1 h with ⟨hzero,hrest⟩
    unfold place
    rw [ite_eq_left h, ite_eq_left hzero, one_mul]
    rw [Finset.prod_eq_single r]
    · simp
    · intro s _ hs
      simp [hs, hrest s hs, Matrix.one_apply]
    · simp
  · unfold place
    rw [ite_eq_right h]
    by_cases hz : y 0 = x 0
    · have hs : ∃ s : Fin M, s ≠ r ∧
          restrict (trialWire s) y ≠ restrict (trialWire s) x := by
        by_contra hs
        push Not at hs
        exact h ((agreeOff_trialWire r y x).2 ⟨hz,hs⟩)
      obtain ⟨s,hs,he⟩ := hs
      rw [ite_eq_left hz, one_mul]
      exact (Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs, he])).symm
    · simp [hz]

def circuitCopies {M n : ℕ} (ts : List (Fin M)) (c : Circuit standardLibrary n) :
    Circuit standardLibrary (1+M*n) :=
  ts.flatMap fun r => transportCircuit (trialWire r) c

private theorem evaluate_circuitCopies {M n : ℕ} (ts : List (Fin M))
    (c : Circuit standardLibrary n) :
    evaluate (circuitCopies ts c) = fullTensor (fun r => (evaluate c)^(ts.count r)) := by
  induction ts with
  | nil => simp [circuitCopies, fullTensor_one]
  | cons r ts ih =>
      simp only [circuitCopies, List.flatMap_cons] at *
      rw [evaluate_append, ih, evaluate_transportCircuit, place_trialWire, ← fullTensor_mul]
      congr 1
      funext i
      by_cases h : i = r
      · subst i
        simp [pow_succ]
      · have h' := Ne.symm h
        simp [h, h']

def repeatedCircuit (M : ℕ) (q : QuantumInstance) :
    Circuit standardLibrary (1+M*q.val.width) :=
  circuitCopies (List.finRange M) (asNative q).circuit

theorem evaluate_repeatedCircuit (M : ℕ) (q : QuantumInstance)
    (y x : Bits (1+M*q.val.width)) :
    evaluate (repeatedCircuit M q) y x =
      (if y 0 = x 0 then 1 else 0) *
        ∏ r, quantumMatrix q (restrict (trialWire r) y) (restrict (trialWire r) x) := by
  rw [repeatedCircuit, evaluate_circuitCopies, fullTensor_apply, quantumMatrix_eq_evaluate]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  have hr : (List.finRange M).count r = 1 := by
    exact List.count_eq_one_of_mem (List.nodup_finRange M) (List.mem_finRange r)
  rw [hr, pow_one]

end
end AdditiveDichotomyRebuild.StandardRepeatedTrials
