import AdditiveDichotomyRebuild.GateSemantics
import AdditiveDichotomyRebuild.AcceptanceAmplitude

/-!
# Ordered placement, circuit unitarity and endpoint bounds

For an ordered injection `p` and fixed spectator bits, each local
bit string has a unique extension to the full register. Reindexing
a sum over these extensions in `sum_agreeOff` gives the multiplication
law `place_mul` directly from the matrix entries of `place`.

Ordered placement preserves unitarity. Circuit columns therefore have
unit norm, giving the normalization and bounds for transition
probabilities. The results include arity zero, width zero and empty
circuits.
-/

namespace AdditiveDichotomyRebuild.GateSemantics

open scoped BigOperators
open Classical

noncomputable section

/-- Replace the occupied ports by `u` in their given order and leave every
unoccupied wire equal to `x`. The preimage is unique because `p` is injective.
The definition also works when there are no occupied ports. -/
def fillPlacement {k n : ℕ} (p : Placement k n) (x : Bits n)
    (u : Bits k) : Bits n := by
  classical
  exact fun w =>
    if hw : w ∈ Set.range p then u (Classical.choose hw) else x w

@[simp] theorem restrict_fillPlacement {k n : ℕ} (p : Placement k n)
    (x : Bits n) (u : Bits k) :
    restrict p (fillPlacement p x u) = u := by
  classical
  funext i
  have hi : p i ∈ Set.range p := ⟨i, rfl⟩
  have hpreimage : Classical.choose hi = i :=
    p.injective (Classical.choose_spec hi)
  simp only [restrict, fillPlacement, dif_pos hi, hpreimage]

theorem fillPlacement_agreeOff {k n : ℕ} (p : Placement k n)
    (x : Bits n) (u : Bits k) :
    AgreeOff p (fillPlacement p x u) x := by
  classical
  intro w hw
  simp only [fillPlacement, dif_neg hw]

/-- Every string in a fixed unused-bit fiber is the completion of its local
bits. This is the inverse identity, not a cardinality argument. -/
theorem fillPlacement_restrict {k n : ℕ} (p : Placement k n)
    (x z : Bits n) (hz : AgreeOff p z x) :
    fillPlacement p x (restrict p z) = z := by
  apply eq_of_restrict_eq_of_agreeOff
  · exact restrict_fillPlacement p x (restrict p z)
  · exact (fillPlacement_agreeOff p x (restrict p z)).trans hz.symm

/-- An explicit equivalence between local strings and complete strings in a
fixed unused-bit fiber. In particular, no assumption `k > 0` is needed. -/
def placementFiberEquiv {k n : ℕ} (p : Placement k n) (x : Bits n) :
    Bits k ≃ {z : Bits n // AgreeOff p z x} where
  toFun u := ⟨fillPlacement p x u, fillPlacement_agreeOff p x u⟩
  invFun z := restrict p z.1
  left_inv u := restrict_fillPlacement p x u
  right_inv z := by
    apply Subtype.ext
    exact fillPlacement_restrict p x z.1 z.2

/-- Exact finite-sum reindexing over the unused-bit fiber. The summand is
zero outside that fiber, and restriction is a bijection on the fiber. -/
theorem sum_agreeOff {k n : ℕ} {R : Type*} [AddCommMonoid R]
    (p : Placement k n) (x : Bits n) (f : Bits k → R) :
    (∑ z : Bits n, if AgreeOff p z x then f (restrict p z) else 0) =
      ∑ u : Bits k, f u := by
  classical
  calc
    (∑ z : Bits n, if AgreeOff p z x then f (restrict p z) else 0) =
        ∑ z ∈ Finset.univ.filter (fun z => AgreeOff p z x),
          f (restrict p z) := by
            simp only [Finset.sum_filter]
    _ = ∑ u : Bits k, f u := by
      refine Finset.sum_bij (fun z _ => restrict p z) ?_ ?_ ?_ ?_
      · intro z hz
        exact Finset.mem_univ _
      · intro z hz w hw hlocal
        have hzx : AgreeOff p z x := (Finset.mem_filter.mp hz).2
        have hwx : AgreeOff p w x := (Finset.mem_filter.mp hw).2
        exact eq_of_restrict_eq_of_agreeOff hlocal (hzx.trans hwx.symm)
      · intro u hu
        refine ⟨fillPlacement p x u, ?_, ?_⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fillPlacement_agreeOff p x u⟩
        · exact restrict_fillPlacement p x u
      · intro z hz
        rfl

/-- Ordered placement preserves multiplication. This is an entrywise proof
using `sum_agreeOff`, with the inconsistent unused-bit case proved separately.
No multiplicativity premise is assumed. -/
theorem place_mul {k n : ℕ} (p : Placement k n) (U V : QubitMatrix k) :
    place p (U * V) = place p U * place p V := by
  classical
  ext y x
  by_cases hyx : AgreeOff p y x
  · calc
      place p (U * V) y x =
          ∑ u : Bits k, U (restrict p y) u * V u (restrict p x) := by
            simp only [place, if_pos hyx, Matrix.mul_apply]
      _ = ∑ z : Bits n,
          if AgreeOff p z x then
            U (restrict p y) (restrict p z) *
              V (restrict p z) (restrict p x)
          else 0 :=
            (sum_agreeOff p x
              (fun u => U (restrict p y) u * V u (restrict p x))).symm
      _ = (place p U * place p V) y x := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro z hz
        by_cases hzx : AgreeOff p z x
        · have hyz : AgreeOff p y z := hyx.trans hzx.symm
          simp only [place, if_pos hzx, if_pos hyz]
        · simp only [place, if_neg hzx, mul_zero]
  · have hzero : ∀ z : Bits n, place p U y z * place p V z x = 0 := by
      intro z
      by_cases hyz : AgreeOff p y z
      · have hzx : ¬ AgreeOff p z x := fun h => hyx (hyz.trans h)
        simp only [place, if_neg hzx, mul_zero]
      · simp only [place, if_neg hyz, zero_mul]
    calc
      place p (U * V) y x = 0 := place_apply_of_disagree p (U * V) hyx
      _ = (place p U * place p V) y x := by
        symm
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero (fun z _ => hzero z)

/-- Both concrete inverse equations survive ordered placement. -/
theorem place_isUnitary {k n : ℕ} (p : Placement k n)
    {U : QubitMatrix k} (hU : IsUnitary U) : IsUnitary (place p U) := by
  rcases hU with ⟨hleft, hright⟩
  constructor
  · rw [place_conjTranspose, ← place_mul, hleft, place_one]
  · rw [place_conjTranspose, ← place_mul, hright, place_one]

theorem GateApplication.isUnitary {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) : IsUnitary a.matrix := by
  exact place_isUnitary a.placement (G.unitary a.gate)

/-- Every chronological circuit evaluates to an actually unitary complex
matrix, including the empty list and zero-wire circuits. -/
theorem evaluate_isUnitary {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    IsUnitary (evaluate c) := by
  induction c with
  | nil =>
      simpa only [evaluate_nil] using (isUnitary_one (ι := Bits n))
  | cons a c ih =>
      simpa only [evaluate_cons] using ih.mul a.isUnitary

/-- The two existing definitions of matrix unitarity have exactly the same
content. This explicit bridge avoids an extra normalization assumption. -/
theorem isUnitary_iff_unitaryQ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) :
    IsUnitary U ↔ AcceptanceAmplitude.UnitaryQ U := by
  simp only [IsUnitary, AcceptanceAmplitude.UnitaryQ,
    AcceptanceAmplitude.dagger_eq_conjTranspose]

theorem IsUnitary.columnNormalized {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) (x : ι) :
    AcceptanceAmplitude.ColumnNormalized U x := by
  exact AcceptanceAmplitude.columnNormalized_of_unitary U
    ((isUnitary_iff_unitaryQ U).mp hU) x

/-- A complete computational input has total output probability one. -/
theorem IsUnitary.sum_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) (x : ι) :
    (∑ y : ι, ‖U y x‖ ^ 2) = 1 := by
  have h := hU.columnNormalized x
  change (∑ y : ι, AcceptanceAmplitude.probabilityWeight (U y x)) = 1 at h
  simpa only [AcceptanceAmplitude.probabilityWeight_eq_norm_sq] using h

theorem IsUnitary.entry_norm_sq_le_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : IsUnitary U) (x y : ι) : ‖U y x‖ ^ 2 ≤ 1 := by
  have hle : ‖U y x‖ ^ 2 ≤ ∑ z : ι, ‖U z x‖ ^ 2 :=
    Finset.single_le_sum (fun z _ => sq_nonneg ‖U z x‖) (Finset.mem_univ y)
  rwa [hU.sum_norm_sq x] at hle

theorem IsUnitary.entry_norm_le_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : IsUnitary U) (x y : ι) : ‖U y x‖ ≤ 1 := by
  have hsq := hU.entry_norm_sq_le_one x y
  have hnonneg := norm_nonneg (U y x)
  nlinarith

theorem evaluate_columnNormalized {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) (x : Bits n) :
    AcceptanceAmplitude.ColumnNormalized (evaluate c) x :=
  (evaluate_isUnitary c).columnNormalized x

theorem sum_probability_eq_one {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) (x : Bits n) :
    (∑ y : Bits n, probability c x y) = 1 := by
  simpa only [probability, modulus, amplitude] using
    (evaluate_isUnitary c).sum_norm_sq x

theorem modulus_le_one {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) (x y : Bits n) : modulus c x y ≤ 1 := by
  exact (evaluate_isUnitary c).entry_norm_le_one x y

theorem probability_le_one {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) (x y : Bits n) : probability c x y ≤ 1 := by
  exact (evaluate_isUnitary c).entry_norm_sq_le_one x y

theorem modulus_mem_unitInterval {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) (x y : Bits n) : modulus c x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨modulus_nonneg c x y, modulus_le_one c x y⟩

theorem probability_mem_unitInterval {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) (x y : Bits n) :
    probability c x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨probability_nonneg c x y, probability_le_one c x y⟩

/-- Acceptance-amplitude normalization for an actual evaluated circuit.
This does not claim synthesis of the controlled-acceptance predicate. -/
theorem acceptanceProbability_evaluate_mem_unitInterval
    {G : GateLibrary} {n : ℕ} (c : Circuit G n)
    (accepts : Bits n → Bool) (x : Bits n) :
    AcceptanceAmplitude.acceptanceProbability (evaluate c) accepts x ∈
      Set.Icc (0 : ℝ) 1 := by
  exact AcceptanceAmplitude.acceptanceProbability_mem_unitInterval_of_column
    (evaluate c) accepts x (evaluate_columnNormalized c x)

end

end AdditiveDichotomyRebuild.GateSemantics
