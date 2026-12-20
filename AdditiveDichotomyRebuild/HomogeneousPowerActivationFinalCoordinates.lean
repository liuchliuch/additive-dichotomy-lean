import AdditiveDichotomyRebuild.HomogeneousPowerActivationRecipeWire
import AdditiveDichotomyRebuild.HomogeneousPowerActivationComponentTerminal
import AdditiveDichotomyRebuild.HomogeneousPowerActivationIteration

/-! Complete computational removal of identity wires and ordered surviving axes. -/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics ComputationalSlicing PauliSamplingCoordinates TensorMonomialReflection PauliNormalForm
open OneSitePauliAlgebra hiding UnaryMatrix
open scoped BigOperators Matrix Kronecker
noncomputable section

theorem orderedCompression_tensor {k n : ℕ} (p : Placement k n) (z : Bits n)
    (F : Fin n → UnaryMatrix) (hF : ∀ w, w ∉ Set.range p → F w (z w) (z w) = 1) :
    orderedCompression p z (tensor F) = tensor (fun i => F (p i)) := by
  ext y x
  change (∏ w, F w (fillPlacement p z y w) (fillPlacement p z x w)) =
    ∏ i, F (p i) (y i) (x i)
  symm
  apply Fintype.prod_of_injective p p.injective
  · intro w hw
    rw [fillPlacement_agreeOff p z y w hw, fillPlacement_agreeOff p z x w hw]
    exact hF w hw
  · intro i
    have hy := congrFun (restrict_fillPlacement p z y) i
    have hx := congrFun (restrict_fillPlacement p z x) i
    change fillPlacement p z y (p i) = y i at hy
    change fillPlacement p z x (p i) = x i at hx
    rw [hy, hx]

/-- The nonaxis X sites are enumerated explicitly, after the distinguished
axis. Identity positions are absent and hence receive complete zero pins. -/
def axisXSet {n : ℕ} (k : Fin n → Fin 3) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => k i = 1 ∧ i ≠ j)

def axisXPorts {n : ℕ} (k : Fin n → Fin 3) (j : Fin n) :
    Placement (1 + (axisXSet k j).card) n where
  toFun i := if h : i.val = 0 then j else
    slicePlacement (axisXSet k j) ⟨i.val - 1, by omega⟩
  inj' := by
    intro u v huv
    by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0
    · apply Fin.ext; omega
    · simp only [hu, hv, dite_true, dite_false] at huv
      have hmem := (range_slicePlacement_iff (axisXSet k j) j).mp
        ⟨⟨v.val - 1, by omega⟩,huv.symm⟩
      exact False.elim ((Finset.mem_filter.mp hmem).2.2 rfl)
    · simp only [hu, hv, dite_true, dite_false] at huv
      have hmem := (range_slicePlacement_iff (axisXSet k j) j).mp
        ⟨⟨u.val - 1, by omega⟩,huv⟩
      exact False.elim ((Finset.mem_filter.mp hmem).2.2 rfl)
    · simp only [hu, hv, dite_false] at huv
      have h := (slicePlacement (axisXSet k j)).injective huv
      have hval := congrArg Fin.val h
      apply Fin.ext
      simp only [Fin.val_mk] at hval
      omega

@[simp] theorem axisXPorts_head {n : ℕ} (k : Fin n → Fin 3) (j : Fin n) :
    axisXPorts k j ⟨0, by omega⟩ = j := by simp [axisXPorts]

@[simp] theorem axisXPorts_tail {n : ℕ} (k : Fin n → Fin 3) (j : Fin n)
    (i : Fin (axisXSet k j).card) :
    axisXPorts k j (Fin.natAdd 1 i) = slicePlacement (axisXSet k j) i := by
  simp [axisXPorts, Fin.natAdd]

theorem axisXPorts_range {n : ℕ} (k : Fin n → Fin 3) (j w : Fin n) :
    w ∈ Set.range (axisXPorts k j) ↔ w = j ∨ w ∈ axisXSet k j := by
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i.val = 0
    · left
      have hi0 : i = 0 := by simpa using hi
      simp [axisXPorts, hi0]
    · right
      apply (range_slicePlacement_iff _ _).mp
      refine ⟨⟨i.val-1, by omega⟩, ?_⟩
      have hi0 : i ≠ 0 := by simpa using hi
      simp [axisXPorts, hi0]
  · intro h
    rcases h with h | hw
    · subst w
      exact ⟨⟨0,by omega⟩,axisXPorts_head k j⟩
    · obtain ⟨i,hi⟩ := (range_slicePlacement_iff _ _).mpr hw
      exact ⟨Fin.natAdd 1 i,(axisXPorts_tail k j i).trans hi⟩

def axisPatternTensor {n : ℕ} (k : Fin n → Fin 3) (j : Fin n) (V : UnaryMatrix) :
    QubitMatrix n := tensor (fun i => if i = j then V else if k i = 1 then pauliX else 1)

/-- A literal ordered principal compression, with every discarded bit fixed,
turns a general I/X pattern with one axis into the canonical homogeneous form. -/
theorem compress_axisPatternTensor {n : ℕ} (k : Fin n → Fin 3) (j : Fin n)
    (V : UnaryMatrix) :
    orderedCompression (axisXPorts k j) (fun _ => 0) (axisPatternTensor k j V) =
      axisPower (axisXSet k j).card V := by
  rw [axisPatternTensor, orderedCompression_tensor]
  · ext y x
    simp only [tensor, axisPower, reindex, Matrix.kronecker_apply]
    rw [Fin.prod_univ_add]
    have hs (i : Fin (axisXSet k j).card) :
        (slicePlacement (axisXSet k j) i) ≠ j ∧ k (slicePlacement (axisXSet k j) i) = 1 := by
      have h := (range_slicePlacement_iff (axisXSet k j) _).mp ⟨i,rfl⟩
      exact ⟨(Finset.mem_filter.mp h).2.2,(Finset.mem_filter.mp h).2.1⟩
    rw [Fin.prod_univ_one]
    have hh : Fin.castAdd (axisXSet k j).card (0 : Fin 1) =
        (⟨0, by omega⟩ : Fin (1 + (axisXSet k j).card)) := rfl
    simp only [hh, axisXPorts_head, ite_true, axisXPorts_tail, (hs _).1, (hs _).2, ite_false]
    rfl
  · intro w hw
    have hw' := (axisXPorts_range k j w).not.mp hw
    have hwj : w ≠ j := fun h => hw' (Or.inl h)
    have hwk : k w ≠ 1 := by
      intro h
      exact hw' (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hwj⟩))
    simp [hwj, hwk]


theorem terminalWord_eq_axisPatternTensor {n : ℕ} (k : Fin n → Fin 3) (j : Fin n)
    (a : Fin 4) : pauli (terminalWord k j a) = axisPatternTensor k j (unaryPauli a) := by
  unfold pauli axisPatternTensor
  congr 1
  funext i
  by_cases hi : i = j
  · subst i
    simp [terminalWord]
  · simp [terminalWord, Function.update_of_ne hi, hi]
    split_ifs <;> rfl

theorem axisPatternTensor_apply {n : ℕ} (k : Fin n → Fin 3) (j : Fin n)
    (V : UnaryMatrix) (y x : Bits n) :
    axisPatternTensor k j V y x =
      (∏ i ∈ Finset.univ.erase j, (if k i = 1 then pauliX else 1) (y i) (x i)) *
        V (y j) (x j) := by
  rw [axisPatternTensor, tensor_split_entries _ j]
  simp only [ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [(Finset.mem_erase.mp hi).1]

theorem two_words_eq_axisPatternTensor {n : ℕ} (k : Fin n → Fin 3) (j : Fin n)
    (α β : ℝ) :
    (α : ℂ) • pauli (terminalWord k j 2) + (β : ℂ) • pauli (terminalWord k j 3) =
      axisPatternTensor k j (yzAxis α β) := by
  rw [terminalWord_eq_axisPatternTensor, terminalWord_eq_axisPatternTensor]
  ext y x
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, axisPatternTensor_apply]
  simp [unaryPauli, yzAxis]
  ring

/-- The additional fresh controls remain X sites; they never become new Y/Z
sites in the finite extraction. -/
def paddedPattern {n : ℕ} (k : Fin n → Fin 3) (r : ℕ) : Fin (n + r) → Fin 3 :=
  Fin.addCases k (fun _ => 1)

@[simp] theorem paddedPattern_left {n r : ℕ} (k : Fin n → Fin 3) (i : Fin n) :
    paddedPattern k r (leftIndex i) = k i := by
  change Fin.addCases k (fun _ => 1) (Fin.castAdd r i) = k i
  simp

@[simp] theorem paddedPattern_right {n r : ℕ} (k : Fin n → Fin 3) (i : Fin r) :
    paddedPattern k r (rightIndex i) = 1 := by
  change Fin.addCases k (fun _ => (1 : Fin 3)) (Fin.natAdd n i) = (1 : Fin 3)
  simp

theorem axisPatternTensor_padded {n r : ℕ} (k : Fin n → Fin 3) (j : Fin n)
    (V : UnaryMatrix) :
    blockTensor (axisPatternTensor k j V) (xPower r) =
      axisPatternTensor (paddedPattern k r) (leftIndex j) V := by
  ext y x
  symm
  change (∏ i : Fin (n+r),
    (if i = leftIndex j then V else if paddedPattern k r i = 1 then pauliX else 1)
      (y i) (x i)) = _
  rw [Fin.prod_univ_add]
  have hl (i : Fin n) : (Fin.castAdd r i = leftIndex j) ↔ i = j := by
    constructor
    · intro h
      apply Fin.ext
      exact congrArg (fun w : Fin (n+r) => w.val) h
    · intro h; subst i; rfl
  have hr (i : Fin r) : Fin.natAdd n i ≠ leftIndex j := by
    intro h
    have hv := congrArg Fin.val h
    change n + i.val = j.val at hv
    have := j.isLt
    omega
  change (∏ i : Fin n,
    (if Fin.castAdd r i = leftIndex j then V else
      if paddedPattern k r (leftIndex i) = 1 then pauliX else 1)
      (leftBlock y i) (leftBlock x i)) *
    (∏ i : Fin r,
      (if Fin.natAdd n i = leftIndex j then V else
        if paddedPattern k r (rightIndex i) = 1 then pauliX else 1)
        (rightBlock y i) (rightBlock x i)) = _
  simp only [hl, hr, ite_false, paddedPattern_left, paddedPattern_right, ite_true]
  rfl

/-- Once finite slicing has reached its real two-word expression, every
identity wire is pinned and every surviving X wire is retained. -/
theorem two_word_padded_recipe_activation {G : GateLibrary} {m n : ℕ}
    (hm : 2 ≤ m) (k : Fin n → Fin 3) (j : Fin n) (α β : ℝ)
    (hab : α ≠ 0 ∨ β ≠ 0) (r : ℕ)
    (hrecipe : Nonempty (FiniteControlRecipe G m
      (blockTensor ((α : ℂ) • pauli (terminalWord k j 2) +
        (β : ℂ) • pauli (terminalWord k j 3)) (xPower r)))) :
    ActivationEndpoint G m := by
  let k' := paddedPattern k r
  let j' : Fin (n+r) := leftIndex j
  have he : blockTensor ((α : ℂ) • pauli (terminalWord k j 2) +
      (β : ℂ) • pauli (terminalWord k j 3)) (xPower r) =
        axisPatternTensor k' j' (yzAxis α β) := by
    rw [two_words_eq_axisPatternTensor, axisPatternTensor_padded]
  have rp := (hrecipe.some.cast he).orderedCompress (axisXPorts k' j') (fun _ => 0)
  have ra := rp.cast (compress_axisPatternTensor k' j' (yzAxis α β))
  exact axisPower_recipe_activation hm α β ((yzAxis_ne_zero_iff α β).mpr hab)
    (axisXSet k' j').card ⟨ra⟩

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
