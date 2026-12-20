import AdditiveDichotomyRebuild.TensorFrameReflection
import AdditiveDichotomyRebuild.ProjectiveTower

/-!
# Disjoint tensor-square placements and width-group inclusion

A placement of a tensor square factors into two disjoint placements of
the original gate. For endpoints agreeing on untouched wires, exactly one
intermediate bit string satisfies both placement constraints. Otherwise
none does.

At each width, the width group of `tensorSquareLibrary` is a subgroup of
the original width group. The inclusion also holds for their projective
images and allows physical wire permutations, gates of arity zero, width
zero and empty libraries.
-/

namespace AdditiveDichotomyRebuild.TensorSquarePlacement

open GateSemantics TensorMonomialReflection TensorFrameReflection ProjectiveTower
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Split an arbitrary ordered placement, preserving native port order -/

def leftPorts {k l n : ℕ} (p : Placement (k + l) n) : Placement k n where
  toFun i := p (leftIndex i)
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val (p.injective h)
    exact hv

def rightPorts {k l n : ℕ} (p : Placement (k + l) n) : Placement l n where
  toFun i := p (rightIndex i)
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val (p.injective h)
    change k + i.val = k + j.val at hv
    omega

@[simp] theorem leftPorts_apply {k l n : ℕ} (p : Placement (k + l) n)
    (i : Fin k) : leftPorts p i = p (leftIndex i) := rfl

@[simp] theorem rightPorts_apply {k l n : ℕ} (p : Placement (k + l) n)
    (i : Fin l) : rightPorts p i = p (rightIndex i) := rfl

theorem leftPorts_ne_rightPorts {k l n : ℕ} (p : Placement (k + l) n)
    (i : Fin k) (j : Fin l) : leftPorts p i ≠ rightPorts p j := by
  intro h
  have hv := congrArg Fin.val (p.injective h)
  change i.val = k + j.val at hv
  have hi := i.isLt
  omega

theorem leftPorts_not_mem_rightPorts {k l n : ℕ}
    (p : Placement (k + l) n) (i : Fin k) :
    leftPorts p i ∉ Set.range (rightPorts p) := by
  rintro ⟨j, hj⟩
  exact leftPorts_ne_rightPorts p i j hj.symm

theorem rightPorts_not_mem_leftPorts {k l n : ℕ}
    (p : Placement (k + l) n) (j : Fin l) :
    rightPorts p j ∉ Set.range (leftPorts p) := by
  rintro ⟨i, hi⟩
  exact leftPorts_ne_rightPorts p i j hi

theorem splitPorts_disjoint {k l n : ℕ} (p : Placement (k + l) n) :
    Disjoint (Set.range (leftPorts p)) (Set.range (rightPorts p)) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨i, rfl⟩ hw
  exact leftPorts_not_mem_rightPorts p i hw

/-- Splitting the native ports loses no occupied wire, even for empty blocks. -/
theorem mem_range_splitPorts_iff {k l n : ℕ} (p : Placement (k + l) n)
    (w : Fin n) :
    w ∈ Set.range p ↔
      w ∈ Set.range (leftPorts p) ∨ w ∈ Set.range (rightPorts p) := by
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨s, hs⟩ := (blockIndexEquiv k l).surjective i
    rcases s with a | b
    · exact Or.inl ⟨a, congrArg p hs⟩
    · exact Or.inr ⟨b, congrArg p hs⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨leftIndex i, hi⟩
    · exact ⟨rightIndex j, hj⟩

/-! ## The unique intermediate complete bitstring -/

/-- For `place left U * place right V`, the intermediate string has the
left input bits, right output bits, and untouched input bits. -/
def middleBits {k l n : ℕ} (p : Placement (k + l) n) (y x : Bits n) : Bits n :=
  fillPlacement (rightPorts p) x (restrict (rightPorts p) y)

@[simp] theorem restrict_rightPorts_middleBits {k l n : ℕ}
    (p : Placement (k + l) n) (y x : Bits n) :
    restrict (rightPorts p) (middleBits p y x) = restrict (rightPorts p) y :=
  restrict_fillPlacement (rightPorts p) x (restrict (rightPorts p) y)

@[simp] theorem restrict_leftPorts_middleBits {k l n : ℕ}
    (p : Placement (k + l) n) (y x : Bits n) :
    restrict (leftPorts p) (middleBits p y x) = restrict (leftPorts p) x := by
  funext i
  exact fillPlacement_agreeOff (rightPorts p) x (restrict (rightPorts p) y)
    (leftPorts p i) (leftPorts_not_mem_rightPorts p i)

theorem middleBits_agreeOff_rightPorts {k l n : ℕ}
    (p : Placement (k + l) n) (y x : Bits n) :
    AgreeOff (rightPorts p) (middleBits p y x) x :=
  fillPlacement_agreeOff (rightPorts p) x (restrict (rightPorts p) y)

theorem agreeOff_leftPorts_middleBits {k l n : ℕ}
    (p : Placement (k + l) n) {y x : Bits n} (hyx : AgreeOff p y x) :
    AgreeOff (leftPorts p) y (middleBits p y x) := by
  intro w hw
  by_cases hwr : w ∈ Set.range (rightPorts p)
  · rcases hwr with ⟨j, rfl⟩
    exact (congrFun (restrict_rightPorts_middleBits p y x) j).symm
  · have hwp : w ∉ Set.range p := by
      intro hp
      rcases (mem_range_splitPorts_iff p w).mp hp with hl | hr
      · exact hw hl
      · exact hwr hr
    exact (hyx w hwp).trans ((middleBits_agreeOff_rightPorts p y x) w hwr).symm

theorem agreeOff_of_splitPorts {k l n : ℕ} (p : Placement (k + l) n)
    {y z x : Bits n} (hl : AgreeOff (leftPorts p) y z)
    (hr : AgreeOff (rightPorts p) z x) : AgreeOff p y x := by
  intro w hw
  have hwl : w ∉ Set.range (leftPorts p) := by
    intro h
    exact hw ((mem_range_splitPorts_iff p w).mpr (Or.inl h))
  have hwr : w ∉ Set.range (rightPorts p) := by
    intro h
    exact hw ((mem_range_splitPorts_iff p w).mpr (Or.inr h))
  exact (hl w hwl).trans (hr w hwr)

/-- Both unused-wire constraints force the same intermediate string. -/
theorem middleBits_unique {k l n : ℕ} (p : Placement (k + l) n)
    {y z x : Bits n} (hl : AgreeOff (leftPorts p) y z)
    (hr : AgreeOff (rightPorts p) z x) : z = middleBits p y x := by
  have hlocal : restrict (rightPorts p) z = restrict (rightPorts p) y := by
    funext j
    exact (hl (rightPorts p j) (rightPorts_not_mem_leftPorts p j)).symm
  apply eq_of_restrict_eq_of_agreeOff (p := rightPorts p)
  · exact hlocal.trans (restrict_rightPorts_middleBits p y x).symm
  · exact hr.trans (middleBits_agreeOff_rightPorts p y x).symm

/-! ## Literal matrix multiplication, with no disjoint-product hypothesis -/

/-- The proof sums over all complete intermediate strings and shows that
exactly one is allowed, or none when an untouched endpoint bit disagrees.
There is no phase ambiguity and no scalar dimension factor. -/
theorem splitPorts_mul_apply {k l n : ℕ} (p : Placement (k + l) n)
    (U : QubitMatrix k) (V : QubitMatrix l) (y x : Bits n) :
    (place (leftPorts p) U * place (rightPorts p) V) y x =
      if AgreeOff p y x then
        U (restrict (leftPorts p) y) (restrict (leftPorts p) x) *
          V (restrict (rightPorts p) y) (restrict (rightPorts p) x)
      else 0 := by
  classical
  by_cases hyx : AgreeOff p y x
  · rw [if_pos hyx, Matrix.mul_apply]
    have hsummand (z : Bits n) :
        place (leftPorts p) U y z * place (rightPorts p) V z x =
          if z = middleBits p y x then
            U (restrict (leftPorts p) y) (restrict (leftPorts p) x) *
              V (restrict (rightPorts p) y) (restrict (rightPorts p) x)
          else 0 := by
      by_cases hz : z = middleBits p y x
      · subst z
        simp only [place, if_pos (agreeOff_leftPorts_middleBits p hyx),
          if_pos (middleBits_agreeOff_rightPorts p y x),
          restrict_leftPorts_middleBits, restrict_rightPorts_middleBits,
          if_true]
      · rw [if_neg hz]
        by_cases hl : AgreeOff (leftPorts p) y z
        · have hr : ¬ AgreeOff (rightPorts p) z x := by
            intro hr
            exact hz (middleBits_unique p hl hr)
          simp only [place, if_neg hr, mul_zero]
        · simp only [place, if_neg hl, zero_mul]
    simp_rw [hsummand]
    simp
  · rw [if_neg hyx, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z hz
    by_cases hl : AgreeOff (leftPorts p) y z
    · have hr : ¬ AgreeOff (rightPorts p) z x := by
        intro hr
        exact hyx (agreeOff_of_splitPorts p hl hr)
      simp only [place, if_neg hr, mul_zero]
    · simp only [place, if_neg hl, zero_mul]

/-- Every ordered placement of the literal tensor square is a product of
two native ordered placements on the split, disjoint blocks. -/
theorem place_tensorSquareQubits {k n : ℕ} (p : Placement (k + k) n)
    (U : QubitMatrix k) :
    place p (tensorSquareQubits U) =
      place (leftPorts p) U * place (rightPorts p) U := by
  classical
  ext y x
  rw [splitPorts_mul_apply]
  rfl

/-! ## Positive native realization, with chronological circuit order -/

def leftApplication {G : GateLibrary} {n : ℕ}
    (a : GateApplication (tensorSquareLibrary G) n) : GateApplication G n where
  gate := a.gate
  placement := leftPorts a.placement

def rightApplication {G : GateLibrary} {n : ℕ}
    (a : GateApplication (tensorSquareLibrary G) n) : GateApplication G n where
  gate := a.gate
  placement := rightPorts a.placement

theorem tensorSquareApplication_matrix {G : GateLibrary} {n : ℕ}
    (a : GateApplication (tensorSquareLibrary G) n) :
    a.matrix = (leftApplication a).matrix * (rightApplication a).matrix :=
  place_tensorSquareQubits a.placement (G.matrix a.gate)

/-- The right block acts first, since later circuit gates multiply on the
left. No inverse or physical permutation is needed for this realization. -/
def expandApplication {G : GateLibrary} {n : ℕ}
    (a : GateApplication (tensorSquareLibrary G) n) : Circuit G n :=
  [rightApplication a, leftApplication a]

@[simp] theorem evaluate_expandApplication {G : GateLibrary} {n : ℕ}
    (a : GateApplication (tensorSquareLibrary G) n) :
    evaluate (expandApplication a) = a.matrix := by
  simpa only [expandApplication, evaluate_cons, evaluate_nil, one_mul] using
    (tensorSquareApplication_matrix a).symm

def expandCircuit {G : GateLibrary} {n : ℕ} :
    Circuit (tensorSquareLibrary G) n → Circuit G n
  | [] => []
  | a :: c => expandApplication a ++ expandCircuit c

@[simp] theorem evaluate_expandCircuit {G : GateLibrary} {n : ℕ}
    (c : Circuit (tensorSquareLibrary G) n) :
    evaluate (expandCircuit c) = evaluate c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
      simp only [expandCircuit, evaluate_append, ih, evaluate_expandApplication,
        evaluate_cons]

theorem length_expandCircuit {G : GateLibrary} {n : ℕ}
    (c : Circuit (tensorSquareLibrary G) n) :
    (expandCircuit c).length = 2 * c.length := by
  induction c with
  | nil => rfl
  | cons a c ih =>
      simp only [expandCircuit, List.length_append, expandApplication,
        List.length_cons, List.length_nil, ih]
      omega

/-! ## Actual matrix-unit generators and their generated groups -/

theorem nativeGateUnit_tensorSquare_eq {G : GateLibrary} {n : ℕ}
    (a : GateApplication (tensorSquareLibrary G) n) :
    nativeGateUnit a = nativeGateUnit (leftApplication a) *
      nativeGateUnit (rightApplication a) := by
  apply Units.ext
  exact tensorSquareApplication_matrix a

theorem nativeWidthGroup_tensorSquareLibrary_le (G : GateLibrary) (n : ℕ) :
    nativeWidthGroup (tensorSquareLibrary G) n ≤ nativeWidthGroup G n := by
  apply (Subgroup.closure_le _).mpr
  rintro u ⟨a, rfl⟩
  rw [nativeGateUnit_tensorSquare_eq]
  exact (nativeWidthGroup G n).mul_mem
    (nativeGateUnit_mem_nativeWidthGroup _) (nativeGateUnit_mem_nativeWidthGroup _)

/-- Physical wire permutations occur identically in the two generating
sets. Only the native gate generators need the two-placement derivation. -/
theorem widthGenerators_tensorSquareLibrary_subset (G : GateLibrary) (n : ℕ) :
    widthGenerators (tensorSquareLibrary G) n ⊆ widthGroup G n := by
  intro u hu
  rcases hu with ⟨a, rfl⟩ | ⟨σ, rfl⟩
  · rw [nativeGateUnit_tensorSquare_eq]
    exact (widthGroup G n).mul_mem
      (nativeGateUnit_mem_widthGroup _) (nativeGateUnit_mem_widthGroup _)
  · exact physicalPermutation_mem_widthGroup G σ

theorem widthGroup_tensorSquareLibrary_le (G : GateLibrary) (n : ℕ) :
    widthGroup (tensorSquareLibrary G) n ≤ widthGroup G n := by
  exact (Subgroup.closure_le _).mpr (widthGenerators_tensorSquareLibrary_subset G n)

/-! ## The same ambient scalar quotient, hence an inclusion of actual images -/

theorem nativeProjectiveWidthGroup_tensorSquareLibrary_le
    (G : GateLibrary) (n : ℕ) :
    nativeProjectiveWidthGroup (tensorSquareLibrary G) n ≤
      nativeProjectiveWidthGroup G n := by
  rintro u ⟨v, hv, rfl⟩
  exact ⟨v, nativeWidthGroup_tensorSquareLibrary_le G n hv, rfl⟩

theorem projectiveWidthGroup_tensorSquareLibrary_le (G : GateLibrary) (n : ℕ) :
    projectiveWidthGroup (tensorSquareLibrary G) n ≤ projectiveWidthGroup G n := by
  rintro u ⟨v, hv, rfl⟩
  exact ⟨v, widthGroup_tensorSquareLibrary_le G n hv, rfl⟩

theorem projectiveWidthGroup_tensorSquareLibrary_finite
    (G : GateLibrary) (n : ℕ) (h : Finite (projectiveWidthGroup G n)) :
    Finite (projectiveWidthGroup (tensorSquareLibrary G) n) := by
  letI : Finite (projectiveWidthGroup G n) := h
  let f : projectiveWidthGroup (tensorSquareLibrary G) n →
      projectiveWidthGroup G n :=
    fun u => ⟨u.1, projectiveWidthGroup_tensorSquareLibrary_le G n u.2⟩
  apply Finite.of_injective f
  intro u v huv
  apply Subtype.ext
  exact congrArg (fun z : projectiveWidthGroup G n => z.val) huv

/-- The forward finiteness implication used when replacing a finite-tower
library by its tensor square. The converse is not asserted here. -/
theorem allWidthsProjectivelyFinite_tensorSquareLibrary
    {G : GateLibrary} (h : AllWidthsProjectivelyFinite G) :
    AllWidthsProjectivelyFinite (tensorSquareLibrary G) := by
  intro n
  exact projectiveWidthGroup_tensorSquareLibrary_finite G n (h n)

/-! ## Explicit empty-library boundary case -/

/-- With no native gates, both groups consist of the same generated physical
wire permutations. No positive library size was used above. -/
theorem widthGroup_tensorSquareLibrary_eq_of_empty (G : GateLibrary)
    (hG : G.size = 0) (n : ℕ) :
    widthGroup (tensorSquareLibrary G) n = widthGroup G n := by
  apply le_antisymm (widthGroup_tensorSquareLibrary_le G n)
  apply (Subgroup.closure_le _).mpr
  intro u hu
  rcases hu with ⟨a, rfl⟩ | ⟨σ, rfl⟩
  · have ha := a.gate.isLt
    omega
  · exact physicalPermutation_mem_widthGroup (tensorSquareLibrary G) σ

end

end AdditiveDichotomyRebuild.TensorSquarePlacement
