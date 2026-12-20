import AdditiveDichotomyRebuild.PlacementUnitary
import AdditiveDichotomyRebuild.TensorFrameReflection

/-!
# Ordered placements and a common unary frame

Splitting a bit string into its ordered local bits and its unused bits
gives block matrices for placed operators. A common change of frame
on every wire then commutes with ordered placement.
-/

namespace AdditiveDichotomyRebuild.MonomialCircuitEstimator
open GateSemantics TensorFrameReflection
open TensorMonomialReflection (reindex)
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual native predicate, with ONE witness outside the gate quantifier. -/
def LibraryMonomialIn (G : GateLibrary) (V : UnaryFrame) : Prop :=
  ∀ g, IsMonomialUnitary (inFrame V (G.matrix g))

@[simp] theorem satisfiesMonomialCondition_iff (G : GateLibrary) :
    SatisfiesMonomialCondition G ↔ ∃ V, LibraryMonomialIn G V := Iff.rfl

/-! ## Arbitrary ordered placement commutes with the common frame -/

abbrev OffWire {k n : ℕ} (p : Placement k n) :=
  {w : Fin n // w ∉ Set.range p}

set_option backward.isDefEq.respectTransparency false in
/-- Occupied ports retain their order; every other wire occurs exactly once. -/
def placementWireEquiv {k n : ℕ} (p : Placement k n) :
    Fin k ⊕ OffWire p ≃ Fin n where
  toFun := Sum.elim p (fun w => w.1)
  invFun w := if h : w ∈ Set.range p then Sum.inl (Classical.choose h)
    else Sum.inr ⟨w, h⟩
  left_inv := by
    intro s
    rcases s with i | w
    · have hi : p i ∈ Set.range p := ⟨i, rfl⟩
      have hp : Classical.choose hi = i := p.injective (Classical.choose_spec hi)
      simp only [Sum.elim_inl, dif_pos hi, hp]
    · simp only [Sum.elim_inr]
      rw [dif_neg w.property]
  right_inv := by
    intro w
    by_cases hw : w ∈ Set.range p
    · simp only [dif_pos hw, Sum.elim_inl]
      exact Classical.choose_spec hw
    · simp only [dif_neg hw, Sum.elim_inr]

/-- A complete bitstring is exactly its ordered local bits and untouched bits. -/
def placementBitsEquiv {k n : ℕ} (p : Placement k n) :
    Bits n ≃ (Bits k × (OffWire p → Bit)) where
  toFun x := (restrict p x, fun w => x w.1)
  invFun uv w := Sum.elim uv.1 uv.2 ((placementWireEquiv p).symm w)
  left_inv := by
    intro x
    funext w
    have h := (placementWireEquiv p).apply_symm_apply w
    cases hs : (placementWireEquiv p).symm w with
    | inl i =>
        change Sum.elim (restrict p x) (fun w : OffWire p => x w.1)
          ((placementWireEquiv p).symm w) = x w
        rw [hs]
        exact congrArg x ((congrArg (placementWireEquiv p) hs).symm.trans h)
    | inr j =>
        change Sum.elim (restrict p x) (fun w : OffWire p => x w.1)
          ((placementWireEquiv p).symm w) = x w
        rw [hs]
        exact congrArg x ((congrArg (placementWireEquiv p) hs).symm.trans h)
  right_inv := by
    intro uv
    apply Prod.ext
    · funext i
      change Sum.elim uv.1 uv.2
        ((placementWireEquiv p).symm ((placementWireEquiv p) (Sum.inl i))) = uv.1 i
      rw [Equiv.symm_apply_apply]
      rfl
    · funext w
      change Sum.elim uv.1 uv.2
        ((placementWireEquiv p).symm ((placementWireEquiv p) (Sum.inr w))) = uv.2 w
      rw [Equiv.symm_apply_apply]
      rfl

def blockMatrix {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ := fun y x => A y.1 x.1 * B y.2 x.2

theorem blockMatrix_mul {α β : Type*} [Fintype α] [Fintype β]
    (A C : Matrix α α ℂ) (B D : Matrix β β ℂ) :
    blockMatrix (A * C) (B * D) = blockMatrix A B * blockMatrix C D := by
  classical
  ext y x
  simp only [blockMatrix, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

@[simp] theorem blockMatrix_conjTranspose {α β : Type*}
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (blockMatrix A B).conjTranspose = blockMatrix A.conjTranspose B.conjTranspose := by
  ext y x
  simp [blockMatrix, Matrix.conjTranspose_apply, mul_comm]

/-- A unary tensor power indexed by any finite set, including the unused wires. -/
def homogeneousMatrix (ι : Type*) [Fintype ι] (V : UnaryMatrix) :
    Matrix (ι → Bit) (ι → Bit) ℂ := fun y x => ∏ i, V (y i) (x i)

theorem homogeneousMatrix_mul (ι : Type*) [Fintype ι] (V W : UnaryMatrix) :
    homogeneousMatrix ι (V * W) = homogeneousMatrix ι V * homogeneousMatrix ι W := by
  classical
  ext y x
  calc
    homogeneousMatrix ι (V * W) y x =
        ∏ i : ι, ∑ b : Bit, V (y i) b * W b (x i) := rfl
    _ = ∑ z : ι → Bit, ∏ i : ι, V (y i) (z i) * W (z i) (x i) := by
      rw [Fintype.prod_sum]
    _ = (homogeneousMatrix ι V * homogeneousMatrix ι W) y x := by
      simp only [homogeneousMatrix, Matrix.mul_apply, Finset.prod_mul_distrib]

@[simp] theorem homogeneousMatrix_one (ι : Type*) [Fintype ι] :
    homogeneousMatrix ι (1 : UnaryMatrix) = 1 := by
  classical
  ext y x
  by_cases hyx : y = x
  · subst y
    simp [homogeneousMatrix, Matrix.one_apply]
  · have hi : ∃ i, y i ≠ x i := by
      by_contra h
      apply hyx
      funext i
      by_contra hne
      exact h ⟨i, hne⟩
    obtain ⟨i, hi⟩ := hi
    simp only [homogeneousMatrix, Matrix.one_apply, if_neg hyx]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

@[simp] theorem homogeneousMatrix_conjTranspose (ι : Type*) [Fintype ι]
    (V : UnaryMatrix) :
    (homogeneousMatrix ι V).conjTranspose = homogeneousMatrix ι V.conjTranspose := by
  ext y x
  simp [homogeneousMatrix, Matrix.conjTranspose_apply]

theorem homogeneousMatrix_unitary (ι : Type*) [Fintype ι]
    {V : UnaryMatrix} (hV : IsUnitary V) : IsUnitary (homogeneousMatrix ι V) := by
  classical
  constructor
  · rw [homogeneousMatrix_conjTranspose, ← homogeneousMatrix_mul, hV.1,
      homogeneousMatrix_one]
  · rw [homogeneousMatrix_conjTranspose, ← homogeneousMatrix_mul, hV.2,
      homogeneousMatrix_one]

theorem tensorPower_placement_blocks {k n : ℕ} (p : Placement k n)
    (V : UnaryMatrix) :
    tensorPower V n = reindex (placementBitsEquiv p) (placementBitsEquiv p)
      (blockMatrix (tensorPower V k) (homogeneousMatrix (OffWire p) V)) := by
  classical
  ext y x
  calc
    tensorPower V n y x =
        ∏ s : Fin k ⊕ OffWire p,
          V (y (placementWireEquiv p s)) (x (placementWireEquiv p s)) :=
      (prod_equiv (placementWireEquiv p) (fun w => V (y w) (x w))).symm
    _ = reindex (placementBitsEquiv p) (placementBitsEquiv p)
        (blockMatrix (tensorPower V k) (homogeneousMatrix (OffWire p) V)) y x := by
      rw [Fintype.prod_sum_type]
      rfl

theorem place_placement_blocks {k n : ℕ} (p : Placement k n) (U : QubitMatrix k) :
    place p U = reindex (placementBitsEquiv p) (placementBitsEquiv p)
      (blockMatrix U (1 : Matrix (OffWire p → Bit) (OffWire p → Bit) ℂ)) := by
  classical
  ext y x
  have heq : (fun w : OffWire p => y w.1) = (fun w : OffWire p => x w.1) ↔
      AgreeOff p y x := by
    constructor
    · intro h w hw
      exact congrFun h ⟨w, hw⟩
    · intro h
      funext w
      exact h w.1 w.2
  by_cases h : AgreeOff p y x
  · simp [place, reindex, blockMatrix, placementBitsEquiv, Matrix.one_apply,
      h, heq.mpr h]
  · have hne : (fun w : OffWire p => y w.1) ≠ (fun w : OffWire p => x w.1) :=
      fun hh => h (heq.mp hh)
    simp [place, reindex, blockMatrix, placementBitsEquiv, Matrix.one_apply, h, hne]

set_option backward.isDefEq.respectTransparency false in
/-- The concrete placement/frame compatibility law. The untouched tensor
factors cancel by unitarity; the ordered local factors give the native frame. -/
theorem inFrame_place {k n : ℕ} (V : UnaryFrame) (p : Placement k n)
    (U : QubitMatrix k) : inFrame V (place p U) = place p (inFrame V U) := by
  classical
  letI : DecidableEq (OffWire p) := Classical.decEq _
  let e := placementBitsEquiv p
  let A := tensorPower V.matrix k
  let B := homogeneousMatrix (OffWire p) V.matrix
  have hB : IsUnitary B := homogeneousMatrix_unitary (OffWire p) V.unitary
  rw [inFrame]
  simp only [tensorPower_placement_blocks p V.matrix,
    place_placement_blocks p U, place_placement_blocks p (inFrame V U)]
  change (reindex e e (blockMatrix A B)).conjTranspose *
      reindex e e (blockMatrix U 1) * reindex e e (blockMatrix A B) =
    reindex e e (blockMatrix (A.conjTranspose * U * A) 1)
  rw [← reindex_conjTranspose, blockMatrix_conjTranspose,
    ← reindex_mul, ← reindex_mul, ← blockMatrix_mul, ← blockMatrix_mul]
  simp only [mul_one, hB.1]

@[simp] theorem inFrame_one (V : UnaryFrame) (n : ℕ) :
    inFrame V (1 : QubitMatrix n) = 1 := by
  simpa only [inFrame, mul_one] using (tensorPower_isUnitary V.unitary n).1

theorem inFrame_mul (V : UnaryFrame) {n : ℕ} (U W : QubitMatrix n) :
    inFrame V (U * W) = inFrame V U * inFrame V W := by
  have h := (tensorPower_isUnitary V.unitary n).2
  calc
    inFrame V (U * W) =
        (tensorPower V.matrix n).conjTranspose * U *
          (tensorPower V.matrix n * (tensorPower V.matrix n).conjTranspose) *
            W * tensorPower V.matrix n := by
      rw [h]
      simp only [inFrame, mul_one, mul_assoc]
    _ = inFrame V U * inFrame V W := by simp only [inFrame, mul_assoc]

end
end AdditiveDichotomyRebuild.MonomialCircuitEstimator
