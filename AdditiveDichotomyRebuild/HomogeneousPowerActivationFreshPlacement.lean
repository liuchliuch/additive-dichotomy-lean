import AdditiveDichotomyRebuild.HomogeneousPowerActivationRecipeProjection
import AdditiveDichotomyRebuild.TensorCliffordReflection
import AdditiveDichotomyRebuild.LocalAdjointProductRigidity

namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics OneSitePauliAlgebra GlobalCommonDiagonal
open TensorMonomialReflection PauliNormalForm TensorCliffordReflection
open TransverseControlReduction (hermitianBracket)
open scoped BigOperators Matrix
noncomputable section

/-- Original wires retain their order; all ancillas follow them. -/
def originalBlockPlacement (n r : ℕ) : Placement n (n + r) where
  toFun := leftIndex
  inj' _ _ h := Fin.ext (congrArg (fun w : Fin (n+r) => w.val) h)

@[simp] theorem originalBlock_restrict {n r : ℕ} (x : Bits (n+r)) :
    restrict (originalBlockPlacement n r) x = leftBlock x := rfl

theorem originalBlock_range (n r : ℕ) (w : Fin (n+r)) :
    w ∈ Set.range (originalBlockPlacement n r) ↔ w.val < n := by
  constructor
  · rintro ⟨i, rfl⟩
    exact i.isLt
  · intro h
    exact ⟨⟨w.val,h⟩, rfl⟩

theorem originalBlock_agreeOff {n r : ℕ} (y x : Bits (n+r)) :
    AgreeOff (originalBlockPlacement n r) y x ↔ rightBlock y = rightBlock x := by
  constructor
  · intro h
    funext j
    apply h
    rw [originalBlock_range]
    change ¬ n+j.val<n
    omega
  · intro h w hw
    rw [originalBlock_range] at hw
    have hwge : n ≤ w.val := Nat.le_of_not_gt hw
    have hval := congrFun h ⟨w.val-n, by have := w.isLt; omega⟩
    have he : (rightIndex ⟨w.val-n, by have := w.isLt; omega⟩ : Fin (n+r)) = w := by
      apply Fin.ext
      change n+(w.val-n)=w.val
      omega
    change y _ = x _ at hval
    simpa only [he] using hval

theorem originalBlock_place {n r : ℕ} (A : QubitMatrix n) :
    place (originalBlockPlacement n r) A = blockTensor A (1 : QubitMatrix r) := by
  ext y x
  simp only [place, originalBlock_agreeOff, originalBlock_restrict, blockTensor,
    Matrix.one_apply]
  split_ifs <;> simp

theorem originalBlock_completion {n r : ℕ} (z : Bits (n+r)) (x : Bits n) :
    fillPlacement (originalBlockPlacement n r) z x = joinBits (x,rightBlock z) := by
  apply eq_of_restrict_eq_of_agreeOff (p := originalBlockPlacement n r)
  · simp
  · apply (originalBlock_agreeOff _ _).mpr
    exact ((originalBlock_agreeOff _ _).mp (fillPlacement_agreeOff _ _ _)).trans
      (rightBlock_join _ _).symm

theorem originalBlock_compression {n r : ℕ} (A : QubitMatrix n) (B : QubitMatrix r)
    (z : Bits (n+r)) :
    orderedCompression (originalBlockPlacement n r) z (blockTensor A B) =
      B (rightBlock z) (rightBlock z) • A := by
  ext y x
  simp [orderedCompression, Matrix.submatrix_apply, originalBlock_completion, mul_comm]

@[simp] theorem originalBlock_compression_identity {n r : ℕ} (A : QubitMatrix n)
    (z : Bits (n+r)) :
    orderedCompression (originalBlockPlacement n r) z
      (blockTensor A (1 : QubitMatrix r)) = A := by
  rw [originalBlock_compression]
  simp

/-- The first power port is the original wire i; the remaining ordered
ports are precisely the fresh block. -/
def freshPowerPlacement {n : ℕ} (i : Fin n) (r : ℕ) : Placement (r+1) (n+r) where
  toFun j := ⟨if j.val=0 then i.val else n+(j.val-1), by
    have := i.isLt
    have := j.isLt
    split_ifs <;> omega⟩
  inj' j k h := by
    apply Fin.ext
    have h := congrArg Fin.val h
    have := i.isLt
    dsimp at h
    split_ifs at h <;> omega

@[simp] theorem freshPowerPlacement_zero {n : ℕ} (i : Fin n) (r : ℕ) :
    freshPowerPlacement i r 0 = leftIndex i := by
  apply Fin.ext
  simp [freshPowerPlacement, leftIndex]

@[simp] theorem freshPowerPlacement_succ {n r : ℕ} (i : Fin n) (j : Fin r) :
    freshPowerPlacement i r j.succ = rightIndex j := by
  apply Fin.ext
  simp [freshPowerPlacement, rightIndex]

theorem freshPower_range {n r : ℕ} (i : Fin n) (w : Fin (n+r)) :
    w ∈ Set.range (freshPowerPlacement i r) ↔ w.val=i.val ∨ n≤w.val := by
  constructor
  · rintro ⟨j,rfl⟩
    change (if j.val=0 then i.val else n+(j.val-1))=i.val ∨
      n≤(if j.val=0 then i.val else n+(j.val-1))
    split_ifs <;> omega
  · intro h
    rcases h with h | h
    · exact ⟨0, by rw [freshPowerPlacement_zero]; exact Fin.ext h.symm⟩
    · refine ⟨⟨w.val-n+1, by have := w.isLt; omega⟩, ?_⟩
      apply Fin.ext
      change (if w.val-n+1=0 then i.val else n+(w.val-n+1-1))=w.val
      simp only [show w.val-n+1≠0 by omega, ite_false, Nat.add_sub_cancel_right]
      omega

theorem freshPower_agreeOff {n r : ℕ} (i : Fin n) (y x : Bits (n+r)) :
    AgreeOff (freshPowerPlacement i r) y x ↔
      (fun k : PortLocalAxisGeometry.OtherPort i => leftBlock y k.val) =
        (fun k : PortLocalAxisGeometry.OtherPort i => leftBlock x k.val) := by
  constructor
  · intro h
    funext k
    apply h
    rw [freshPower_range]
    have hk : k.val.val ≠ i.val := fun he => k.property (Fin.ext he)
    change ¬(k.val.val=i.val ∨ n≤k.val.val)
    have := k.val.isLt
    omega
  · intro h w hw
    rw [freshPower_range] at hw
    have hwlt : w.val<n := by omega
    have hwi : (⟨w.val,hwlt⟩ : Fin n) ≠ i := by
      intro he
      exact hw (Or.inl (congrArg Fin.val he))
    exact congrFun h ⟨⟨w.val,hwlt⟩,hwi⟩

theorem freshPower_entries {n r : ℕ} (i : Fin n) (y x : Bits (n+r)) :
    xPower (r+1) (restrict (freshPowerPlacement i r) y)
      (restrict (freshPowerPlacement i r) x) =
      pauliX (leftBlock y i) (leftBlock x i) * xPower r (rightBlock y) (rightBlock x) := by
  unfold xPower PauliSamplingCoordinates.tensor
  rw [Fin.prod_univ_succ]
  simp only [restrict, freshPowerPlacement_zero, freshPowerPlacement_succ]
  rfl

theorem freshPower_place {n r : ℕ} (i : Fin n) :
    place (freshPowerPlacement i r) (xPower (r+1)) =
      blockTensor (siteOperator i pauliX) (xPower r) := by
  ext y x
  simp only [place, freshPower_agreeOff, freshPower_entries, blockTensor, siteOperator_apply]
  split_ifs <;> simp

theorem freshPower_place_of_ge_two {n m : ℕ} (i : Fin n) (hm : 2 ≤ m) :
    ∃ p : Placement m (n+(m-1)),
      place p (xPower m) = blockTensor (siteOperator i pauliX) (xPower (m-1)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
  have he : 1+r = r+1 := by omega
  rw [he]
  exact ⟨freshPowerPlacement i r, freshPower_place i⟩

theorem blockTensor_conjTranspose {n r : ℕ} (A : QubitMatrix n) (B : QubitMatrix r) :
    (blockTensor A B).conjTranspose = blockTensor A.conjTranspose B.conjTranspose := by
  ext y x
  simp [blockTensor, Matrix.conjTranspose_apply]

theorem originalBlock_conjugation {n r : ℕ} (U A : QubitMatrix n) (B : QubitMatrix r) :
    place (originalBlockPlacement n r) U * blockTensor A B *
      (place (originalBlockPlacement n r) U).conjTranspose =
      blockTensor (U*A*U.conjTranspose) B := by
  rw [originalBlock_place, blockTensor_conjTranspose, ← blockTensor_mul, ← blockTensor_mul]
  simp

theorem native_freshPower_conjugation (G : GateLibrary) (g : Fin G.size)
    (i : Fin (G.arity g)) (r : ℕ) :
    let a : GateApplication G (G.arity g+r) := ⟨g,originalBlockPlacement (G.arity g) r⟩
    a.matrix * place (freshPowerPlacement i r) (xPower (r+1)) * a.matrix.conjTranspose =
      blockTensor (G.matrix g * siteOperator i pauliX * (G.matrix g).conjTranspose) (xPower r) := by
  change place _ _ * place _ _ * (place _ _).conjTranspose = _
  rw [freshPower_place, originalBlock_conjugation]

theorem blockTensor_bracket_original {n r : ℕ} (A C : QubitMatrix n) (B : QubitMatrix r) :
    hermitianBracket (blockTensor A (1 : QubitMatrix r)) (blockTensor C B) =
      blockTensor (hermitianBracket A C) B := by
  unfold hermitianBracket
  rw [← blockTensor_mul, ← blockTensor_mul]
  simp only [one_mul, mul_one]
  ext y x
  simp [blockTensor, mul_sub, sub_mul, mul_assoc]

theorem freshPower_square {n r : ℕ} (i : Fin n) :
    blockTensor (siteOperator i pauliX) (xPower r) *
      blockTensor (siteOperator i pauliX) (xPower r) = 1 := by
  rw [← blockTensor_mul, ← LocalAdjointProductRigidity.siteOperator_mul,
    DualRailHopping.XX, LocalAdjointProductRigidity.siteOperator_one, xPower_square,
    blockTensor_one]

theorem freshPower_conjugation {n r : ℕ} (i : Fin n) (A : QubitMatrix n) :
    blockTensor (siteOperator i pauliX) (xPower r) *
      place (originalBlockPlacement n r) A *
        blockTensor (siteOperator i pauliX) (xPower r) =
      blockTensor (wireAdX i A) (1 : QubitMatrix r) := by
  rw [originalBlock_place, ← blockTensor_mul, ← blockTensor_mul]
  simp only [wireAdX, mul_one, xPower_square]

theorem freshPower_conjugation_pin {n r : ℕ} (i : Fin n) (A : QubitMatrix n)
    (z : Bits (n+r)) :
    orderedCompression (originalBlockPlacement n r) z
      (blockTensor (siteOperator i pauliX) (xPower r) *
        place (originalBlockPlacement n r) A *
          blockTensor (siteOperator i pauliX) (xPower r)) = wireAdX i A := by
  rw [freshPower_conjugation, originalBlock_compression_identity]

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
