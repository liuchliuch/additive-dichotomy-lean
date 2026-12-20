import AdditiveDichotomyRebuild.NativeOrderedCompressionCoordinates
import AdditiveDichotomyRebuild.TransverseControlReductionAntisymmetric

/-!
# Literal qubit placements for the transverse overlap constructions

The product-register matrices used in transverse reduction are transported
by actual computational wire coordinates. Their copies are native ordered
placements, and their pins are complete computational compressions.
-/
namespace AdditiveDichotomyRebuild.NativeTransversePlacementCoordinates

open GateSemantics TransverseControlReduction HomogeneousPowerActivation
open NativeFreshAncillaComposition
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Two ordered head bits followed by the common n-bit tail. -/
def tailCoordinates (n : ℕ) : Bits (2 + n) ≃ ((Bit × Bit) × Bits n) :=
  (bitsEquiv 2 n).trans (Equiv.prodCongr (finTwoArrowEquiv Bit) (Equiv.refl _))

/-- One head followed by two ordered n-bit tails, in the coordinates used
by the existing `pinHeadQubits`. -/
def headCoordinates (n : ℕ) : Bits (1 + (n + n)) ≃ Bit × (Bits n × Bits n) :=
  (bitsEquiv 1 (n + n)).trans
    (Equiv.prodCongr (Equiv.funUnique (Fin 1) Bit) (TensorMonomialReflection.bitsBlockEquiv n n))

/-- Insert the distinguished original port into a disjoint head and ordered tail. -/
def insertPorts {n m : ℕ} (i : Fin (n + 1)) (h : Fin m) (t : Placement n m)
    (hh : h ∉ Set.range t) : Placement (n + 1) m where
  toFun := Fin.insertNth i h t
  inj' := by
    intro a b
    refine Fin.succAboveCases i ?_ (fun a => ?_) a
    · refine Fin.succAboveCases i ?_ (fun b => ?_) b
      · intro _; rfl
      · intro he
        exact (hh ⟨b, by simpa using he.symm⟩).elim
    · refine Fin.succAboveCases i ?_ (fun b => ?_) b
      · intro he
        exact (hh ⟨a, by simpa using he⟩).elim
      · intro he
        have hab : a = b := t.injective (by simpa using he)
        exact congrArg i.succAbove hab

@[simp] theorem insertPorts_head {n m : ℕ} (i : Fin (n + 1)) (h : Fin m)
    (t : Placement n m) (hh : h ∉ Set.range t) : insertPorts i h t hh i = h := by
  simp [insertPorts]

@[simp] theorem insertPorts_tail {n m : ℕ} (i : Fin (n + 1)) (h : Fin m)
    (t : Placement n m) (hh : h ∉ Set.range t) (j : Fin n) :
    insertPorts i h t hh (i.succAbove j) = t j := by
  simp [insertPorts]

theorem insertPorts_range {n m : ℕ} (i : Fin (n + 1)) (h : Fin m)
    (t : Placement n m) (hh : h ∉ Set.range t) :
    Set.range (insertPorts i h t hh) = Set.insert h (Set.range t) :=
  Fin.range_insertNth i h t

theorem restrict_insertPorts {n m : ℕ} (i : Fin (n + 1)) (h : Fin m)
    (t : Placement n m) (hh : h ∉ Set.range t) (x : Bits m) :
    restrict (insertPorts i h t hh) x = Fin.insertNth i (x h) (restrict t x) := by
  funext j
  refine Fin.succAboveCases i ?_ (fun j => ?_) j <;> simp [restrict, insertPorts]

private theorem head_not_tail {n : ℕ} (h : Bit) :
    Fin.castAdd n h ∉ Set.range (Fin.natAddEmb 2 : Placement n (2 + n)) := by
  rintro ⟨j, hj⟩
  have he := congrArg Fin.val hj
  have hh := h.isLt
  simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at he
  omega

def commonTailPorts {n : ℕ} (i : Fin (n + 1)) (h : Bit) : Placement (n + 1) (2 + n) :=
  insertPorts i (Fin.castAdd n h) (Fin.natAddEmb 2) (head_not_tail h)

abbrev firstPorts {n : ℕ} (i : Fin (n + 1)) := commonTailPorts i 0
abbrev secondPorts {n : ℕ} (i : Fin (n + 1)) := commonTailPorts i 1

theorem commonTailPorts_head_mem {n : ℕ} (i : Fin (n + 1)) (h b : Bit) :
    Fin.castAdd n b ∈ Set.range (commonTailPorts i h) ↔ b = h := by
  change Fin.castAdd n b ∈ Set.range (insertPorts i (Fin.castAdd n h)
    (Fin.natAddEmb 2) (head_not_tail h)) ↔ b = h
  rw [insertPorts_range]
  change (Fin.castAdd n b = Fin.castAdd n h ∨
    Fin.castAdd n b ∈ Set.range (Fin.natAddEmb 2 : Placement n (2 + n))) ↔ b = h
  simp only [Fin.castAdd_inj, head_not_tail, or_false]

theorem commonTailPorts_tail_mem {n : ℕ} (i : Fin (n + 1)) (h : Bit) (j : Fin n) :
    Fin.natAdd 2 j ∈ Set.range (commonTailPorts i h) :=
  ⟨i.succAbove j, insertPorts_tail _ _ _ _ _⟩

theorem agreeOff_firstPorts {n : ℕ} (i : Fin (n + 1)) (y x : Bits (2 + n)) :
    AgreeOff (firstPorts i) y x ↔ y (Fin.castAdd n 1) = x (Fin.castAdd n 1) := by
  constructor
  · intro h
    exact h _ (by rw [commonTailPorts_head_mem]; decide)
  · intro h w hw
    revert hw
    refine Fin.addCases (fun b hw => ?_) (fun j hw => ?_) w
    · fin_cases b
      · exact (hw ((commonTailPorts_head_mem i 0 0).mpr rfl)).elim
      · exact h
    · exact (hw (commonTailPorts_tail_mem i 0 j)).elim

theorem agreeOff_secondPorts {n : ℕ} (i : Fin (n + 1)) (y x : Bits (2 + n)) :
    AgreeOff (secondPorts i) y x ↔ y (Fin.castAdd n 0) = x (Fin.castAdd n 0) := by
  constructor
  · intro h
    exact h _ (by rw [commonTailPorts_head_mem]; decide)
  · intro h w hw
    revert hw
    refine Fin.addCases (fun b hw => ?_) (fun j hw => ?_) w
    · fin_cases b
      · exact h
      · exact (hw ((commonTailPorts_head_mem i 1 1).mpr rfl)).elim
    · exact (hw (commonTailPorts_tail_mem i 1 j)).elim

/-- The first overlap is the original matrix placed on its actual ordered ports. -/
theorem firstOverlap_coordinates {n : ℕ} (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) :
    (firstOverlap A i).submatrix (tailCoordinates n) (tailCoordinates n) = place (firstPorts i) A := by
  ext y x
  simp only [place]
  rw [agreeOff_firstPorts]
  simp only [firstPorts, commonTailPorts, restrict_insertPorts]
  rfl

theorem secondOverlap_coordinates {n : ℕ} (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) :
    (secondOverlap A i).submatrix (tailCoordinates n) (tailCoordinates n) = place (secondPorts i) A := by
  ext y x
  simp only [place]
  rw [agreeOff_secondPorts]
  simp only [secondPorts, commonTailPorts, restrict_insertPorts]
  rfl


/-- The two disjoint tail embeddings after the common head wire. -/
def firstTailWires (n : ℕ) : Placement n (1 + (n + n)) :=
  (Fin.castAddEmb n).trans (Fin.natAddEmb 1)

def secondTailWires (n : ℕ) : Placement n (1 + (n + n)) :=
  (Fin.natAddEmb n).trans (Fin.natAddEmb 1)

private theorem head_not_tailWires {n : ℕ} (t : Placement n (n + n)) :
    Fin.castAdd (n + n) (0 : Fin 1) ∉ Set.range (t.trans (Fin.natAddEmb 1)) := by
  rintro ⟨j, hj⟩
  have he := congrArg Fin.val hj
  change 1 + (t j).val = 0 at he
  omega

/-- Original ports on the common head and the first tail. -/
def firstTailPorts {n : ℕ} (i : Fin (n + 1)) : Placement (n + 1) (1 + (n + n)) :=
  insertPorts i (Fin.castAdd (n + n) 0) (firstTailWires n)
    (head_not_tailWires (Fin.castAddEmb n))

/-- Original ports on the common head and the second tail. -/
def secondTailPorts {n : ℕ} (i : Fin (n + 1)) : Placement (n + 1) (1 + (n + n)) :=
  insertPorts i (Fin.castAdd (n + n) 0) (secondTailWires n)
    (head_not_tailWires (Fin.natAddEmb n))

private theorem secondTail_not_firstPorts {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    Fin.natAdd 1 (Fin.natAdd n j) ∉ Set.range (firstTailPorts i) := by
  rw [firstTailPorts, insertPorts_range]
  rintro (he | ⟨a, ha⟩)
  · have hv := congrArg Fin.val he
    change 1 + (n + j.val) = 0 at hv
    omega
  · have hv := congrArg Fin.val ha
    have hlt := a.isLt
    change 1 + a.val = 1 + (n + j.val) at hv
    omega

private theorem firstTail_not_secondPorts {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    Fin.natAdd 1 (Fin.castAdd n j) ∉ Set.range (secondTailPorts i) := by
  rw [secondTailPorts, insertPorts_range]
  rintro (he | ⟨a, ha⟩)
  · have hv := congrArg Fin.val he
    change 1 + j.val = 0 at hv
    omega
  · have hv := congrArg Fin.val ha
    have hlt := j.isLt
    change 1 + (n + a.val) = 1 + j.val at hv
    omega

theorem agreeOff_firstTailPorts {n : ℕ} (i : Fin (n + 1))
    (y x : Bits (1 + (n + n))) :
    AgreeOff (firstTailPorts i) y x ↔
      (headCoordinates n y).2.2 = (headCoordinates n x).2.2 := by
  constructor
  · intro h
    funext j
    exact h _ (secondTail_not_firstPorts i j)
  · intro h w hw
    revert hw
    refine Fin.addCases (fun b hw => ?_) (fun t => ?_) w
    · fin_cases b
      exact (hw ⟨i, insertPorts_head _ _ _ _⟩).elim
    · refine Fin.addCases (fun j hw => ?_) (fun j hw => ?_) t
      · exact (hw ⟨i.succAbove j, insertPorts_tail _ _ _ _ _⟩).elim
      · exact congrFun h j

theorem agreeOff_secondTailPorts {n : ℕ} (i : Fin (n + 1))
    (y x : Bits (1 + (n + n))) :
    AgreeOff (secondTailPorts i) y x ↔
      (headCoordinates n y).2.1 = (headCoordinates n x).2.1 := by
  constructor
  · intro h
    funext j
    exact h _ (firstTail_not_secondPorts i j)
  · intro h w hw
    revert hw
    refine Fin.addCases (fun b hw => ?_) (fun t => ?_) w
    · fin_cases b
      exact (hw ⟨i, insertPorts_head _ _ _ _⟩).elim
    · refine Fin.addCases (fun j hw => ?_) (fun j hw => ?_) t
      · exact congrFun h j
      · exact (hw ⟨i.succAbove j, insertPorts_tail _ _ _ _ _⟩).elim

/-- The first common-head copy is a literal placement of the original matrix. -/
theorem firstTailOverlap_coordinates {n : ℕ} (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) :
    (firstTailOverlap A i).submatrix (headCoordinates n) (headCoordinates n) =
      place (firstTailPorts i) A := by
  ext y x
  simp only [place]
  rw [agreeOff_firstTailPorts]
  simp only [firstTailPorts, restrict_insertPorts]
  rfl

theorem secondTailOverlap_coordinates {n : ℕ} (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) :
    (secondTailOverlap A i).submatrix (headCoordinates n) (headCoordinates n) =
      place (secondTailPorts i) A := by
  ext y x
  simp only [place]
  rw [agreeOff_secondTailPorts]
  simp only [secondTailPorts, restrict_insertPorts]
  rfl

/-- Reindexing by actual computational coordinates preserves the Hermitian bracket. -/
theorem reindex_hermitianBracket {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : β ≃ α) (A B : Matrix α α ℂ) :
    (hermitianBracket A B).submatrix e e =
      hermitianBracket (A.submatrix e e) (B.submatrix e e) := by
  change (Matrix.reindexAlgEquiv ℂ ℂ e.symm) (hermitianBracket A B) =
    hermitianBracket ((Matrix.reindexAlgEquiv ℂ ℂ e.symm) A)
      ((Matrix.reindexAlgEquiv ℂ ℂ e.symm) B)
  simp only [hermitianBracket, map_smul, map_sub, map_mul]

/-- Pinning the whole common tail is exactly a contiguous complete block. -/
theorem pinTail_coordinates {n : ℕ}
    (M : Matrix ((Bit × Bit) × Bits n) ((Bit × Bit) × Bits n) ℂ) (s : Bits n) :
    pinTail M s = WeakCompressionBounds.computationalBlock
      (splitMatrix (M.submatrix (tailCoordinates n) (tailCoordinates n))) s := by
  ext y x
  simp [pinTail, WeakCompressionBounds.computationalBlock, splitMatrix,
    tailCoordinates, bitsEquiv, finTwoArrowEquiv]

/-- The retained register after a common-head pin is the full two-tail register. -/
abbrev headRetainedPorts (n : ℕ) : Placement (n + n) (1 + (n + n)) := Fin.natAddEmb 1

theorem fill_headRetainedPorts {n : ℕ} (b : Bit) (x : Bits (n + n)) :
    fillPlacement (headRetainedPorts n) (fun _ => b) x = Fin.append (fun _ : Fin 1 => b) x := by
  have hr : restrict (headRetainedPorts n) (Fin.append (fun _ : Fin 1 => b) x) = x := by
    funext j
    simp [restrict, headRetainedPorts]
  have ho : AgreeOff (headRetainedPorts n) (Fin.append (fun _ : Fin 1 => b) x) (fun _ => b) := by
    intro w hw
    revert hw
    refine Fin.addCases (fun j hw => ?_) (fun j hw => ?_) w
    · simp
    · exact (hw ⟨j, rfl⟩).elim
  simpa only [hr] using fillPlacement_restrict (headRetainedPorts n) (fun _ => b)
    (Fin.append (fun _ : Fin 1 => b) x) ho

/-- The common-head pin is an ordered computational compression of the
literal qubit matrix, fixing exactly that head bit. -/
theorem pinHeadQubits_coordinates {n : ℕ}
    (M : Matrix (Bit × (Bits n × Bits n)) (Bit × (Bits n × Bits n)) ℂ) (b : Bit) :
    pinHeadQubits M b = orderedCompression (headRetainedPorts n) (fun _ => b)
      (M.submatrix (headCoordinates n) (headCoordinates n)) := by
  ext y x
  simp only [orderedCompression, Matrix.submatrix_apply, fill_headRetainedPorts]
  simp [pinHeadQubits, pinHead, headCoordinates, bitsEquiv]

end
end AdditiveDichotomyRebuild.NativeTransversePlacementCoordinates
