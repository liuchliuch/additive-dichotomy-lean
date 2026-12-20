import AdditiveDichotomyRebuild.StandardThresholdCircuitCells

/-! Reversible thresholding of (m) already prepared quantum trial flags.
The scratch table keeps every prefix count comparison. Each cell is an
XOR into a fresh wire, and the final comparison is copied to measured wire
zero without measuring or overwriting a trial flag. -/
namespace AdditiveDichotomyRebuild.StandardThresholdCircuit
open GateSemantics StandardQuantumGateLibrary StandardQuantumToffoli
open StandardThresholdCircuitGates
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

abbrev width (n m : ℕ) := n + (m+1)*(m+1)

def flag {n m : ℕ} (fs : Fin m → Fin n) (i : Fin m) : Fin (width n m) :=
  Fin.castAdd ((m+1)*(m+1)) (fs i)

def cell (n : ℕ) {m : ℕ} (i j : Fin (m+1)) : Fin (width n m) :=
  Fin.natAdd n (finProdFinEquiv (i,j))

@[simp] theorem cell_val (n : ℕ) {m : ℕ} (i j : Fin (m+1)) :
    (cell n i j).val = n + i.val * (m+1) + j.val := by
  change n + (j.val + (m+1)*i.val) = _
  ac_rfl

@[simp] theorem cell_eq_iff (n : ℕ) {m : ℕ} (i j i' j' : Fin (m+1)) :
    cell n i j = cell n i' j' ↔ i = i' ∧ j = j' := by
  change Fin.natAdd n (finProdFinEquiv (i,j)) = Fin.natAdd n (finProdFinEquiv (i',j')) ↔ _
  simp only [Fin.natAdd_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

theorem flag_ne_cell {n m : ℕ} (fs : Fin m → Fin n) (i : Fin m) (j k : Fin (m+1)) :
    flag fs i ≠ cell n j k := by
  intro h
  have he := congrArg Fin.val h
  have hi := (fs i).isLt
  simp only [flag, Fin.val_castAdd, cell_val] at he
  omega

def outputWire (n m : ℕ) (hn : 0 < n) : Fin (width n m) :=
  ⟨0, by change 0 < n + (m+1)*(m+1); omega⟩

theorem cell_ne_output (n m : ℕ) (hn : 0 < n) (i j : Fin (m+1)) :
    cell n i j ≠ outputWire n m hn := by
  intro h
  have he := congrArg Fin.val h
  simp only [cell_val, outputWire] at he
  omega

private theorem nextRow_ne {m : ℕ} (i : Fin m) : i.castSucc ≠ i.succ := by
  intro h
  have he := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_succ] at he
  omega

def readCell {n m : ℕ} (fs : Fin m → Fin n) (i j : Fin m) (x : Bits (width n m)) : Bit :=
  if x (flag fs i) = 1 then x (cell n i.castSucc j.castSucc) else x (cell n i.castSucc j.succ)

def writeCell {n m : ℕ} (fs : Fin m → Fin n) (i j : Fin m) : Operation (width n m) :=
  mux (flag fs i) (cell n i.castSucc j.castSucc) (cell n i.castSucc j.succ) (cell n i.succ j.succ)
    (flag_ne_cell fs i i.castSucc j.castSucc) (flag_ne_cell fs i i.castSucc j.succ)
    (flag_ne_cell fs i i.succ j.succ)
    (fun h => nextRow_ne i ((cell_eq_iff ..).mp h).1)
    (fun h => nextRow_ne i ((cell_eq_iff ..).mp h).1)

theorem writeCell_action {n m : ℕ} (fs : Fin m → Fin n) (i j : Fin m) (x : Bits (width n m)) :
    (writeCell fs i j).action x =
      Function.update x (cell n i.succ j.succ) (xorBit (readCell fs i j x) (x (cell n i.succ j.succ))) := by
  unfold writeCell readCell
  exact mux_action _ _ _ _ _ _ _ _ _ x

private theorem writeCell_preserves_read {n m : ℕ} (fs : Fin m → Fin n) (i j k : Fin m)
    (x : Bits (width n m)) :
    readCell fs i k ((writeCell fs i j).action x) = readCell fs i k x := by
  rw [writeCell_action]
  have hp (l : Fin (m+1)) : cell n i.castSucc l ≠ cell n i.succ j.succ :=
    fun h => nextRow_ne i ((cell_eq_iff ..).mp h).1
  simp only [readCell, Function.update_of_ne (flag_ne_cell fs i i.succ j.succ), Function.update_of_ne (hp _)]

def writeCells {n m : ℕ} (fs : Fin m → Fin n) (i : Fin m) (cols : List (Fin m)) :
    Operation (width n m) :=
  Operation.sequence (cols.map (writeCell fs i))

theorem writeCells_action {n m : ℕ} (fs : Fin m → Fin n) (i : Fin m) (cols : List (Fin m))
    (hc : cols.Nodup) (x : Bits (width n m)) :
    let y := (writeCells fs i cols).action x
    (∀ w, (∀ j ∈ cols, w ≠ cell n i.succ j.succ) → y w = x w) ∧
      ∀ j ∈ cols, y (cell n i.succ j.succ) = xorBit (readCell fs i j x) (x (cell n i.succ j.succ)) := by
  induction cols generalizing x with
  | nil => simp [writeCells, Operation.sequence]
  | cons j cols ih =>
    obtain ⟨hj,hnd⟩ := List.nodup_cons.mp hc
    let z := (writeCell fs i j).action x
    obtain ⟨hkeep, hwrite⟩ := ih hnd z
    change (∀ w, (∀ k ∈ j::cols, w ≠ cell n i.succ k.succ) → (writeCells fs i cols).action z w = x w) ∧
      ∀ k ∈ j::cols, (writeCells fs i cols).action z (cell n i.succ k.succ) =
        xorBit (readCell fs i k x) (x (cell n i.succ k.succ))
    constructor
    · intro w hw
      rw [hkeep w (fun k hk => hw k (List.mem_cons_of_mem j hk))]
      simp only [z, writeCell_action, Function.update_of_ne (hw j (List.mem_cons_self ..))]
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · have hne (l : Fin m) (hl : l ∈ cols) : cell n i.succ k.succ ≠ cell n i.succ l.succ := by
          intro he
          have hh : k = l := Fin.succ_inj.mp ((cell_eq_iff ..).mp he).2
          subst l
          exact hj hl
        rw [hkeep _ hne]
        simp only [z, writeCell_action, Function.update_self]
      · have hne : cell n i.succ k.succ ≠ cell n i.succ j.succ := by
          intro h
          have he := Fin.succ_inj.mp ((cell_eq_iff ..).mp h).2
          subst k
          exact hj hk
        rw [hwrite k hk, show readCell fs i k z = readCell fs i k x from writeCell_preserves_read fs i j k x]
        simp only [z, writeCell_action, Function.update_of_ne hne]

def row {n m : ℕ} (fs : Fin m → Fin n) (i : Fin m) : Operation (width n m) :=
  Operation.seq (Operation.x (cell n i.succ 0)) (writeCells fs i (List.finRange m))

theorem row_keeps {n m : ℕ} (fs : Fin m → Fin n) (i : Fin m)
    (x : Bits (width n m)) (w : Fin (width n m)) (hw : ∀ j, w ≠ cell n i.succ j) :
    (row fs i).action x w = x w := by
  unfold row
  rw [Operation.seq_action, (writeCells_action fs i _ (List.nodup_finRange _) _).1 w (fun j _ => hw j.succ)]
  simp only [Operation.x, flipWire, Function.update_of_ne (hw 0)]

theorem row_zero {n m : ℕ} (fs : Fin m → Fin n) (i : Fin m) (x : Bits (width n m)) :
    (row fs i).action x (cell n i.succ 0) = flipBit (x (cell n i.succ 0)) := by
  have h (j : Fin m) : cell n i.succ 0 ≠ cell n i.succ j.succ := by
    intro h
    have he := congrArg Fin.val ((cell_eq_iff ..).mp h).2
    simp only [Fin.val_zero, Fin.val_succ] at he
    omega
  unfold row
  rw [Operation.seq_action, (writeCells_action fs i _ (List.nodup_finRange _) _).1 _ (fun j _ => h j)]
  simp only [Operation.x, flipWire, Function.update_self]

theorem row_succ {n m : ℕ} (fs : Fin m → Fin n) (i j : Fin m) (x : Bits (width n m)) :
    (row fs i).action x (cell n i.succ j.succ) = xorBit (readCell fs i j x) (x (cell n i.succ j.succ)) := by
  have h (l : Fin (m+1)) : cell n i.castSucc l ≠ cell n i.succ 0 :=
    fun h => nextRow_ne i ((cell_eq_iff ..).mp h).1
  have hj : cell n i.succ j.succ ≠ cell n i.succ 0 := by
    intro h
    have he := congrArg Fin.val ((cell_eq_iff ..).mp h).2
    simp only [Fin.val_zero, Fin.val_succ] at he
    omega
  unfold row
  rw [Operation.seq_action, (writeCells_action fs i _ (List.nodup_finRange _) _).2 j (List.mem_finRange _)]
  simp only [Operation.x, flipWire, readCell, Function.update_of_ne (h _), Function.update_of_ne hj,
    Function.update_of_ne (flag_ne_cell fs i i.succ 0)]

/-- All prefix tables up to the specified row. -/
def rows {n m : ℕ} (fs : Fin m → Fin n) : (r : ℕ) → r ≤ m → Operation (width n m)
  | 0, _ => Operation.x (cell n (0 : Fin (m+1)) 0)
  | r+1, hr => Operation.seq (rows fs r (by omega)) (row fs ⟨r,by omega⟩)

theorem rows_keeps {n m : ℕ} (fs : Fin m → Fin n) (r : ℕ) (hr : r ≤ m)
    (x : Bits (width n m)) (w : Fin (width n m))
    (hw : ∀ i j : Fin (m+1), i.val ≤ r → w ≠ cell n i j) :
    (rows fs r hr).action x w = x w := by
  induction r with
  | zero =>
    simp only [rows, Operation.x, flipWire, Function.update_of_ne (hw 0 0 (by simp))]
  | succ r ih =>
    have hr' : r ≤ m := by omega
    have hi : r < m := by omega
    let i : Fin m := ⟨r,hi⟩
    rw [rows, Operation.seq_action, row_keeps fs i _ w (fun j => hw i.succ j (by rfl))]
    exact ih hr' (fun i j hij => hw i j (hij.trans (Nat.le_succ _)))

def prefixCount {m : ℕ} (f : Fin m → Bit) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, if ((List.ofFn f)[j]?).getD 0 = 1 then 1 else 0

@[simp] theorem prefixCount_zero {m : ℕ} (f : Fin m → Bit) : prefixCount f 0 = 0 := by simp [prefixCount]

theorem prefixCount_succ {m : ℕ} (f : Fin m → Bit) (i : Fin m) :
    prefixCount f (i.val+1) = prefixCount f i.val + (if f i = 1 then 1 else 0) := by
  unfold prefixCount
  rw [Finset.sum_range_succ]
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]

def zeroScratch {n m : ℕ} (x : Bits (width n m)) : Prop :=
  ∀ i j : Fin (m+1), x (cell n i j) = 0

theorem rows_correct {n m : ℕ} (fs : Fin m → Fin n) (r : ℕ) (hr : r ≤ m)
    (x : Bits (width n m)) (hx : zeroScratch (n := n) (m := m) x) (j : Fin (m+1)) :
    (rows fs r hr).action x (cell n ⟨r,by omega⟩ j) =
      bitOf (j.val ≤ prefixCount (fun i => x (flag fs i)) r) := by
  induction r generalizing j with
  | zero =>
    refine Fin.cases ?_ (fun j => ?_) j
    · have hx0 := hx (0 : Fin (m+1)) 0
      simp [rows, Operation.x, flipWire, hx0, flipBit, bitOf]
    · have hn : cell n (0 : Fin (m+1)) j.succ ≠ cell n 0 0 := by
        intro h
        have hv := congrArg Fin.val ((cell_eq_iff ..).mp h).2
        simp only [Fin.val_succ, Fin.val_zero] at hv
        omega
      have hxj := hx 0 j.succ
      simp only [rows, Operation.x, flipWire, prefixCount_zero]
      simp [bitOf]
      exact hxj
  | succ r ih =>
    have hr' : r ≤ m := by omega
    let i : Fin m := ⟨r,by omega⟩
    let y := (rows fs r hr').action x
    have hy (j : Fin (m+1)) : y (cell n i.succ j) = 0 := by
      have hk := rows_keeps fs r hr' x (cell n i.succ j) (fun a b ha h => by
        have hv := congrArg Fin.val ((cell_eq_iff ..).mp h).1
        dsimp [i] at hv
        omega)
      exact hk.trans (hx _ _)
    have hflag : y (flag fs i) = x (flag fs i) :=
      rows_keeps fs r hr' x _ (fun a b _ => flag_ne_cell fs i a b)
    change (row fs i).action y (cell n i.succ j) = bitOf (j.val ≤ prefixCount (fun t => x (flag fs t)) (r+1))
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [row_zero, hy]
      simp [flipBit, bitOf]
    · rw [row_succ, hy, xorBit_zero, readCell, hflag]
      have hc := prefixCount_succ (fun t => x (flag fs t)) i
      change prefixCount (fun t => x (flag fs t)) (r+1) =
        prefixCount (fun t => x (flag fs t)) r + (if x (flag fs i) = 1 then 1 else 0) at hc
      rw [hc]
      by_cases hb : x (flag fs i) = 1
      · simp only [ite_eq_left hb]
        change (rows fs r hr').action x (cell n ⟨r,by omega⟩ j.castSucc) =
          bitOf (j.val+1 ≤ prefixCount (fun t => x (flag fs t)) r + 1)
        simpa only [Fin.val_castSucc, Fin.val_succ, Nat.add_le_add_iff_right] using ih hr' j.castSucc
      · simp only [ite_eq_right hb, Nat.add_zero]
        exact ih hr' j.succ

def threshold {n m : ℕ} (hn : 0 < n) (fs : Fin m → Fin n) (cut : Fin (m+1)) :
    Operation (width n m) :=
  Operation.seq (rows fs m le_rfl)
    (Operation.cnot (cell n (Fin.last m) cut) (outputWire n m hn) (cell_ne_output n m hn (Fin.last m) cut))

theorem threshold_correct {n m : ℕ} (hn : 0 < n) (fs : Fin m → Fin n) (cut : Fin (m+1))
    (x : Bits (width n m)) (hx : zeroScratch (n := n) (m := m) x)
    (hzero : x (outputWire n m hn) = 0) :
    (threshold hn fs cut).action x (outputWire n m hn) = 1 ↔
      cut.val ≤ prefixCount (fun i => x (flag fs i)) m := by
  let y := (rows fs m le_rfl).action x
  have hy : y (outputWire n m hn) = 0 :=
    (rows_keeps fs _ _ _ _ (fun i j _ => (cell_ne_output n m hn i j).symm)).trans hzero
  have hc : y (cell n (Fin.last m) cut) =
      bitOf (cut.val ≤ prefixCount (fun i => x (flag fs i)) m) :=
    rows_correct fs _ _ x hx cut
  unfold threshold
  rw [Operation.seq_action]
  change cnotAction (cell n (Fin.last m) cut) (outputWire n m hn) y (outputWire n m hn) = 1 ↔ _
  rw [cnotAction_target, hy, xorBit_zero, hc, bitOf_eq_one]

end
end AdditiveDichotomyRebuild.StandardThresholdCircuit
