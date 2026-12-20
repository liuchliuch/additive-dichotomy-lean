import AdditiveDichotomyRebuild.NumberConservingTower

/-!
# Isolating a matrix entry by a wire permutation

For strings `x` and `y` of length `r` and weight `s`, subdivide the edges
of a permutation matching `y` to `x`. The path from port `j` has length
one if `y j = 1` and length `s + 1` otherwise. Its vertices are pairs
`(j, k)` with active port `(j, 0)`. The successor and predecessor maps
give a physical wire permutation on `r + s * (r - s)` wires.

For every matrix `U`, the trace of the weight-`s` principal submatrix
of the placed matrix times this permutation matrix equals `U y x`.
Weight preservation makes the sector invariant. For a number-conserving
library with finite projective groups at every width, the construction
expresses each equal-weight entry of a vacuum-normalized gate as the
trace of a finite-order operator on this sector.
-/

namespace AdditiveDichotomyRebuild.WeightTraceIsolation

open GateSemantics ProjectiveTower NumberConservingTower
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

attribute [local instance] Classical.propDecidable

/-! ## Labeled finite wires and their precise matrix conventions -/

abbrev Register (V : Type*) := V → Bit
abbrev RegisterMatrix (V : Type*) := Matrix (Register V) (Register V) ℂ

def registerWeight {V : Type*} [Fintype V] (z : Register V) : ℕ :=
  ∑ v, (z v).val

abbrev RegisterSector (V : Type*) [Fintype V] (s : ℕ) :=
  {z : Register V // registerWeight z = s}

def labeledRestrict {r : ℕ} {V : Type*} (p : Fin r ↪ V)
    (z : Register V) : Bits r := fun i => z (p i)

def LabeledAgreeOff {r : ℕ} {V : Type*} (p : Fin r ↪ V)
    (z w : Register V) : Prop := ∀ v, v ∉ Set.range p → z v = w v

def labeledPlace {r : ℕ} {V : Type*} (p : Fin r ↪ V)
    (U : QubitMatrix r) : RegisterMatrix V := by
  classical
  exact fun z w => if LabeledAgreeOff p z w then
    U (labeledRestrict p z) (labeledRestrict p w) else 0

/-- Active action: the value at wire v moves to wire σ v. -/
def labeledAction {V : Type*} (σ : Equiv.Perm V) :
    Equiv.Perm (Register V) where
  toFun z := fun v => z (σ.symm v)
  invFun z := fun v => z (σ v)
  left_inv z := by funext v; simp
  right_inv z := by funext v; simp

def labeledPhysical {V : Type*} (σ : Equiv.Perm V) : RegisterMatrix V := by
  classical
  exact fun z w => if z = labeledAction σ w then 1 else 0

/-- Multiplying by a physical permutation on the RIGHT inserts σ⁻¹ into
its INPUT string. This is the convention needed by the source argument. -/
theorem labeledPhysical_right_apply {V : Type*} [Fintype V]
    (σ : Equiv.Perm V) (A : RegisterMatrix V) (z w : Register V) :
    (A * labeledPhysical σ) z w = A z (labeledAction σ w) := by
  classical
  simp [Matrix.mul_apply, labeledPhysical, mul_ite]

def labeledSectorRestriction {V : Type*} [Fintype V] (s : ℕ)
    (A : RegisterMatrix V) : Matrix (RegisterSector V s) (RegisterSector V s) ℂ :=
  fun z w => A z.1 w.1

theorem sum_reindex {A B R : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid R] (e : A ≃ B) (f : B → R) :
    (∑ a : A, f (e a)) = ∑ b : B, f b := by
  classical
  refine Finset.sum_bij (fun a _ => e a) ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_univ _
  · intro a _ a' _ h; exact e.injective h
  · intro b _; exact ⟨e.symm b, Finset.mem_univ _, e.apply_symm_apply b⟩
  · intro a _; rfl

/-! ## Equal-weight strings supply an actual matching of active ports -/

theorem bit_eq_zero_of_ne_one {b : Bit} (h : b ≠ 1) : b = 0 := by
  fin_cases b <;> simp_all

def bitPartition {r : ℕ} (z : Bits r) :
    Fin r ≃ ({j : Fin r // z j = 1} ⊕ {j : Fin r // z j = 0}) where
  toFun j := if h : z j = 1 then Sum.inl ⟨j, h⟩
    else Sum.inr ⟨j, bit_eq_zero_of_ne_one h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv j := by dsimp; split_ifs <;> rfl
  right_inv a := by
    cases a with
    | inl a => simp [a.property]
    | inr a => simp [a.property]

theorem card_one_fiber {r : ℕ} (z : Bits r) :
    Fintype.card {j : Fin r // z j = 1} = weight z := by
  classical
  calc
    Fintype.card {j : Fin r // z j = 1} =
        ∑ j : {j : Fin r // z j = 1}, (1 : ℕ) := by simp
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin r => z j = 1), (1 : ℕ) := by
      refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      · intro j _ k _ h; exact Subtype.ext h
      · intro j hj
        exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
      · intro j _; rfl
    _ = ∑ j : Fin r, if z j = 1 then 1 else 0 := by rw [Finset.sum_filter]
    _ = weight z := by
      unfold weight
      apply Finset.sum_congr rfl
      intro j _
      generalize hb : z j = b
      fin_cases b <;> simp [hb]

theorem card_zero_fiber {r : ℕ} (z : Bits r) :
    Fintype.card {j : Fin r // z j = 0} = r - weight z := by
  have hcard := Fintype.card_congr (bitPartition z)
  rw [Fintype.card_sum, card_one_fiber] at hcard
  simp only [Fintype.card_fin] at hcard
  omega

/-- Match y's one positions to x's one positions and its zero positions to
x's zero positions. Equal cardinality is proved from their actual weights. -/
def matchingPerm {r s : ℕ} (x y : Bits r)
    (hx : weight x = s) (hy : weight y = s) : Equiv.Perm (Fin r) :=
  (bitPartition y).trans
    ((Equiv.sumCongr
      (Fintype.equivOfCardEq (by rw [card_one_fiber, card_one_fiber, hx, hy]) :
        {j : Fin r // y j = 1} ≃ {j : Fin r // x j = 1})
      (Fintype.equivOfCardEq (by rw [card_zero_fiber, card_zero_fiber, hx, hy]) :
        {j : Fin r // y j = 0} ≃ {j : Fin r // x j = 0})).trans
      (bitPartition x).symm)

theorem matchingPerm_bit {r s : ℕ} (x y : Bits r)
    (hx : weight x = s) (hy : weight y = s) (j : Fin r) :
    x (matchingPerm x y hx hy j) = y j := by
  classical
  by_cases hj : y j = 1
  · let e : {i : Fin r // y i = 1} ≃ {i : Fin r // x i = 1} :=
      Fintype.equivOfCardEq (by rw [card_one_fiber, card_one_fiber, hx, hy])
    simpa [matchingPerm, bitPartition, hj, e] using (e ⟨j, hj⟩).property
  · have hj0 : y j = 0 := bit_eq_zero_of_ne_one hj
    let e : {i : Fin r // y i = 0} ≃ {i : Fin r // x i = 0} :=
      Fintype.equivOfCardEq (by rw [card_zero_fiber, card_zero_fiber, hx, hy])
    simpa [matchingPerm, bitPartition, hj, hj0, e] using (e ⟨j, hj0⟩).property

theorem matchingPerm_predecessor_bit {r s : ℕ} (x y : Bits r)
    (hx : weight x = s) (hy : weight y = s) (i : Fin r) :
    y ((matchingPerm x y hx hy).symm i) = x i := by
  simpa using (matchingPerm_bit x y hx hy
    ((matchingPerm x y hx hy).symm i)).symm

/-! ## Subdivide directed cycles, including s = 0 and r = 0 -/

def pathLength {r : ℕ} (s : ℕ) (y : Bits r) (j : Fin r) : ℕ :=
  if y j = 1 then 1 else s + 1

theorem pathLength_pos {r : ℕ} (s : ℕ) (y : Bits r) (j : Fin r) :
    0 < pathLength s y j := by
  unfold pathLength
  split_ifs <;> omega

abbrev Vertex {r : ℕ} (s : ℕ) (y : Bits r) :=
  (j : Fin r) × Fin (pathLength s y j)

-- Match the generic register sums, whose vertex equality is classical.
-- This is a local instance choice, not an added hypothesis.
local instance vertexDecidableEq {r s : ℕ} {y : Bits r} : DecidableEq (Vertex s y) :=
  Classical.decEq _

def activePort {r : ℕ} (s : ℕ) (y : Bits r) : Fin r ↪ Vertex s y where
  toFun j := ⟨j, ⟨0, pathLength_pos s y j⟩⟩
  inj' := by intro i j h; exact congrArg Sigma.fst h

/-- Outgoing edge j → g j is replaced by L_j successive wire edges. -/
def successor {r : ℕ} {s : ℕ} {y : Bits r}
    (g : Equiv.Perm (Fin r)) (v : Vertex s y) : Vertex s y :=
  if h : v.2.val + 1 < pathLength s y v.1 then
    ⟨v.1, ⟨v.2.val + 1, h⟩⟩
  else activePort s y (g v.1)

/-- Inverse edge, not an assumed inverse for the directed graph. -/
def predecessor {r : ℕ} {s : ℕ} {y : Bits r}
    (g : Equiv.Perm (Fin r)) (v : Vertex s y) : Vertex s y :=
  if h : v.2.val = 0 then
    ⟨g.symm v.1,
      ⟨pathLength s y (g.symm v.1) - 1,
        Nat.sub_lt (pathLength_pos s y _) (by omega)⟩⟩
  else ⟨v.1, ⟨v.2.val - 1, by have := v.2.isLt; omega⟩⟩

theorem predecessor_successor {r s : ℕ} {y : Bits r}
    (g : Equiv.Perm (Fin r)) (v : Vertex s y) :
    predecessor g (successor g v) = v := by
  rcases v with ⟨j, k⟩
  by_cases hk : k.val + 1 < pathLength s y j
  · have hn : k.val + 1 ≠ 0 := by omega
    rw [successor, dif_pos hk, predecessor, dif_neg hn]
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Fin.ext
      change k.val + 1 - 1 = k.val
      omega
  · have he : pathLength s y j - 1 = k.val := by
      have := k.isLt
      omega
    rw [successor, dif_neg hk, predecessor]
    simp only [activePort, Function.Embedding.coeFn_mk, dite_true, Equiv.symm_apply_apply]
    apply Sigma.ext
    · exact g.symm_apply_apply j
    · apply (Fin.heq_ext_iff (congrArg (pathLength s y) (g.symm_apply_apply j))).mpr
      exact he

theorem successor_predecessor {r s : ℕ} {y : Bits r}
    (g : Equiv.Perm (Fin r)) (v : Vertex s y) :
    successor g (predecessor g v) = v := by
  rcases v with ⟨j, k⟩
  by_cases hk : k.val = 0
  · have hn : ¬ pathLength s y (g.symm j) - 1 + 1 <
        pathLength s y (g.symm j) := by
      have := pathLength_pos s y (g.symm j)
      omega
    rw [predecessor, dif_pos hk, successor, dif_neg hn]
    simp only [activePort, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply]
    apply Sigma.ext
    · rfl
    · exact heq_of_eq (Fin.ext hk.symm)
  · have hn : k.val - 1 + 1 < pathLength s y j := by
      have := k.isLt
      omega
    rw [predecessor, dif_neg hk, successor, dif_pos hn]
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Fin.ext
      change k.val - 1 + 1 = k.val
      omega

def subdividedPerm {r s : ℕ} {y : Bits r}
    (g : Equiv.Perm (Fin r)) : Equiv.Perm (Vertex s y) where
  toFun := successor g
  invFun := predecessor g
  left_inv := predecessor_successor g
  right_inv := successor_predecessor g

/-- Canonical complete string: an entire outgoing path copies its source. -/
def pathLift {r s : ℕ} {y : Bits r} (z : Bits r) : Register (Vertex s y) :=
  fun v => z v.1

@[simp] theorem restrict_pathLift {r s : ℕ} {y : Bits r} (z : Bits r) :
    labeledRestrict (activePort s y) (pathLift z) = z := rfl

/-- Zero is precisely the active coordinate of a path. -/
theorem vertex_not_active_of_ne_zero {r s : ℕ} {y : Bits r}
    (j : Fin r) (k : Fin (pathLength s y j)) (hk : k.val ≠ 0) :
    (⟨j, k⟩ : Vertex s y) ∉ Set.range (activePort s y) := by
  rintro ⟨i, hi⟩
  have he := congrArg (fun v : Vertex s y => v.2.val) hi
  exact hk (by simpa [activePort] using he.symm)

theorem vertex_index_ne_zero_of_not_active {r s : ℕ} {y : Bits r}
    (v : Vertex s y) (hv : v ∉ Set.range (activePort s y)) : v.2.val ≠ 0 := by
  intro hzero
  apply hv
  refine ⟨v.1, ?_⟩
  rcases v with ⟨j, k⟩
  have hk : k = ⟨0, pathLength_pos s y j⟩ := Fin.ext hzero
  subst k
  rfl

/-- Every off-port Kronecker delta is satisfied by a path-constant string. -/
theorem pathLift_agreeOff {r s : ℕ} {y : Bits r}
    (g : Equiv.Perm (Fin r)) (z : Bits r) :
    LabeledAgreeOff (activePort s y) (pathLift z)
      (labeledAction (subdividedPerm g) (pathLift z)) := by
  intro v hv
  have hn := vertex_index_ne_zero_of_not_active v hv
  change z v.1 = z (predecessor g v).1
  simp only [predecessor, dif_neg hn]

/-- Spectator deltas force the WHOLE path to carry its active source bit.
This is an induction along the explicit path, not a uniqueness premise. -/
theorem constant_on_path_of_agreeOff {r s : ℕ} {y : Bits r}
    (g : Equiv.Perm (Fin r)) (z : Register (Vertex s y))
    (hoff : LabeledAgreeOff (activePort s y) z
      (labeledAction (subdividedPerm g) z))
    (j : Fin r) (k : Fin (pathLength s y j)) :
    z ⟨j, k⟩ = z (activePort s y j) := by
  have hstep : ∀ m : ℕ, ∀ a : Fin (pathLength s y j), a.val = m →
      z ⟨j, a⟩ = z (activePort s y j) := by
    intro m
    induction m with
    | zero =>
        intro a ha
        have he : a = ⟨0, pathLength_pos s y j⟩ := Fin.ext ha
        subst a
        rfl
    | succ m ih =>
        intro a ha
        have hn : a.val ≠ 0 := by omega
        have he := hoff ⟨j, a⟩ (vertex_not_active_of_ne_zero j a hn)
        change z ⟨j, a⟩ = z (predecessor g ⟨j, a⟩) at he
        rw [predecessor, dif_neg hn] at he
        exact he.trans (ih ⟨a.val - 1, by have := a.isLt; omega⟩ (by change a.val - 1 = m; omega))
  exact hstep k.val k rfl

theorem eq_pathLift_of_agreeOff {r s : ℕ} {y : Bits r}
    (g : Equiv.Perm (Fin r)) (z : Register (Vertex s y))
    (hoff : LabeledAgreeOff (activePort s y) z
      (labeledAction (subdividedPerm g) z)) :
    z = pathLift (labeledRestrict (activePort s y) z) := by
  funext v
  exact constant_on_path_of_agreeOff g z hoff v.1 v.2

theorem weight_pathLift {r s : ℕ} {y : Bits r} (z : Bits r) :
    registerWeight (pathLift (s := s) (y := y) z) =
      ∑ j : Fin r, pathLength s y j * (z j).val := by
  classical
  unfold registerWeight
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  simp [pathLift]

theorem weight_pathLift_target {r s : ℕ} {y : Bits r}
    (hy : weight y = s) :
    registerWeight (pathLift (s := s) (y := y) y) = s := by
  rw [weight_pathLift, ← hy]
  unfold weight
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : y j = 1
  · simp [pathLength, hj]
  · simp [pathLength, hj, bit_eq_zero_of_ne_one hj]

/-- The manuscript's exact width, not a bound or an unspecified finite set. -/
theorem card_vertex {r s : ℕ} {y : Bits r} (hy : weight y = s) :
    Fintype.card (Vertex s y) = r + s * (r - s) := by
  classical
  have hcomplement : (∑ j : Fin r, (1 - (y j).val)) + weight y = r := by
    unfold weight
    rw [← Finset.sum_add_distrib]
    calc
      (∑ j : Fin r, (1 - (y j).val + (y j).val)) = ∑ _j : Fin r, 1 := by
        apply Finset.sum_congr rfl
        intro j _
        have := (y j).isLt
        omega
      _ = r := by simp
  have hsum : (∑ j : Fin r, (1 - (y j).val)) = r - s := by
    rw [hy] at hcomplement
    omega
  rw [Fintype.card_sigma]
  calc
    (∑ j : Fin r, Fintype.card (Fin (pathLength s y j))) =
        ∑ j : Fin r, (1 + s * (1 - (y j).val)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : y j = 1
      · simp [pathLength, hj]
      · simp [pathLength, hj, bit_eq_zero_of_ne_one hj, Nat.add_comm]
    _ = r + s * (r - s) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      simp

/-! ## Weight s excludes every unwanted diagonal contribution -/

/-- A long path alone would contribute s+1. Consequently each target-zero
port is zero, and the remaining total weight forces every target-one port. -/
theorem local_eq_target_of_weighted_sum {r s : ℕ} {y z : Bits r}
    (hy : weight y = s)
    (hz : (∑ j : Fin r, pathLength s y j * (z j).val) = s) : z = y := by
  classical
  have hzero : ∀ j : Fin r, y j ≠ 1 → z j = 0 := by
    intro j hj
    apply bit_eq_zero_of_ne_one
    intro hzj
    have hle : pathLength s y j * (z j).val ≤
        ∑ i : Fin r, pathLength s y i * (z i).val :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (pathLength s y i * (z i).val))
        (Finset.mem_univ j)
    rw [hz] at hle
    have himpossible : s + 1 ≤ s := by
      simpa [pathLength, hj, hzj] using hle
    omega
  have hweight : weight z = s := by
    calc
      weight z = ∑ j : Fin r, pathLength s y j * (z j).val := by
        unfold weight
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : y j = 1
        · simp [pathLength, hj]
        · simp [hzero j hj]
      _ = s := hz
  have hle : ∀ j : Fin r, (z j).val ≤ (y j).val := by
    intro j
    by_cases hj : y j = 1
    · have := (z j).isLt
      simp only [hj]
      omega
    · simp [hzero j hj]
  funext j
  apply Fin.ext
  by_contra hneq
  have hlt : (z j).val < (y j).val := by have := hle j; omega
  have hsumlt : weight z < weight y := by
    apply Finset.sum_lt_sum
    · intro i _; exact hle i
    · exact ⟨j, Finset.mem_univ j, hlt⟩
  omega

theorem unique_weight_diagonal_string {r s : ℕ} {y : Bits r}
    (hy : weight y = s) (g : Equiv.Perm (Fin r))
    (z : Register (Vertex s y)) (hz : registerWeight z = s)
    (hoff : LabeledAgreeOff (activePort s y) z
      (labeledAction (subdividedPerm g) z)) :
    z = pathLift y := by
  have heq := eq_pathLift_of_agreeOff g z hoff
  have hweighted :
      (∑ j : Fin r, pathLength s y j *
        (labeledRestrict (activePort s y) z j).val) = s := by
    rw [heq, weight_pathLift] at hz
    exact hz
  have hlocal := local_eq_target_of_weighted_sum hy hweighted
  rw [heq, hlocal]

/-- The active INPUT following Pπ is x, while the active OUTPUT is y.
No inverse permutation or matrix-index transpose is silently substituted. -/
theorem restricted_input_pathLift {r s : ℕ} (x y : Bits r)
    (hx : weight x = s) (hy : weight y = s) :
    labeledRestrict (activePort s y)
      (labeledAction (subdividedPerm (matchingPerm x y hx hy)) (pathLift y)) = x := by
  funext i
  change y (predecessor (matchingPerm x y hx hy) (activePort s y i)).1 = x i
  rw [predecessor]
  simp only [activePort, Function.Embedding.coeFn_mk, dite_true]
  exact matchingPerm_predecessor_bit x y hx hy i

/-- Actual trace isolation on the explicitly constructed finite wire set.
There is no premise asserting existence or uniqueness of a trace witness. -/
theorem labeled_trace_isolation {r s : ℕ} (x y : Bits r)
    (hx : weight x = s) (hy : weight y = s) (U : QubitMatrix r) :
    Matrix.trace (labeledSectorRestriction s
      (labeledPlace (activePort s y) U *
        labeledPhysical (subdividedPerm (s := s) (y := y) (matchingPerm x y hx hy)))) = U y x := by
  classical
  let g := matchingPerm x y hx hy
  let π : Equiv.Perm (Vertex s y) := subdividedPerm g
  let z₀ : RegisterSector (Vertex s y) s := ⟨pathLift y, weight_pathLift_target hy⟩
  let f : RegisterSector (Vertex s y) s → ℂ := fun z =>
    labeledPlace (activePort s y) U z.1 (labeledAction π z.1)
  have hzero (z : RegisterSector (Vertex s y) s) (hz : z ≠ z₀) : f z = 0 := by
    by_cases hoff : LabeledAgreeOff (activePort s y) z.1 (labeledAction π z.1)
    · exact False.elim (hz (Subtype.ext
        (unique_weight_diagonal_string hy g z.1 z.2 hoff)))
    · exact if_neg hoff
  have heval : f z₀ = U y x := by
    change (if LabeledAgreeOff (activePort s y) (pathLift y)
      (labeledAction π (pathLift y)) then
      U (labeledRestrict (activePort s y) (pathLift y))
        (labeledRestrict (activePort s y) (labeledAction π (pathLift y))) else 0) = _
    rw [if_pos (pathLift_agreeOff g y)]
    exact congrArg (U y) (restricted_input_pathLift x y hx hy)
  calc
    _ = ∑ z : RegisterSector (Vertex s y) s, f z := by
      apply Finset.sum_congr rfl
      intro z _
      change (labeledPlace (activePort s y) U * labeledPhysical π) z.1 z.1 = f z
      exact labeledPhysical_right_apply (V := Vertex s y) π
        (labeledPlace (activePort s y) U) z.1 z.1
    _ = f z₀ := by
      apply Finset.sum_eq_single z₀
      · intro z _ hz
        exact hzero z hz
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ z₀))
    _ = U y x := heval

/-! ## Transport to the existing ordered placements and physical matrices -/

def registerEquiv {V : Type*} {n : ℕ} (e : V ≃ Fin n) :
    Register V ≃ Bits n where
  toFun z := fun w => z (e.symm w)
  invFun z := fun v => z (e v)
  left_inv z := by funext v; simp
  right_inv z := by funext w; simp

theorem weight_registerEquiv {V : Type*} [Fintype V] {n : ℕ}
    (e : V ≃ Fin n) (z : Register V) :
    weight (registerEquiv e z) = registerWeight z := by
  exact sum_reindex e.symm (fun v => (z v).val)

def sectorEquiv {V : Type*} [Fintype V] {n : ℕ}
    (e : V ≃ Fin n) (s : ℕ) : RegisterSector V s ≃ WeightSector n s where
  toFun z := ⟨registerEquiv e z.1, (weight_registerEquiv e z.1).trans z.2⟩
  invFun z := ⟨(registerEquiv e).symm z.1, by
    have h : weight z.1 = registerWeight ((registerEquiv e).symm z.1) := by
      simpa using weight_registerEquiv e ((registerEquiv e).symm z.1)
    exact h.symm.trans z.2⟩
  left_inv z := by apply Subtype.ext; exact (registerEquiv e).symm_apply_apply z.1
  right_inv z := by apply Subtype.ext; exact (registerEquiv e).apply_symm_apply z.1

def transportedPlacement {r n : ℕ} {V : Type*}
    (e : V ≃ Fin n) (p : Fin r ↪ V) : Placement r n := p.trans e.toEmbedding

def transportedPermutation {V : Type*} {n : ℕ} (e : V ≃ Fin n)
    (σ : Equiv.Perm V) : Equiv.Perm (Fin n) := e.symm.trans (σ.trans e)

theorem wireAction_registerEquiv {V : Type*} {n : ℕ} (e : V ≃ Fin n)
    (σ : Equiv.Perm V) (z : Register V) :
    wireAction (transportedPermutation e σ) (registerEquiv e z) =
      registerEquiv e (labeledAction σ z) := by
  funext w
  simp [wireAction, transportedPermutation, registerEquiv, labeledAction]

theorem agreeOff_registerEquiv {r n : ℕ} {V : Type*}
    (e : V ≃ Fin n) (p : Fin r ↪ V) (z w : Register V) :
    AgreeOff (transportedPlacement e p) (registerEquiv e z) (registerEquiv e w) ↔
      LabeledAgreeOff p z w := by
  constructor
  · intro h v hv
    have hnot : e v ∉ Set.range (transportedPlacement e p) := by
      rintro ⟨i, hi⟩
      apply hv
      exact ⟨i, e.injective hi⟩
    simpa [registerEquiv] using h (e v) hnot
  · intro h v hv
    have hnot : e.symm v ∉ Set.range p := by
      rintro ⟨i, hi⟩
      apply hv
      refine ⟨i, ?_⟩
      change e (p i) = v
      rw [hi, e.apply_symm_apply]
    exact h (e.symm v) hnot

theorem place_registerEquiv {r n : ℕ} {V : Type*}
    (e : V ≃ Fin n) (p : Fin r ↪ V) (U : QubitMatrix r) (z w : Register V) :
    place (transportedPlacement e p) U (registerEquiv e z) (registerEquiv e w) =
      labeledPlace p U z w := by
  classical
  have hr (a : Register V) : restrict (transportedPlacement e p) (registerEquiv e a) =
      labeledRestrict p a := by
    funext i
    simp [restrict, transportedPlacement, registerEquiv, labeledRestrict]
  simp only [place, labeledPlace, agreeOff_registerEquiv, hr]

/-- The FULL matrix entries transport, not just a selected diagonal. -/
theorem placedPhysical_registerEquiv {r n : ℕ} {V : Type*} [Fintype V]
    (e : V ≃ Fin n) (p : Fin r ↪ V) (σ : Equiv.Perm V)
    (U : QubitMatrix r) (z w : Register V) :
    (place (transportedPlacement e p) U *
      physicalPermutation (transportedPermutation e σ))
        (registerEquiv e z) (registerEquiv e w) =
    (labeledPlace p U * labeledPhysical σ) z w := by
  rw [physicalPermutation, permutationMatrix_right_apply,
    wireAction_registerEquiv, place_registerEquiv, labeledPhysical_right_apply]

/-- A proved weight-sector reindexing adapter to the actual source matrices. -/
theorem trace_transport {r n s : ℕ} {V : Type*} [Fintype V]
    (e : V ≃ Fin n) (p : Fin r ↪ V) (σ : Equiv.Perm V) (U : QubitMatrix r) :
    Matrix.trace (sectorRestriction s
      (place (transportedPlacement e p) U * physicalPermutation (transportedPermutation e σ))) =
    Matrix.trace (labeledSectorRestriction s (labeledPlace p U * labeledPhysical σ)) := by
  classical
  change (∑ z : WeightSector n s,
    (place (transportedPlacement e p) U * physicalPermutation (transportedPermutation e σ))
      z.1 z.1) = _
  rw [← sum_reindex (sectorEquiv e s)]
  apply Finset.sum_congr rfl
  intro z _
  exact placedPhysical_registerEquiv e p σ U z.1 z.1

/-- Canonical enumeration of the explicitly given finite vertices. This is
choice of an ENUMERATION, not choice of a permutation with an assumed trace. -/
def vertexEquivFin {r s : ℕ} {y : Bits r} (hy : weight y = s) :
    Vertex s y ≃ Fin (r + s * (r - s)) :=
  Fintype.equivOfCardEq (by rw [card_vertex hy]; simp)

def isolatingPlacement {r s : ℕ} {y : Bits r} (hy : weight y = s) :
    Placement r (r + s * (r - s)) :=
  transportedPlacement (vertexEquivFin hy) (activePort s y)

def isolatingPermutation {r s : ℕ} (x y : Bits r)
    (hx : weight x = s) (hy : weight y = s) :
    Equiv.Perm (Fin (r + s * (r - s))) :=
  transportedPermutation (vertexEquivFin hy)
    (subdividedPerm (matchingPerm x y hx hy))

/-- Concrete computational-basis entry isolation at the exact width
n = r + s(r-s), with actual ordered placement and physical wire permutation.
All r,s are allowed; r=0 and s=0 require no exceptional assumption. -/
theorem trace_isolation {r s : ℕ} (x y : Bits r)
    (hx : weight x = s) (hy : weight y = s) (U : QubitMatrix r) :
    Matrix.trace (sectorRestriction s
      (place (isolatingPlacement hy) U *
        physicalPermutation (isolatingPermutation x y hx hy))) = U y x := by
  have ht := trace_transport (r := r) (n := r + s * (r - s)) (s := s)
    (V := Vertex s y) (vertexEquivFin hy) (activePort s y)
    (subdividedPerm (s := s) (y := y) (matchingPerm x y hx hy)) U
  have hi := labeled_trace_isolation x y hx hy U
  exact ht.trans hi

/-- Existential packaging is a CONSEQUENCE of the concrete construction. -/
theorem exists_physical_trace_isolation {r s : ℕ} (x y : Bits r)
    (hx : weight x = s) (hy : weight y = s) :
    ∃ (p : Placement r (r + s * (r - s)))
      (σ : Equiv.Perm (Fin (r + s * (r - s)))),
      ∀ U : QubitMatrix r,
        Matrix.trace (sectorRestriction s (place p U * physicalPermutation σ)) = U y x := by
  exact ⟨isolatingPlacement hy, isolatingPermutation x y hx hy,
    fun U => trace_isolation x y hx hy U⟩

/-! ## The witness is an element of the actual finite normalized tower -/

/-- A native placement followed on the right by the constructed physical
permutation, realized in the existing group of actual matrix units. -/
def nativeIsolatingUnit (G : GateLibrary) (a : Fin G.size) {s : ℕ}
    (x y : Bits (G.arity a)) (hx : weight x = s) (hy : weight y = s) :
    AmbientGroup (G.arity a + s * (G.arity a - s)) :=
  nativeGateUnit (G := G) {gate := a, placement := isolatingPlacement hy} *
    physicalPermutationHom _ (isolatingPermutation x y hx hy)

@[simp] theorem nativeIsolatingUnit_val (G : GateLibrary) (a : Fin G.size) {s : ℕ}
    (x y : Bits (G.arity a)) (hx : weight x = s) (hy : weight y = s) :
    (nativeIsolatingUnit G a x y hx hy :
      QubitMatrix (G.arity a + s * (G.arity a - s))) =
      place (isolatingPlacement hy) (G.matrix a) *
        physicalPermutation (isolatingPermutation x y hx hy) := rfl

theorem nativeIsolatingUnit_mem (G : GateLibrary) (a : Fin G.size) {s : ℕ}
    (x y : Bits (G.arity a)) (hx : weight x = s) (hy : weight y = s) :
    nativeIsolatingUnit G a x y hx hy ∈
      widthGroup G (G.arity a + s * (G.arity a - s)) := by
  exact (widthGroup G _).mul_mem (nativeGateUnit_mem_widthGroup _)
    (physicalPermutation_mem_widthGroup G _)

theorem nativeIsolatingUnit_trace (G : GateLibrary) (a : Fin G.size) {s : ℕ}
    (x y : Bits (G.arity a)) (hx : weight x = s) (hy : weight y = s) :
    Matrix.trace (sectorRestriction s
      (nativeIsolatingUnit G a x y hx hy :
        QubitMatrix (G.arity a + s * (G.arity a - s)))) = G.matrix a y x := by
  rw [nativeIsolatingUnit_val]
  exact trace_isolation x y hx hy (G.matrix a)

/-- Under number conservation and projective finiteness at every
width, each normalized entry between equal-weight strings is the trace
of a finite-order matrix on a weight sector. -/
theorem normalized_entry_is_finite_order_trace {G : GateLibrary}
    (h : LibraryConservesNumber G) (hfinite : AllWidthsProjectivelyFinite G)
    (a : Fin G.size) {s : ℕ} (x y : Bits (G.arity a))
    (hx : weight x = s) (hy : weight y = s) :
    ∃ m : ℕ, 0 < m ∧
      sectorRestriction s
        (place (isolatingPlacement hy) ((vacuumNormalizedLibrary G h).matrix a) *
          physicalPermutation (isolatingPermutation x y hx hy)) ^ m = 1 ∧
      Matrix.trace (sectorRestriction s
        (place (isolatingPlacement hy) ((vacuumNormalizedLibrary G h).matrix a) *
          physicalPermutation (isolatingPermutation x y hx hy))) =
        (vacuumNormalizedLibrary G h).matrix a y x := by
  let n := G.arity a + s * (G.arity a - s)
  let u := nativeIsolatingUnit (vacuumNormalizedLibrary G h) a x y hx hy
  have hu : u ∈ widthGroup (vacuumNormalizedLibrary G h) n :=
    nativeIsolatingUnit_mem (vacuumNormalizedLibrary G h) a x y hx hy
  obtain ⟨m, hm, hpow⟩ := normalized_sectorRestriction_exists_pos_pow_eq_one
    h n s (hfinite n) u hu
  refine ⟨m, hm, ?_, ?_⟩
  · simpa only [u, nativeIsolatingUnit_val] using hpow
  · exact trace_isolation x y hx hy ((vacuumNormalizedLibrary G h).matrix a)

end

end AdditiveDichotomyRebuild.WeightTraceIsolation
