import AdditiveDichotomyRebuild.HermitianSchmidtExpansion
import AdditiveDichotomyRebuild.TensorFrameReflection

/-!
# One-site overlap geometry at arbitrary ports

Each chosen port is an arbitrary element of `Fin n`, and its complement
retains the original labels. Two ordered placements share exactly the
selected wire. Reindexing their matrices gives `placeLeft` and
`placeRight`.

Expansions with independent Hermitian tails convert the physical
overlap relations into equations on the local coefficients. For a
nonzero Hermitian operator with signed self-overlap, the coefficients
at each port lie in the span of the identity and one axis. Under signed
overlap, two nonparallel nonscalar directions force the
corresponding local spaces to lie on orthogonal axis lines. When all
overlaps commute, one common plane works for the family.
-/

namespace AdditiveDichotomyRebuild.PortLocalAxisGeometry

open GateSemantics (Bit Bits QubitMatrix Placement)
open OneSitePauliAlgebra OneSiteCoefficientExtraction HermitianSchmidtExpansion
open TensorMonomialReflection (reindex)
open TensorFrameReflection (reindex_mul reindex_conjTranspose)
open scoped BigOperators Matrix

noncomputable section

/-! ## A selected bit and its actual complementary ports -/

abbrev OtherPort {n : ℕ} (i : Fin n) := {k : Fin n // k ≠ i}
abbrev PortBits {n : ℕ} (i : Fin n) := OtherPort i → Bit

def joinPort {n : ℕ} (i : Fin n) (b : Bit) (t : PortBits i) : Bits n :=
  fun k => if h : k = i then b else t ⟨k, h⟩

@[simp] theorem joinPort_selected {n : ℕ} (i : Fin n)
    (b : Bit) (t : PortBits i) : joinPort i b t i = b := by
  simp [joinPort]

@[simp] theorem joinPort_other {n : ℕ} (i : Fin n)
    (b : Bit) (t : PortBits i) (k : OtherPort i) :
    joinPort i b t k.val = t k := by
  simp [joinPort, k.property]

/-- A literal equivalence of computational strings, with no arity order
change hidden in the operator. At arity one the tail string type is a
singleton, not an empty matrix index type. At arity zero there is no port. -/
def portBitsEquiv {n : ℕ} (i : Fin n) : Bits n ≃ Bit × PortBits i where
  toFun x := (x i, fun k => x k.val)
  invFun p := joinPort i p.1 p.2
  left_inv x := by
    funext k
    by_cases h : k = i <;> simp [joinPort, h]
  right_inv p := by
    apply Prod.ext
    · exact joinPort_selected i p.1 p.2
    · funext k
      exact joinPort_other i p.1 p.2 k

def portMatrix {n : ℕ} (i : Fin n) (T : QubitMatrix n) :
    Matrix (Bit × PortBits i) (Bit × PortBits i) ℂ :=
  reindex (portBitsEquiv i).symm (portBitsEquiv i).symm T

@[simp] theorem portMatrix_apply {n : ℕ} (i : Fin n) (T : QubitMatrix n)
    (p q : Bit × PortBits i) :
    portMatrix i T p q = T (joinPort i p.1 p.2) (joinPort i q.1 q.2) := rfl

theorem portMatrix_injective {n : ℕ} (i : Fin n) :
    Function.Injective (portMatrix i) := by
  intro T U h
  apply Matrix.ext
  intro x y
  have he := congrArg (fun M => M (portBitsEquiv i x) (portBitsEquiv i y)) h
  simpa only [portMatrix, reindex, Equiv.symm_apply_apply] using he

@[simp] theorem portMatrix_zero {n : ℕ} (i : Fin n) :
    portMatrix i (0 : QubitMatrix n) = 0 := rfl

theorem portMatrix_ne_zero {n : ℕ} (i : Fin n) {T : QubitMatrix n}
    (hT : T ≠ 0) : portMatrix i T ≠ 0 := by
  intro h
  exact hT (portMatrix_injective i (h.trans (portMatrix_zero i).symm))

theorem portMatrix_hermitian {n : ℕ} (i : Fin n) {T : QubitMatrix n}
    (hT : TailHermitian T) : TailHermitian (portMatrix i T) := by
  unfold TailHermitian portMatrix at *
  rw [← reindex_conjTranspose, hT]

/-! ## Two actual ordered placements meeting at their selected ports -/

/-- Left wires retain all their labels; only the nonshared right wires are
added. This avoids padding unused wires or deleting any native port. -/
abbrev OverlapWire {n m : ℕ} (j : Fin m) := Fin n ⊕ OtherPort j

abbrev overlapWidth {n m : ℕ} (j : Fin m) : ℕ :=
  Fintype.card (OverlapWire (n := n) j)

def overlapWireEquiv {n m : ℕ} (j : Fin m) :
    OverlapWire (n := n) j ≃ Fin (overlapWidth (n := n) j) :=
  Fintype.equivFin _

def overlapLeft {n m : ℕ} (j : Fin m) : Placement n (overlapWidth (n := n) j) where
  toFun k := overlapWireEquiv (n := n) j (Sum.inl k)
  inj' := by
    intro a b h
    exact Sum.inl.inj ((overlapWireEquiv (n := n) j).injective h)

theorem overlapLeft_apply {n m : ℕ} (j : Fin m) (k : Fin n) :
    overlapLeft (n := n) j k = overlapWireEquiv (n := n) j (Sum.inl k) := rfl

def overlapRight {n m : ℕ} (i : Fin n) (j : Fin m) :
    Placement m (overlapWidth (n := n) j) where
  toFun k := overlapWireEquiv (n := n) j
    (if h : k = j then Sum.inl i else Sum.inr ⟨k, h⟩)
  inj' := by
    intro a b h
    have he := (overlapWireEquiv (n := n) j).injective h
    by_cases ha : a = j <;> by_cases hb : b = j
    · exact ha.trans hb.symm
    · simp [ha, hb] at he
    · simp [ha, hb] at he
    · have hs : (⟨a, ha⟩ : OtherPort j) = ⟨b, hb⟩ := by
        simpa only [dif_neg ha, dif_neg hb, Sum.inr.injEq] using he
      exact congrArg Subtype.val hs

@[simp] theorem overlapRight_selected {n m : ℕ} (i : Fin n) (j : Fin m) :
    overlapRight i j j = overlapLeft (n := n) j i := by
  simp only [overlapLeft_apply]
  simp [overlapRight]

@[simp] theorem overlapRight_other {n m : ℕ}
    (i : Fin n) (j : Fin m) (k : OtherPort j) :
    overlapRight i j k.val = overlapWireEquiv (n := n) j (Sum.inr k) := by
  simp [overlapRight, k.property]

/-- The incidence equation is stronger than a cardinality assertion: it
identifies the native port on each side of the unique intersection. -/
theorem overlapLeft_eq_overlapRight_iff {n m : ℕ}
    (i : Fin n) (j : Fin m) (a : Fin n) (b : Fin m) :
    overlapLeft (n := n) j a = overlapRight i j b ↔ a = i ∧ b = j := by
  constructor
  · intro h
    by_cases hb : b = j
    · subst b
      rw [overlapRight_selected] at h
      exact ⟨(overlapLeft (n := n) j).injective h, rfl⟩
    · have he := (overlapWireEquiv (n := n) j).injective h
      simp [overlapLeft, overlapRight, hb] at he
  · rintro ⟨rfl, rfl⟩
    exact (overlapRight_selected _ _).symm

/-- This is the literal support predicate used by the physical overlap
hypotheses below, not an assumed commutation of local Schmidt spaces. -/
def MeetExactlyOne {n m N : ℕ} (p : Placement n N) (q : Placement m N) : Prop :=
  ∃ w : Fin N, ∀ v, (v ∈ Set.range p ∧ v ∈ Set.range q) ↔ v = w

theorem overlap_placements_meet_exactly_one {n m : ℕ}
    (i : Fin n) (j : Fin m) : MeetExactlyOne (overlapLeft (n := n) j) (overlapRight i j) := by
  refine ⟨overlapLeft (n := n) j i, ?_⟩
  intro v
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    obtain ⟨ha, _⟩ := (overlapLeft_eq_overlapRight_iff i j a b).mp hb.symm
    rw [ha]
  · intro h
    subst v
    exact ⟨⟨i, rfl⟩, ⟨j, overlapRight_selected i j⟩⟩

/-! ## The full overlapping register has one common bit and two tails -/

def overlapJoin {n m : ℕ} (i : Fin n) (j : Fin m)
    (p : Bit × (PortBits i × PortBits j)) : Bits (overlapWidth (n := n) j) :=
  fun w => match (overlapWireEquiv (n := n) j).symm w with
    | Sum.inl k => joinPort i p.1 p.2.1 k
    | Sum.inr k => p.2.2 k

@[simp] theorem overlapJoin_left {n m : ℕ} (i : Fin n) (j : Fin m)
    (p : Bit × (PortBits i × PortBits j)) (k : Fin n) :
    overlapJoin i j p (overlapLeft (n := n) j k) = joinPort i p.1 p.2.1 k := by
  simp [overlapJoin, overlapLeft_apply]

@[simp] theorem overlapJoin_right {n m : ℕ} (i : Fin n) (j : Fin m)
    (p : Bit × (PortBits i × PortBits j)) (k : Fin m) :
    overlapJoin i j p (overlapRight i j k) = joinPort j p.1 p.2.2 k := by
  by_cases hk : k = j
  · subst k
    simp
  · simp [overlapJoin, overlapRight, joinPort, hk]

@[simp] theorem overlapJoin_extra {n m : ℕ} (i : Fin n) (j : Fin m)
    (p : Bit × (PortBits i × PortBits j)) (k : OtherPort j) :
    overlapJoin i j p (overlapWireEquiv (n := n) j (Sum.inr k)) = p.2.2 k := by
  simp [overlapJoin]

def overlapBitsEquiv {n m : ℕ} (i : Fin n) (j : Fin m) :
    Bits (overlapWidth (n := n) j) ≃ Bit × (PortBits i × PortBits j) where
  toFun x := (x (overlapLeft (n := n) j i),
    (fun k => x (overlapLeft (n := n) j k.val),
      fun k => x (overlapWireEquiv (n := n) j (Sum.inr k))))
  invFun := overlapJoin i j
  left_inv x := by
    funext w
    obtain ⟨s, rfl⟩ := (overlapWireEquiv (n := n) j).surjective w
    cases s with
    | inl k =>
      change overlapJoin i j _ (overlapLeft (n := n) j k) = _
      rw [overlapJoin_left]
      by_cases hk : k = i <;> simp [joinPort, hk, overlapLeft_apply]
    | inr k => simp
  right_inv p := by
    apply Prod.ext
    · simp
    · apply Prod.ext
      · funext k
        simp
      · funext k
        simp

theorem agreeOff_overlapLeft_iff {n m : ℕ} (i : Fin n) (j : Fin m)
    (x y : Bit × (PortBits i × PortBits j)) :
    GateSemantics.AgreeOff (overlapLeft (n := n) j) (overlapJoin i j x) (overlapJoin i j y) ↔
      x.2.2 = y.2.2 := by
  constructor
  · intro h
    funext k
    have hn : overlapWireEquiv (n := n) j (Sum.inr k) ∉ Set.range (overlapLeft (n := n) j) := by
      rintro ⟨a, ha⟩
      have he := (overlapWireEquiv (n := n) j).injective ha
      simp [overlapLeft] at he
    simpa using h _ hn
  · intro h w hw
    obtain ⟨s, rfl⟩ := (overlapWireEquiv (n := n) j).surjective w
    cases s with
    | inl k => exact False.elim (hw ⟨k, rfl⟩)
    | inr k => simpa using congrFun h k

theorem agreeOff_overlapRight_iff {n m : ℕ} (i : Fin n) (j : Fin m)
    (x y : Bit × (PortBits i × PortBits j)) :
    GateSemantics.AgreeOff (overlapRight i j) (overlapJoin i j x) (overlapJoin i j y) ↔
      x.2.1 = y.2.1 := by
  constructor
  · intro h
    funext k
    have hn : overlapLeft (n := n) j k.val ∉ Set.range (overlapRight i j) := by
      rintro ⟨b, hb⟩
      exact k.property ((overlapLeft_eq_overlapRight_iff i j k.val b).mp hb.symm).1
    simpa using h _ hn
  · intro h w hw
    obtain ⟨s, rfl⟩ := (overlapWireEquiv (n := n) j).surjective w
    cases s with
    | inl k =>
      by_cases hk : k = i
      · subst k
        exact False.elim (hw ⟨j, overlapRight_selected i j⟩)
      · change overlapJoin i j x (overlapLeft (n := n) j k) =
          overlapJoin i j y (overlapLeft (n := n) j k)
        simpa [joinPort, hk] using congrFun h (⟨k, hk⟩ : OtherPort i)
    | inr k => exact False.elim (hw ⟨k.val, overlapRight_other i j k⟩)

@[simp] theorem restrict_overlapLeft {n m : ℕ} (i : Fin n) (j : Fin m)
    (p : Bit × (PortBits i × PortBits j)) :
    GateSemantics.restrict (overlapLeft (n := n) j) (overlapJoin i j p) =
      joinPort i p.1 p.2.1 := by
  funext k
  exact overlapJoin_left i j p k

@[simp] theorem restrict_overlapRight {n m : ℕ} (i : Fin n) (j : Fin m)
    (p : Bit × (PortBits i × PortBits j)) :
    GateSemantics.restrict (overlapRight i j) (overlapJoin i j p) =
      joinPort j p.1 p.2.2 := by
  funext k
  exact overlapJoin_right i j p k

theorem reindex_place_overlapLeft {n m : ℕ} (i : Fin n) (j : Fin m)
    (T : QubitMatrix n) :
    reindex (overlapBitsEquiv i j).symm (overlapBitsEquiv i j).symm
      (GateSemantics.place (overlapLeft (n := n) j) T) =
      placeLeft (n := PortBits j) (portMatrix i T) := by
  classical
  apply Matrix.ext
  intro p q
  change (if GateSemantics.AgreeOff (overlapLeft (n := n) j)
      (overlapJoin i j p) (overlapJoin i j q) then
      T (GateSemantics.restrict (overlapLeft (n := n) j) (overlapJoin i j p))
        (GateSemantics.restrict (overlapLeft (n := n) j) (overlapJoin i j q)) else 0) = _
  rw [agreeOff_overlapLeft_iff, restrict_overlapLeft, restrict_overlapLeft]
  by_cases h : p.2.2 = q.2.2 <;> simp [placeLeft, h, portMatrix_apply]

theorem reindex_place_overlapRight {n m : ℕ} (i : Fin n) (j : Fin m)
    (T : QubitMatrix m) :
    reindex (overlapBitsEquiv i j).symm (overlapBitsEquiv i j).symm
      (GateSemantics.place (overlapRight i j) T) =
      placeRight (m := PortBits i) (portMatrix j T) := by
  classical
  apply Matrix.ext
  intro p q
  change (if GateSemantics.AgreeOff (overlapRight i j)
      (overlapJoin i j p) (overlapJoin i j q) then
      T (GateSemantics.restrict (overlapRight i j) (overlapJoin i j p))
        (GateSemantics.restrict (overlapRight i j) (overlapJoin i j q)) else 0) = _
  rw [agreeOff_overlapRight_iff, restrict_overlapRight, restrict_overlapRight]
  by_cases h : p.2.1 = q.2.1 <;> simp [placeRight, h, portMatrix_apply]

/-! ## Relations are transported from the physical placement matrices -/

def PhysicalOverlapSigned {n m : ℕ} (T : QubitMatrix n) (U : QubitMatrix m) : Prop :=
  ∀ (N : ℕ) (p : Placement n N) (q : Placement m N), MeetExactlyOne p q →
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      GateSemantics.place p T * GateSemantics.place q U =
        ε • (GateSemantics.place q U * GateSemantics.place p T)

def PhysicalOverlapCommutes {n m : ℕ}
    (T : QubitMatrix n) (U : QubitMatrix m) : Prop :=
  ∀ (N : ℕ) (p : Placement n N) (q : Placement m N), MeetExactlyOne p q →
    GateSemantics.place p T * GateSemantics.place q U =
      GateSemantics.place q U * GateSemantics.place p T

theorem physicalOverlapSigned_of_commutes {n m : ℕ}
    {T : QubitMatrix n} {U : QubitMatrix m} (h : PhysicalOverlapCommutes T U) :
    PhysicalOverlapSigned T U := by
  intro N p q hpq
  refine ⟨1, Or.inl rfl, ?_⟩
  simpa using h N p q hpq

theorem port_overlap_signed {n m : ℕ} (i : Fin n) (j : Fin m)
    (T : QubitMatrix n) (U : QubitMatrix m) (h : PhysicalOverlapSigned T U) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      placeLeft (n := PortBits j) (portMatrix i T) *
          placeRight (m := PortBits i) (portMatrix j U) =
        ε • (placeRight (m := PortBits i) (portMatrix j U) *
          placeLeft (n := PortBits j) (portMatrix i T)) := by
  obtain ⟨ε, hε, heq⟩ := h _ (overlapLeft (n := n) j) (overlapRight i j)
    (overlap_placements_meet_exactly_one i j)
  refine ⟨ε, hε, ?_⟩
  let e := (overlapBitsEquiv i j).symm
  have hh := congrArg (reindex e e) heq
  have hsmul (M : QubitMatrix (overlapWidth (n := n) j)) :
      reindex e e (ε • M) = ε • reindex e e M := rfl
  rw [hsmul, reindex_mul e e e, reindex_mul e e e] at hh
  simpa only [e, reindex_place_overlapLeft, reindex_place_overlapRight] using hh

theorem port_overlap_commutes {n m : ℕ} (i : Fin n) (j : Fin m)
    (T : QubitMatrix n) (U : QubitMatrix m) (h : PhysicalOverlapCommutes T U) :
    placeLeft (n := PortBits j) (portMatrix i T) *
        placeRight (m := PortBits i) (portMatrix j U) =
      placeRight (m := PortBits i) (portMatrix j U) *
        placeLeft (n := PortBits j) (portMatrix i T) := by
  let e := (overlapBitsEquiv i j).symm
  have hh := congrArg (reindex e e)
    (h _ (overlapLeft (n := n) j) (overlapRight i j) (overlap_placements_meet_exactly_one i j))
  rw [reindex_mul e e e, reindex_mul e e e] at hh
  simpa only [e, reindex_place_overlapLeft, reindex_place_overlapRight] using hh

/-- Each actual port has an independently constructed Hermitian expansion
whose entire local span is in an identity/axis plane. The original operator,
its original port index, and physical ordered-placement hypothesis are the
only inputs. This theorem does not assert one axis works at other ports. -/
theorem actual_port_exists_axis_plane {n : ℕ} (i : Fin n) (T : QubitMatrix n)
    (hT : TailHermitian T) (hne : T ≠ 0) (hoverlap : PhysicalOverlapSigned T T) :
    ∃ r : ℕ, ∃ A : Fin r → UnaryMatrix,
      ∃ B : Fin r → Matrix (PortBits i) (PortBits i) ℂ, ∃ P : UnaryMatrix,
        portMatrix i T = expandedOperator A B ∧
        (∀ a, Hermitian (A a)) ∧ (∀ a, TailHermitian (B a)) ∧
        LinearIndependent ℝ B ∧ IsUnaryAxis P ∧
        (∀ a, ∃ c d : ℝ, A a = (c : ℂ) • (1 : UnaryMatrix) + (d : ℂ) • P) ∧
        Submodule.span ℝ (Set.range A) ≤
          Submodule.span ℝ ({(1 : UnaryMatrix), P} : Set UnaryMatrix) := by
  obtain ⟨ε, hε, hs⟩ := port_overlap_signed i i T T hoverlap
  apply hermitian_self_overlap_exists_axis_plane (portMatrix i T)
    (portMatrix_hermitian i hT) (portMatrix_ne_zero i hne)
  rcases hε with rfl | rfl
  · exact Or.inl (by simpa using hs)
  · exact Or.inr (by simpa using hs)

/-! ## Actual cross-port overlaps control all local coefficients -/

/-- Expansions are arguments only to this reuse theorem. The family theorem
below constructs them internally from actual Hermitian matrices. -/
theorem port_coefficients_signed
    {n m r s : ℕ} (i : Fin n) (j : Fin m)
    (T : QubitMatrix n) (U : QubitMatrix m)
    (A : Fin r → UnaryMatrix) (B : Fin r → Matrix (PortBits i) (PortBits i) ℂ)
    (C : Fin s → UnaryMatrix) (D : Fin s → Matrix (PortBits j) (PortBits j) ℂ)
    (hexpT : portMatrix i T = expandedOperator A B)
    (hexpU : portMatrix j U = expandedOperator C D)
    (hBH : ∀ a, TailHermitian (B a)) (hDH : ∀ a, TailHermitian (D a))
    (hBI : LinearIndependent ℝ B) (hDI : LinearIndependent ℝ D)
    (hoverlap : PhysicalOverlapSigned T U) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ a b, A a * C b = ε • (C b * A a) := by
  obtain ⟨ε, hε, hs⟩ := port_overlap_signed i j T U hoverlap
  rw [hexpT, hexpU, placeLeft_expandedOperator, placeRight_expandedOperator] at hs
  exact ⟨ε, hε, overlap_signed_coefficients A B C D hBH hDH
    ((finiteIndependent_iff_linearIndependent B).mpr hBI)
    ((finiteIndependent_iff_linearIndependent D).mpr hDI) ε hs⟩

theorem port_coefficients_commute
    {n m r s : ℕ} (i : Fin n) (j : Fin m)
    (T : QubitMatrix n) (U : QubitMatrix m)
    (A : Fin r → UnaryMatrix) (B : Fin r → Matrix (PortBits i) (PortBits i) ℂ)
    (C : Fin s → UnaryMatrix) (D : Fin s → Matrix (PortBits j) (PortBits j) ℂ)
    (hexpT : portMatrix i T = expandedOperator A B)
    (hexpU : portMatrix j U = expandedOperator C D)
    (hBH : ∀ a, TailHermitian (B a)) (hDH : ∀ a, TailHermitian (D a))
    (hBI : LinearIndependent ℝ B) (hDI : LinearIndependent ℝ D)
    (hoverlap : PhysicalOverlapCommutes T U) :
    ∀ a b, A a * C b = C b * A a := by
  have hs := port_overlap_commutes i j T U hoverlap
  rw [hexpT, hexpU, placeLeft_expandedOperator, placeRight_expandedOperator] at hs
  have hc := overlap_signed_coefficients A B C D hBH hDH
    ((finiteIndependent_iff_linearIndependent B).mpr hBI)
    ((finiteIndependent_iff_linearIndependent D).mpr hDI) 1 (by simpa using hs)
  simpa only [one_smul] using hc

/-! ## A nonparallel pair forces both entire local spaces to be pure axes -/

/-- This proves the second paragraph's "every other member" step, not only
purity of the initially chosen nonscalar pair. The same sign must apply to
all coefficients in the two finite families. That uniform sign is obtained
from actual placement overlap in the next theorem. -/
theorem nonparallel_signed_families_pure
    {r s : ℕ} (a b : Fin r → ℝ) (c d : Fin s → ℝ)
    (u v : Coordinates) (hnp : cross u v ≠ zeroCoordinates)
    (ia : Fin r) (ic : Fin s) (hb : b ia ≠ 0) (hd : d ic ≠ 0)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hs : ∀ k l,
      matrix (a k) (scale (b k) u) * matrix (c l) (scale (d l) v) =
        ε • (matrix (c l) (scale (d l) v) * matrix (a k) (scale (b k) u))) :
    ε = -1 ∧ (∀ k, a k = 0) ∧ (∀ l, c l = 0) ∧ dot u v = 0 := by
  have hneg : ε = -1 := by
    rcases hε with hp | hn
    · have hc := hs ia ic
      rw [hp, one_smul] at hc
      exact False.elim (nonparallel_affine_not_commute
        (a ia) (b ia) (c ic) (d ic) u v hnp (mul_ne_zero hb hd) hc)
    · exact hn
  have hanti (k : Fin r) (l : Fin s) :
      anticommutator (matrix (a k) (scale (b k) u))
        (matrix (c l) (scale (d l) v)) = 0 := by
    have h := hs k l
    rw [hneg, neg_one_smul] at h
    unfold anticommutator
    rw [h, neg_add_cancel]
  obtain ⟨ha0, hc0, horth⟩ :=
    (nonparallel_affine_anticommute_iff
      (a ia) (b ia) (c ic) (d ic) u v hnp (mul_ne_zero hb hd)).mp (hanti ia ic)
  have hu : u ≠ zeroCoordinates := by
    intro h
    exact hnp (by simp [h])
  have hv : v ≠ zeroCoordinates := by
    intro h
    exact hnp (by simp [h])
  have hbu : scale (b ia) u ≠ zeroCoordinates := by
    intro h
    exact ((scale_eq_zero_iff (b ia) u).mp h).elim hb hu
  have hdv : scale (d ic) v ≠ zeroCoordinates := by
    intro h
    exact ((scale_eq_zero_iff (d ic) v).mp h).elim hd hv
  refine ⟨hneg, ?_, ?_, horth⟩
  · intro k
    have h := hanti k ic
    rw [hc0] at h
    exact ((matrix_anticommute_axis_iff
      (a k) (scale (b k) u) (scale (d ic) v) hdv).mp h).1
  · intro l
    have h := hanti ia l
    rw [ha0] at h
    have hswap : anticommutator (matrix (c l) (scale (d l) v))
        (axis (scale (b ia) u)) = 0 := by
      simpa only [anticommutator, axis, add_comm] using h
    exact ((matrix_anticommute_axis_iff
      (c l) (scale (d l) v) (scale (b ia) u) hbu).mp hswap).1

/-- Under the signed overlap relation, nonparallel nonscalar directions
at the two selected ports force every local coefficient in the expansions
of `actual_port_exists_axis_plane` to have zero scalar part. The two axes
are orthogonal, and multiplying their product by `i` gives a third axis.
The conclusion concerns these two ports. -/
theorem port_nonparallel_spaces_are_pure
    {n m r s : ℕ} (i : Fin n) (j : Fin m)
    (T : QubitMatrix n) (U : QubitMatrix m)
    (A : Fin r → UnaryMatrix) (B : Fin r → Matrix (PortBits i) (PortBits i) ℂ)
    (C : Fin s → UnaryMatrix) (D : Fin s → Matrix (PortBits j) (PortBits j) ℂ)
    (hexpT : portMatrix i T = expandedOperator A B)
    (hexpU : portMatrix j U = expandedOperator C D)
    (hBH : ∀ k, TailHermitian (B k)) (hDH : ∀ l, TailHermitian (D l))
    (hBI : LinearIndependent ℝ B) (hDI : LinearIndependent ℝ D)
    (hoverlap : PhysicalOverlapSigned T U)
    (a b : Fin r → ℝ) (c d : Fin s → ℝ) (u v : Coordinates)
    (hA : ∀ k, A k = matrix (a k) (scale (b k) u))
    (hC : ∀ l, C l = matrix (c l) (scale (d l) v))
    (hu : normSq u = 1) (hv : normSq v = 1)
    (hnp : cross u v ≠ zeroCoordinates)
    (ia : Fin r) (ic : Fin s) (hb : b ia ≠ 0) (hd : d ic ≠ 0) :
    dot u v = 0 ∧
      (∀ k, A k = (b k : ℂ) • axis u) ∧
      (∀ l, C l = (d l : ℂ) • axis v) ∧
      IsUnaryAxis (Complex.I • (axis u * axis v)) := by
  obtain ⟨ε, hε, hs⟩ := port_coefficients_signed i j T U A B C D
    hexpT hexpU hBH hDH hBI hDI hoverlap
  have hs' : ∀ k l,
      matrix (a k) (scale (b k) u) * matrix (c l) (scale (d l) v) =
        ε • (matrix (c l) (scale (d l) v) * matrix (a k) (scale (b k) u)) := by
    intro k l
    simpa only [hA, hC] using hs k l
  obtain ⟨_, ha, hc, horth⟩ :=
    nonparallel_signed_families_pure a b c d u v hnp ia ic hb hd ε hε hs'
  refine ⟨horth, ?_, ?_, i_product_isUnaryAxis hu hv horth⟩
  · intro k
    rw [hA k, ha k]
    exact axis_scale (b k) u
  · intro l
    rw [hC l, hc l]
    exact axis_scale (d l) v

/-! ## One genuine common plane across an arbitrary operator family -/

abbrev FamilyPort {ι : Type*} (width : ι → ℕ) := (t : ι) × Fin (width t)

/-- With every physical one-site overlap commuting, a single unary axis
works simultaneously for every local coefficient of every operator and every
native port. Empty families and width-zero members are allowed. The needed
expansions and their independent Hermitian tails are constructed, not assumed.
Nonzero inputs are unnecessary in this all-commuting special case. -/
theorem family_common_axis_plane
    {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t))
    (hT : ∀ t, TailHermitian (T t))
    (hoverlap : ∀ t u, PhysicalOverlapCommutes (T t) (T u)) :
    ∃ r : FamilyPort width → ℕ,
      ∃ A : (p : FamilyPort width) → Fin (r p) → UnaryMatrix,
      ∃ B : (p : FamilyPort width) → Fin (r p) →
        Matrix (PortBits p.2) (PortBits p.2) ℂ,
      ∃ P : UnaryMatrix, IsUnaryAxis P ∧
        (∀ p, portMatrix p.2 (T p.1) = expandedOperator (A p) (B p)) ∧
        (∀ p a, Hermitian (A p a)) ∧
        (∀ p a, TailHermitian (B p a)) ∧
        (∀ p, LinearIndependent ℝ (B p)) ∧
        (∀ p a, ∃ c d : ℝ,
          A p a = (c : ℂ) • (1 : UnaryMatrix) + (d : ℂ) • P) ∧
        ∀ p, Submodule.span ℝ (Set.range (A p)) ≤
          Submodule.span ℝ ({(1 : UnaryMatrix), P} : Set UnaryMatrix) := by
  classical
  have hexists (p : FamilyPort width) :=
    exists_hermitian_independent_tail_expansion
      (portMatrix p.2 (T p.1)) (portMatrix_hermitian p.2 (hT p.1))
  choose r A B hAH hBH hBI hexp using hexists
  let S : Set UnaryMatrix := {M | ∃ (p : FamilyPort width) (a : Fin (r p)), A p a = M}
  have hSH : ∀ M ∈ S, Hermitian M := by
    rintro M ⟨p, a, rfl⟩
    exact hAH p a
  have hSC : ∀ M ∈ S, ∀ N ∈ S, M * N = N * M := by
    rintro M ⟨p, a, rfl⟩ N ⟨q, b, rfl⟩
    exact port_coefficients_commute p.2 q.2 (T p.1) (T q.1)
      (A p) (B p) (A q) (B q) (hexp p) (hexp q)
      (hBH p) (hBH q) (hBI p) (hBI q) (hoverlap p.1 q.1) a b
  obtain ⟨P, hP, hplane⟩ := commuting_hermitian_family_in_axis_plane S hSH hSC
  have hAplane : ∀ p a, ∃ c d : ℝ,
      A p a = (c : ℂ) • (1 : UnaryMatrix) + (d : ℂ) • P := by
    intro p a
    exact hplane (A p a) ⟨p, a, rfl⟩
  exact ⟨r, A, B, P, hP, hexp, hAH, hBH, hBI, hAplane,
    fun p => local_span_le_axis_plane (A p) P (hAplane p)⟩

/-- Alias for `family_common_axis_plane`. The indexing family may be infinite. -/
abbrev finite_family_common_axis_plane := @family_common_axis_plane

end

end AdditiveDichotomyRebuild.PortLocalAxisGeometry
