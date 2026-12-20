import AdditiveDichotomyRebuild.StandardQuantumGateInverse

/-! Exact positive words over H, T, and ordered CNOT.  The CCZ word
computes the three pair parities and the triple parity with CNOT, applies
their phases, and uncomputes each parity.  Hadamards on the target turn
CCZ into the classical Toffoli permutation. -/
namespace AdditiveDichotomyRebuild.StandardQuantumToffoli

open GateSemantics ComputationalBitModel MainDichotomySpecification
open StandardQuantumGateLibrary StandardQuantumGateInverse
open NativeInversePlacement PositiveNativeInverseApproximation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def wirePlacement {n : ℕ} (i : Fin n) : Placement 1 n where
  toFun _ := i
  inj' _ _ _ := Subsingleton.elim _ _

def pairPlacement {n : ℕ} (i j : Fin n) (h : i ≠ j) : Placement 2 n where
  toFun k := if k = 0 then i else j
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

@[simp] theorem wirePlacement_apply {n : ℕ} (i : Fin n) (k : Fin 1) :
    wirePlacement i k = i := rfl

@[simp] theorem pairPlacement_zero {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    pairPlacement i j h 0 = i := rfl

@[simp] theorem pairPlacement_one {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    pairPlacement i j h 1 = j := rfl

def hadamardApplication {n : ℕ} (i : Fin n) : GateApplication standardLibrary n := by
  refine ⟨⟨0, by change 0 < 3; decide⟩, ?_⟩
  change Placement 1 n
  exact wirePlacement i

def tApplication {n : ℕ} (i : Fin n) : GateApplication standardLibrary n := by
  refine ⟨⟨1, by change 1 < 3; decide⟩, ?_⟩
  change Placement 1 n
  exact wirePlacement i

def cnotApplication {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    GateApplication standardLibrary n := by
  refine ⟨⟨2, by change 2 < 3; decide⟩, ?_⟩
  change Placement 2 n
  exact pairPlacement i j h

def xorBit (a b : Bit) : Bit := if a = 0 then b else flipBit b

@[simp] theorem xorBit_cancel (a b : Bit) : xorBit a (xorBit a b) = b := by
  by_cases ha : a = 0 <;> simp [xorBit, ha]

def cnotAction {n : ℕ} (i j : Fin n) (x : Bits n) : Bits n :=
  Function.update x j (xorBit (x i) (x j))

@[simp] theorem cnotAction_target {n : ℕ} (i j : Fin n) (x : Bits n) :
    cnotAction i j x j = xorBit (x i) (x j) := by simp [cnotAction]

theorem cnotAction_other {n : ℕ} (i j k : Fin n) (h : k ≠ j) (x : Bits n) :
    cnotAction i j x k = x k := by simp [cnotAction, h]

def cnotPerm {n : ℕ} (i j : Fin n) (h : i ≠ j) : Equiv.Perm (Bits n) where
  toFun := cnotAction i j
  invFun := cnotAction i j
  left_inv x := by
    funext k
    by_cases hk : k = j
    · subst k
      rw [cnotAction_target, cnotAction_other _ _ _ h, cnotAction_target, xorBit_cancel]
    · rw [cnotAction_other _ _ _ hk, cnotAction_other _ _ _ hk]
  right_inv x := by
    funext k
    by_cases hk : k = j
    · subst k
      rw [cnotAction_target, cnotAction_other _ _ _ h, cnotAction_target, xorBit_cancel]
    · rw [cnotAction_other _ _ _ hk, cnotAction_other _ _ _ hk]

def basisMap {α : Type} [DecidableEq α] (f : α → α) (p : α → ℂ) : Matrix α α ℂ :=
  fun y x => if y = f x then p x else 0

private theorem basisMap_id {α : Type} [DecidableEq α] (p : α → ℂ) :
    basisMap id p = Matrix.diagonal p := by
  ext y x
  by_cases h : y = x <;> simp [basisMap, h]

private theorem basisMap_mul {α : Type} [Fintype α] [DecidableEq α]
    (f g : α → α) (p q : α → ℂ) :
    basisMap g q * basisMap f p = basisMap (g ∘ f) (fun x => q (f x) * p x) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · by_cases h : y = g (f x) <;> simp [basisMap, h]
  · intro z _ hz
    simp [basisMap, hz]
  · simp

private theorem basisMap_adjoint_perm {α : Type} [DecidableEq α] (e : Equiv.Perm α) :
    (basisMap e (fun _ => (1 : ℂ))).conjTranspose = basisMap e.symm (fun _ => 1) := by
  ext y x
  have h : x = e y ↔ y = e.symm x := by
    constructor
    · intro hx
      rw [hx, Equiv.symm_apply_apply]
    · intro hy
      rw [hy, Equiv.apply_symm_apply]
  simp [Matrix.conjTranspose_apply, basisMap, h]

theorem cnotApplication_matrix {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (cnotApplication i j h).matrix = basisMap (cnotPerm i j h) (fun _ => 1) := by
  classical
  ext y x
  let p := pairPlacement i j h
  have hj : j ∈ Set.range p := ⟨1, pairPlacement_one _ _ _⟩
  have he : y = cnotAction i j x ↔
      AgreeOff p y x ∧ (y i = x i ∧ y j = xorBit (x i) (x j)) := by
    constructor
    · rintro rfl
      exact ⟨fun k hk => cnotAction_other _ _ _ (fun heq => hk (by simpa only [heq] using hj)) _,
        cnotAction_other _ _ _ h _, cnotAction_target _ _ _⟩
    · rintro ⟨hoff, h₀, h₁⟩
      funext k
      by_cases hk : k = j
      · subst k
        rwa [cnotAction_target]
      rw [cnotAction_other _ _ _ hk]
      by_cases hk' : k = i
      · subst k
        exact h₀
      apply hoff
      rintro ⟨s, hs⟩
      fin_cases s
      · exact hk' hs.symm
      · exact hk hs.symm
  change place p (pairCNOT.submatrix twoBitEquiv twoBitEquiv) y x =
    (if y = cnotAction i j x then 1 else 0)
  simp only [he, place, Matrix.submatrix_apply, pairCNOT, twoBitEquiv, Equiv.coe_fn_mk,
    Prod.mk.injEq, restrict, p, pairPlacement_zero, pairPlacement_one, xorBit, ite_and]

private def placedUnary {n : ℕ} (i : Fin n) (U : UnaryMatrix) : QubitMatrix n :=
  place (wirePlacement i) (U.submatrix oneBitEquiv oneBitEquiv)

private theorem placedUnary_mul {n : ℕ} (i : Fin n) (U V : UnaryMatrix) :
    placedUnary i U * placedUnary i V = placedUnary i (U * V) := by
  unfold placedUnary
  rw [← place_mul, Matrix.submatrix_mul_equiv U V oneBitEquiv oneBitEquiv oneBitEquiv]

private theorem placedUnary_pow {n : ℕ} (i : Fin n) (U : UnaryMatrix) (m : ℕ) :
    (placedUnary i U) ^ m = placedUnary i (U ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; simp [placedUnary, Matrix.submatrix_one_equiv]
  | succ m ih => rw [pow_succ, pow_succ, ih, placedUnary_mul]

private theorem placedUnary_apply {n : ℕ} (i : Fin n) (U : UnaryMatrix) (y x : Bits n) :
    placedUnary i U y x =
      (by classical exact if AgreeOff (wirePlacement i) y x then U (y i) (x i) else 0) := rfl

private theorem wirePlacement_range {n : ℕ} (i k : Fin n) :
    k ∈ Set.range (wirePlacement i) ↔ k = i := by
  constructor
  · rintro ⟨s, hs⟩
    exact hs.symm
  · rintro rfl
    exact ⟨0, rfl⟩

theorem hadamardApplication_matrix {n : ℕ} (i : Fin n) :
    (hadamardApplication i).matrix = placedUnary i unaryH := rfl

private theorem tApplication_placedUnary {n : ℕ} (i : Fin n) :
    (tApplication i).matrix = placedUnary i unaryT := rfl

def tPhase : ℂ := (1 + Complex.I) * invSqrtTwo

private theorem tPhase_sq : tPhase ^ 2 = Complex.I := by
  unfold tPhase
  rw [mul_pow, invSqrtTwo_sq]
  calc
    (1 + Complex.I)^2 * (1 / 2 : ℂ) =
        (1 + 2 * Complex.I + Complex.I^2) * (1 / 2 : ℂ) := by ring
    _ = Complex.I := by rw [Complex.I_sq]; ring

private theorem tPhase_fourth : tPhase ^ 4 = -1 := by
  change tPhase ^ (2 * 2) = -1
  rw [pow_mul, tPhase_sq, Complex.I_sq]

private theorem tPhase_sixteenth : tPhase ^ 16 = 1 := by
  change tPhase ^ (4 * 4) = 1
  rw [pow_mul, tPhase_fourth]
  norm_num

def phaseBit (b : Bit) : ℂ := tPhase ^ b.val

private theorem unaryT_diagonal : unaryT = Matrix.diagonal phaseBit := by
  ext y x
  fin_cases y <;> fin_cases x <;> simp [unaryT, phaseBit, tPhase]

theorem tApplication_matrix {n : ℕ} (i : Fin n) :
    (tApplication i).matrix = Matrix.diagonal (fun x => phaseBit (x i)) := by
  classical
  rw [tApplication_placedUnary]
  ext y x
  rw [placedUnary_apply, unaryT_diagonal, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst y
    simp [agreeOff_refl]
  · by_cases hoff : AgreeOff (wirePlacement i) y x
    · have hwire : y i ≠ x i := by
        intro he
        apply hyx (eq_of_restrict_eq_of_agreeOff ?_ hoff)
        funext k
        exact he
      simp [hyx, hoff, hwire]
    · simp [hyx, hoff]

/-- Compute a parity into a wire, phase that wire, and uncompute with the
exact positive inverse of the computation. -/
def phaseTerm {n : ℕ} (compute : Circuit standardLibrary n) (i : Fin n) (exponent : ℕ) :
    Circuit standardLibrary n :=
  compute ++ (List.replicate exponent (tApplication i) ++ inverseCircuit compute)

theorem evaluate_phaseTerm {n : ℕ} (compute : Circuit standardLibrary n) (i : Fin n)
    (exponent : ℕ) (e : Equiv.Perm (Bits n))
    (h : evaluate compute = basisMap e (fun _ => 1)) :
    evaluate (phaseTerm compute i exponent) =
      Matrix.diagonal (fun x => phaseBit ((e x) i) ^ exponent) := by
  simp only [phaseTerm, evaluate_append, evaluate_inverseCircuit, evaluate_replicate,
    tApplication_matrix, h, basisMap_adjoint_perm]
  rw [Matrix.diagonal_pow]
  simp only [← basisMap_id]
  rw [basisMap_mul, basisMap_mul]
  have he : ((e.symm ∘ id) ∘ e : Bits n → Bits n) = id :=
    funext fun x => Equiv.symm_apply_apply e x
  simp only [he, one_mul, mul_one, basisMap_id, Pi.pow_apply]

private def ab : GateApplication standardLibrary 3 := cnotApplication 0 1 (by decide)
private def ac : GateApplication standardLibrary 3 := cnotApplication 0 2 (by decide)
private def bc : GateApplication standardLibrary 3 := cnotApplication 1 2 (by decide)

/-- The phases represent the parity identity modulo eight.  The exponent
seven realizes the negative coefficients without inverse gates. -/
def cczWord : Circuit standardLibrary 3 :=
  [tApplication 0, tApplication 1, tApplication 2] ++
    phaseTerm [ab] 1 7 ++ phaseTerm [ac] 2 7 ++ phaseTerm [bc] 2 7 ++
    phaseTerm [ac, bc] 2 1

def cczSign (x : Bits 3) : ℂ := if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then -1 else 1

private theorem phasePolynomial (a b c : Bit) :
    phaseBit (xorBit b (xorBit a c)) * (phaseBit (xorBit b c)^7 *
      (phaseBit (xorBit a c)^7 * (phaseBit (xorBit a b)^7 *
        (phaseBit c * (phaseBit b * phaseBit a))))) =
      if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1 := by
  simp only [phaseBit, ← pow_mul, ← pow_add]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [xorBit, flipBit, tPhase_fourth, tPhase_sixteenth]

private theorem evaluate_tripleParity :
    evaluate [ac, bc] = basisMap
      ((cnotPerm 0 2 (by decide)).trans (cnotPerm 1 2 (by decide))) (fun _ => 1) := by
  simp only [evaluate_cons, evaluate_nil, one_mul, ac, bc, cnotApplication_matrix, basisMap_mul,
    mul_one]
  rfl

theorem evaluate_cczWord : evaluate cczWord = Matrix.diagonal cczSign := by
  have hab : evaluate [ab] = basisMap (cnotPerm 0 1 (by decide)) (fun _ => 1) := by
    simp [ab, cnotApplication_matrix]
  have hac : evaluate [ac] = basisMap (cnotPerm 0 2 (by decide)) (fun _ => 1) := by
    simp [ac, cnotApplication_matrix]
  have hbc : evaluate [bc] = basisMap (cnotPerm 1 2 (by decide)) (fun _ => 1) := by
    simp [bc, cnotApplication_matrix]
  simp only [cczWord, evaluate_append, evaluate_phaseTerm _ _ _ _ hab,
    evaluate_phaseTerm _ _ _ _ hac, evaluate_phaseTerm _ _ _ _ hbc,
    evaluate_phaseTerm _ _ _ _ evaluate_tripleParity, evaluate_cons, evaluate_nil,
    one_mul, tApplication_matrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  have hparity : ((cnotPerm (0 : Fin 3) 2 (by decide)).trans
      (cnotPerm 1 2 (by decide)) x) 2 = xorBit (x 1) (xorBit (x 0) (x 2)) := by
    change cnotAction 1 2 (cnotAction 0 2 x) 2 = _
    rw [cnotAction_target, cnotAction_target, cnotAction_other 0 2 1 (by decide)]
  simp only [hparity, pow_one]
  change phaseBit (xorBit (x 1) (xorBit (x 0) (x 2))) * _ = _
  simp only [cnotPerm, Equiv.coe_fn_mk, cnotAction_target]
  simpa only [cczSign, mul_assoc] using phasePolynomial (x 0) (x 1) (x 2)

private def unaryZ : UnaryMatrix := Matrix.diagonal (fun b => if b = 1 then -1 else 1)
private def unaryX : UnaryMatrix := basisMap flipBit (fun _ => 1)

private theorem unaryT_fourth : unaryT ^ 4 = unaryZ := by
  rw [unaryT_diagonal, Matrix.diagonal_pow, unaryZ]
  congr 1
  funext b
  fin_cases b <;> simp [phaseBit, tPhase_fourth]

private theorem hadamard_conjugates_Z : unaryH * (unaryZ * unaryH) = unaryX := by
  ext y x
  fin_cases y <;> fin_cases x <;>
    simp [unaryH, unaryZ, unaryX, basisMap, Matrix.mul_apply, Fin.sum_univ_two, flipBit] <;>
    ring_nf <;> norm_num [invSqrtTwo_sq]

def xWord {n : ℕ} (i : Fin n) : Circuit standardLibrary n :=
  [hadamardApplication i] ++ (List.replicate 4 (tApplication i) ++ [hadamardApplication i])

theorem evaluate_xWord {n : ℕ} (i : Fin n) :
    evaluate (xWord i) = basisMap (flipWire i) (fun _ => 1) := by
  classical
  simp only [xWord, evaluate_append, evaluate_singleton, evaluate_replicate,
    hadamardApplication_matrix, tApplication_placedUnary]
  rw [mul_assoc, placedUnary_pow, unaryT_fourth, placedUnary_mul, placedUnary_mul,
    hadamard_conjugates_Z]
  ext y x
  have hflip : y = flipWire i x ↔
      AgreeOff (wirePlacement i) y x ∧ y i = flipBit (x i) := by
    constructor
    · rintro rfl
      refine ⟨?_, by simp [flipWire]⟩
      intro k hk
      have hne : k ≠ i := fun h => hk ((wirePlacement_range i k).mpr h)
      simp [flipWire, hne]
    · rintro ⟨hoff, hi⟩
      funext k
      by_cases hk : k = i
      · subst k
        simpa [flipWire] using hi
      rw [show flipWire i x k = x k by simp [flipWire, hk]]
      exact hoff k (fun h => hk ((wirePlacement_range i k).mp h))
  simp only [placedUnary_apply, unaryX, basisMap, hflip, ite_and]

private def controlBasis : Bits 3 ≃ (Bit × Bit) × Bit where
  toFun x := ((x 0, x 1), x 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

private abbrev controlIndex :=
  Matrix.reindexAlgEquiv ℂ ℂ controlBasis

private def controlBlock (F : Bit × Bit → UnaryMatrix) :
    Matrix ((Bit × Bit) × Bit) ((Bit × Bit) × Bit) ℂ :=
  fun y x => if y.1 = x.1 then F x.1 y.2 x.2 else 0

private theorem controlBlock_mul (F G : Bit × Bit → UnaryMatrix) :
    controlBlock F * controlBlock G = controlBlock (fun x => F x * G x) := by
  classical
  ext ⟨b, y⟩ ⟨a, x⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · by_cases h : b = a
    · subst b
      simp [controlBlock, Matrix.mul_apply]
    · simp [controlBlock, h]
  · intro z _ hz
    simp [controlBlock, hz]
  · simp

private theorem control_placedUnary (U : UnaryMatrix) :
    controlIndex (placedUnary 2 U) = controlBlock (fun _ => U) := by
  classical
  ext ⟨b,y⟩ ⟨a,x⟩
  have h : AgreeOff (wirePlacement (2 : Fin 3)) (controlBasis.symm (b,y))
      (controlBasis.symm (a,x)) ↔ b = a := by
    constructor
    · intro h
      exact Prod.ext (h 0 (fun hh => (by decide : (0 : Fin 3) ≠ 2)
        ((wirePlacement_range 2 0).mp hh))) (h 1 (fun hh => (by decide : (1 : Fin 3) ≠ 2)
        ((wirePlacement_range 2 1).mp hh)))
    · rintro rfl k hk
      have hn : k ≠ 2 := fun h => hk ((wirePlacement_range _ _).mpr h)
      fin_cases k <;> first | rfl | exact (hn rfl).elim
  change placedUnary 2 U (controlBasis.symm (b,y)) (controlBasis.symm (a,x)) = _
  rw [placedUnary_apply, h]
  have hy : controlBasis.symm (b,y) 2 = y := rfl
  have hx : controlBasis.symm (a,x) 2 = x := rfl
  simp only [hy, hx, controlBlock]

private def cczBlock (a : Bit × Bit) : UnaryMatrix :=
  if a.1 = 1 ∧ a.2 = 1 then unaryZ else 1

private theorem control_ccz : controlIndex (Matrix.diagonal cczSign) = controlBlock cczBlock := by
  classical
  ext ⟨b,y⟩ ⟨a,x⟩
  change Matrix.diagonal cczSign (controlBasis.symm (b,y)) (controlBasis.symm (a,x)) = _
  simp only [Matrix.diagonal_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq, ite_and, controlBlock]
  by_cases h : b = a
  · subst b
    by_cases hc : a.1 = 1 ∧ a.2 = 1 <;> by_cases hs : y = x <;>
      simp [cczBlock, unaryZ, Matrix.one_apply, cczSign, controlBasis,
        hc, hs, ← and_assoc]
  · simp [h]

def toffoliAction (x : Bits 3) : Bits 3 :=
  if x 0 = 1 ∧ x 1 = 1 then flipWire 2 x else x

private theorem control_toffoli :
    controlIndex (basisMap toffoliAction (fun _ => 1)) =
      controlBlock (fun a => if a.1 = 1 ∧ a.2 = 1 then unaryX else 1) := by
  classical
  ext ⟨b,y⟩ ⟨a,x⟩
  have hflip : flipWire 2 (controlBasis.symm (a,x)) = controlBasis.symm (a,flipBit x) := by
    funext k
    fin_cases k <;> simp [flipWire, controlBasis]
  change basisMap toffoliAction (fun _ => 1) (controlBasis.symm (b,y))
    (controlBasis.symm (a,x)) = _
  by_cases hc : a.1 = 1 ∧ a.2 = 1
  · change (if controlBasis.symm (b,y) =
      (if a.1 = 1 ∧ a.2 = 1 then flipWire 2 (controlBasis.symm (a,x))
        else controlBasis.symm (a,x)) then 1 else 0) = _
    simp only [ite_eq_left hc, hflip, Equiv.apply_eq_iff_eq, Prod.mk.injEq, ite_and]
    simp [controlBlock, hc, unaryX, basisMap]
  · change (if controlBasis.symm (b,y) =
      (if a.1 = 1 ∧ a.2 = 1 then flipWire 2 (controlBasis.symm (a,x))
        else controlBasis.symm (a,x)) then 1 else 0) = _
    simp only [ite_eq_right hc, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    change (if b = a ∧ y = x then (1 : ℂ) else 0) =
      (if b = a then (if a.1 = 1 ∧ a.2 = 1 then unaryX else 1) y x else 0)
    simp only [ite_eq_right hc, Matrix.one_apply, ite_and]

def toffoliWord : Circuit standardLibrary 3 :=
  [hadamardApplication 2] ++ (cczWord ++ [hadamardApplication 2])

theorem evaluate_toffoliWord : evaluate toffoliWord = basisMap toffoliAction (fun _ => 1) := by
  apply controlIndex.injective
  simp only [toffoliWord, evaluate_append, evaluate_singleton, evaluate_cczWord,
    hadamardApplication_matrix, map_mul, control_placedUnary, control_ccz,
    control_toffoli, controlBlock_mul]
  congr 1
  funext a
  by_cases h : a.1 = 1 ∧ a.2 = 1
  · simpa only [cczBlock, ite_eq_left h, mul_assoc] using hadamard_conjugates_Z
  · have hh : unaryH * unaryH = 1 := by
      simpa only [unaryH_adjoint] using unaryH_isUnitary.1
    simp [cczBlock, h, hh]

@[simp] theorem evaluate_toffoliWord_apply (y x : Bits 3) :
    evaluate toffoliWord y x = if y = toffoliAction x then 1 else 0 := by
  rw [evaluate_toffoliWord]
  rfl

def toffoliCode : Binary := PositiveNativeWordCodec.encodeCircuit toffoliWord

@[simp] theorem decode_toffoliCode :
    PositiveNativeWordCodec.decodeCircuit standardLibrary 3 toffoliCode = some toffoliWord :=
  PositiveNativeWordCodec.decode_encode_circuit _

def xCode : Binary := PositiveNativeWordCodec.encodeCircuit (xWord (0 : Fin 1))

@[simp] theorem decode_xCode :
    PositiveNativeWordCodec.decodeCircuit standardLibrary 1 xCode = some (xWord 0) :=
  PositiveNativeWordCodec.decode_encode_circuit _

end
end AdditiveDichotomyRebuild.StandardQuantumToffoli
