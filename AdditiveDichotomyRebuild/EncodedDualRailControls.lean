import AdditiveDichotomyRebuild.EncodedInvariantCore
import AdditiveDichotomyRebuild.DualRailEncodedControls
import AdditiveDichotomyRebuild.NativeCleanBlockPlacement

/-!
# Six physical rails for the three-rebit Lie certificate

The computational code has physical rails (0,1,2,3,4,5), with logical
rail pair i at (i,i+3). Exact final-generator invariance includes every
off-code row. Hopping is the only primitive physical control needed.
-/
namespace AdditiveDichotomyRebuild.EncodedNativeLieControls
open GateSemantics PauliSamplingCoordinates DualRailHopping DualRailEncodedControls
  EncodedInvariantCore WeakCompressionBounds
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048

/-- One computational dual-rail code column, not an arbitrary ancilla state. -/
def localCode : Bit ↪ Bits 2 := ⟨code, code_injective⟩

theorem local_hopping : Represents localCode hopping ((-2 : ℂ) • pauliY) := by
  apply (represents_iff _ _ _).mpr
  exact ⟨hopping_on_code, fun y hy x => hopping_no_leakage y x hy⟩

theorem local_firstZ : Represents localCode (pair pauliZ 1) pauliZ := by
  apply (represents_iff _ _ _).mpr
  refine ⟨first_rail_Z_on_code, ?_⟩
  intro y hy x
  have h : y ≠ code x := by intro he; exact hy ⟨x, he.symm⟩
  have hz (a b : Bit) (hab : a ≠ b) : pauliZ a b = 0 := by
    fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
  have hd : y 0 ≠ code x 0 ∨ y 1 ≠ code x 1 := by
    by_contra hh
    push_neg at hh
    apply h
    funext i
    fin_cases i
    · exact hh.1
    · exact hh.2
  change pair pauliZ 1 y (code x) = 0
  rcases hd with h0 | h1
  · simp [pair, tensor, Fin.prod_univ_succ, hz _ _ h0]
  · simp [pair, tensor, Fin.prod_univ_succ, Matrix.one_apply, h1]

/-- Three independently encoded computational bits. -/
def pairCode : Bits 3 ↪ (Fin 3 → Bits 2) where
  toFun x i := code (x i)
  inj' := by
    intro x y h
    funext i
    exact code_injective (congrFun h i)

/-- All six physical wires, with the first rails before the second rails. -/
def railCoordinates : Bits 6 ≃ (Fin 3 → Bits 2) where
  toFun y i b := if b = 0 then y (Fin.castAdd 3 i) else y (Fin.natAdd 3 i)
  invFun y := Fin.append (fun i => y i 0) (fun i => y i 1)
  left_inv y := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · change Fin.append (fun i => y (Fin.castAdd 3 i))
        (fun i => y (Fin.natAdd 3 i)) (Fin.castAdd 3 i) = _
      simp only [Fin.append_left] <;> rfl
    · change Fin.append (fun i => y (Fin.castAdd 3 i))
        (fun i => y (Fin.natAdd 3 i)) (Fin.natAdd 3 i) = _
      simp only [Fin.append_right] <;> rfl
  right_inv y := by
    funext i b
    fin_cases b
    · change Fin.append (fun i => y i 0) (fun i => y i 1) (Fin.castAdd 3 i) = _
      simp only [Fin.append_left] <;> rfl
    · change Fin.append (fun i => y i 0) (fun i => y i 1) (Fin.natAdd 3 i) = _
      simp only [Fin.append_right] <;> rfl

def sixRailCode : Bits 3 ↪ Bits 6 := pairCode.trans railCoordinates.symm.toEmbedding

def physicalTensor (P : Fin 3 → QubitMatrix 2) : QubitMatrix 6 :=
  fun y x => tensorMatrix P (railCoordinates y) (railCoordinates x)

theorem tensor_encoding : tensorMatrix (fun _ : Fin 3 => encodingMatrix localCode) =
    encodingMatrix pairCode := by
  ext y x
  by_cases h : pairCode x = y
  · have hi : ∀ i, code (x i) = y i := fun i => congrFun h i
    simp [tensorMatrix, encodingMatrix, localCode, hi, h]
  · have hi : ∃ i, code (x i) ≠ y i := by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hi
    simp only [encodingMatrix, h, ite_false]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [encodingMatrix, localCode, hi]

theorem tensor_represents (P : Fin 3 → QubitMatrix 2) (A : Fin 3 → UnaryMatrix)
    (h : ∀ i, Represents localCode (P i) (A i)) :
    Represents pairCode (tensorMatrix P) (tensor A) := by
  have he := tensorMatrix_intertwines P A (fun _ => encodingMatrix localCode) h
  rw [tensor_encoding] at he
  exact he

/-- Relabeling pair coordinates is exact on all physical rows. -/
theorem physicalTensor_represents (P : Fin 3 → QubitMatrix 2) (A : Fin 3 → UnaryMatrix)
    (h : ∀ i, Represents localCode (P i) (A i)) :
    Represents sixRailCode (physicalTensor P) (tensor A) := by
  obtain ⟨hon, hoff⟩ := (represents_iff _ _ _).mp (tensor_represents P A h)
  apply (represents_iff _ _ _).mpr
  constructor
  · intro y x
    simpa [physicalTensor, sixRailCode] using hon y x
  · intro y hy x
    have hout : railCoordinates y ∉ Set.range pairCode := by
      rintro ⟨z, hz⟩
      apply hy
      exact ⟨z, railCoordinates.injective (by simpa [sixRailCode] using hz)⟩
    simpa [physicalTensor, sixRailCode] using hoff (railCoordinates y) hout x

def railPair (i : Fin 3) : Placement 2 6 where
  toFun := ![Fin.castAdd 3 i, Fin.natAdd 3 i]
  inj' := by
    fin_cases i <;> decide

@[simp] theorem restrict_railPair (i : Fin 3) (x : Bits 6) :
    restrict (railPair i) x = railCoordinates x i := by
  funext b
  fin_cases b <;> rfl

/-- This identity is on the entire six-wire Hilbert space. -/
theorem place_railPair (i : Fin 3) (P : QubitMatrix 2) :
    place (railPair i) P = physicalTensor (fun j => if j = i then P else 1) := by
  ext y x
  simp only [place, restrict_railPair]
  fin_cases i <;>
    simp [AgreeOff, railPair, physicalTensor, tensorMatrix,
      railCoordinates, Fin.prod_univ_succ, Fin.forall_fin_succ,
      Matrix.one_apply, funext_iff] <;>
    split_ifs <;> simp_all

/-- The unary logical Y is obtained from D, not supplied as a new control. -/
def physicalY (i : Fin 3) : QubitMatrix 6 := (-1 / 2 : ℝ) • place (railPair i) hopping

def logicalY (i : Fin 3) : QubitMatrix 3 := tensor (fun j => if j = i then pauliY else 1)

theorem physicalY_represents (i : Fin 3) : Represents sixRailCode (physicalY i) (logicalY i) := by
  have h := physicalTensor_represents (fun j => if j = i then hopping else 1)
    (fun j => if j = i then (-2 : ℂ) • pauliY else 1) (by
      intro j
      by_cases hj : j = i
      · simpa [hj] using local_hopping
      · simpa [hj] using represents_one localCode)
  rw [← place_railPair] at h
  have hs := h.real_smul (-1 / 2)
  have hc : (-1 / 2 : ℝ) •
      tensor (fun j => if j = i then (-2 : ℂ) • pauliY else 1) = logicalY i := by
    ext y x
    fin_cases i <;> simp [logicalY, tensor, Fin.prod_univ_succ, Complex.real_smul] <;> ring
  rw [hc] at hs
  exact hs

/-- Ordered physical sites (target first rail, control first rail, target second rail). -/
def controlWires (c t : Fin 3) (hct : c ≠ t) : Placement 3 6 where
  toFun := ![Fin.castAdd 3 t, Fin.castAdd 3 c, Fin.natAdd 3 t]
  inj' := by
    fin_cases c <;> fin_cases t <;> first | contradiction | decide

/-- Exact whole-space tensor identification for the final hopping bracket. -/
theorem place_control_tensor (c t : Fin 3) (hct : c ≠ t) :
    place (controlWires c t hct) (triple 1 pauliZ 1 * D13) =
      physicalTensor (fun j => if j = t then hopping else if j = c then pair pauliZ 1 else 1) := by
  simp only [D13, mul_sub, triple_mul, one_mul, mul_one]
  fin_cases c <;> fin_cases t <;> try contradiction
  all_goals
    ext y x
    simp [place, AgreeOff, restrict, controlWires, physicalTensor, tensorMatrix,
      railCoordinates, hopping, pair, triple, tensor, Fin.prod_univ_succ,
      Fin.forall_fin_succ, Matrix.one_apply, funext_iff]
    split_ifs <;> simp_all <;> ring

/-- A logical ZY comes from two overlapping D controls; no unary Z simulator is assumed. -/
def physicalZY (c t : Fin 3) (hct : c ≠ t) : QubitMatrix 6 :=
  (-1 / 2 : ℝ) • place (controlWires c t hct) (triple 1 pauliZ 1 * D13)

def logicalZY (c t : Fin 3) : QubitMatrix 3 :=
  tensor (fun j => if j = t then pauliY else if j = c then pauliZ else 1)

theorem physicalZY_represents (c t : Fin 3) (hct : c ≠ t) :
    Represents sixRailCode (physicalZY c t hct) (logicalZY c t) := by
  have h := physicalTensor_represents
    (fun j => if j = t then hopping else if j = c then pair pauliZ 1 else 1)
    (fun j => if j = t then (-2 : ℂ) • pauliY else if j = c then pauliZ else 1) (by
      intro j
      by_cases ht : j = t
      · simpa [ht] using local_hopping
      · by_cases hc : j = c
        · simpa [ht, hc, hct] using local_firstZ
        · simpa [ht, hc] using represents_one localCode)
  rw [← place_control_tensor c t hct] at h
  have hs := h.real_smul (-1 / 2)
  have hc : (-1 / 2 : ℝ) • tensor
      (fun j => if j = t then (-2 : ℂ) • pauliY else if j = c then pauliZ else 1) =
      logicalZY c t := by
    ext y x
    fin_cases c <;> fin_cases t <;> try contradiction
    all_goals simp [logicalZY, tensor, Fin.prod_univ_succ, Complex.real_smul] <;> ring
  rw [hc] at hs
  exact hs

theorem Represents.hermitian_bracket {P Q : QubitMatrix 6} {A B : QubitMatrix 3}
    (hP : Represents sixRailCode P A) (hQ : Represents sixRailCode Q B) :
    Represents sixRailCode (bracket P Q) (bracket A B) :=
  ((hP.mul hQ).sub (hQ.mul hP)).smul Complex.I

/-- Ordered XY is derived by a second actual bracket. -/
def physicalXY (c t : Fin 3) (hct : c ≠ t) : QubitMatrix 6 :=
  (-1 / 2 : ℝ) • bracket (physicalY c) (physicalZY c t hct)

def logicalXY (c t : Fin 3) : QubitMatrix 3 :=
  tensor (fun j => if j = t then pauliY else if j = c then pauliX else 1)

theorem logical_Y_ZY_bracket (c t : Fin 3) (hct : c ≠ t) :
    bracket (logicalY c) (logicalZY c t) = (-2 : ℂ) • logicalXY c t := by
  simp only [bracket, logicalY, logicalZY, ← tensor_mul]
  fin_cases c <;> fin_cases t <;> try contradiction
  all_goals
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ext y x
    simp [tensor, logicalXY, Fin.prod_univ_succ, YZ, ZY, one_mul, mul_one]
    ring_nf
    simp

theorem physicalXY_represents (c t : Fin 3) (hct : c ≠ t) :
    Represents sixRailCode (physicalXY c t hct) (logicalXY c t) := by
  have h := (Represents.hermitian_bracket (physicalY_represents c)
    (physicalZY_represents c t hct)).real_smul (-1 / 2)
  rw [logical_Y_ZY_bracket c t hct] at h
  have he : (-1 / 2 : ℝ) • ((-2 : ℂ) • logicalXY c t) = logicalXY c t := by
    ext y x
    norm_num [Complex.real_smul] <;> ring
  rw [he] at h
  exact h


/-- The source uses Hermitian H; native Lie calculus uses the skew operator iH. -/
def skewOperator {n : ℕ} (H : QubitMatrix n) : Operator (Bits n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.I • H)

theorem skewOperator_add {n : ℕ} (H K : QubitMatrix n) :
    skewOperator (H + K) = skewOperator H + skewOperator K := by
  simp [skewOperator, smul_add]

theorem skewOperator_real_smul {n : ℕ} (r : ℝ) (H : QubitMatrix n) :
    skewOperator (r • H) = r • skewOperator H := by
  unfold skewOperator
  rw [smul_comm Complex.I r]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)).toAlgEquiv.toAlgHom.map_smul_of_tower r _

theorem skewOperator_bracket {n : ℕ} (H K : QubitMatrix n) :
    skewOperator (bracket H K) =
      GroupCommutatorBounds.bracket (skewOperator H) (skewOperator K) := by
  have hm : Complex.I • bracket H K =
      (Complex.I • H) * (Complex.I • K) - (Complex.I • K) * (Complex.I • H) := by
    simp [bracket, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
  unfold skewOperator
  rw [hm, map_sub, map_mul, map_mul]
  rfl

open NativePolynomialCleanControl NativeCleanBlockPlacement

variable {G : GateLibrary}

theorem native_physicalY (hD : PolynomialNativeCleanGenerator G (skewOperator hopping))
    (i : Fin 3) : PolynomialNativeCleanGenerator G (skewOperator (physicalY i)) := by
  have h := polynomial_native_place (railPair i) (Complex.I • hopping) hD
  rw [NativeInversePlacement.place_smul] at h
  rw [physicalY, skewOperator_real_smul]
  exact h.smul _

theorem place_hermitian_bracket {k n : ℕ} (p : Placement k n) (H K : QubitMatrix k) :
    place p (bracket H K) = bracket (place p H) (place p K) := by
  simp [bracket, NativeInversePlacement.place_smul, NativeInversePlacement.place_sub,
    place_mul]

theorem physicalZY_as_bracket (c t : Fin 3) (hct : c ≠ t) :
    physicalZY c t hct = (-1 / 4 : ℝ) •
      bracket (place (port12.trans (controlWires c t hct)) hopping)
        (place (port23.trans (controlWires c t hct)) hopping) := by
  rw [← NativeFreshAncillaComposition.place_trans,
    ← NativeFreshAncillaComposition.place_trans, ← place_hermitian_bracket,
    place12_hopping, place23_hopping, hopping_bracket,
    NativeInversePlacement.place_smul]
  ext y x
  norm_num [physicalZY, Complex.real_smul] <;> ring

theorem native_physicalZY (hD : PolynomialNativeCleanGenerator G (skewOperator hopping))
    (c t : Fin 3) (hct : c ≠ t) :
    PolynomialNativeCleanGenerator G (skewOperator (physicalZY c t hct)) := by
  have hL := polynomial_native_place (port12.trans (controlWires c t hct)) (Complex.I • hopping) hD
  have hR := polynomial_native_place (port23.trans (controlWires c t hct)) (Complex.I • hopping) hD
  rw [NativeInversePlacement.place_smul] at hL hR
  rw [physicalZY_as_bracket, skewOperator_real_smul, skewOperator_bracket]
  exact (hL.bracket hR).smul _

theorem native_physicalXY (hD : PolynomialNativeCleanGenerator G (skewOperator hopping))
    (c t : Fin 3) (hct : c ≠ t) :
    PolynomialNativeCleanGenerator G (skewOperator (physicalXY c t hct)) := by
  rw [physicalXY, skewOperator_real_smul, skewOperator_bracket]
  exact ((native_physicalY hD c).bracket (native_physicalZY hD c t hct)).smul _

end
end AdditiveDichotomyRebuild.EncodedNativeLieControls
