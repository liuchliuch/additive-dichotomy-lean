import AdditiveDichotomyRebuild.NativeCanonicalPauliFrame
import AdditiveDichotomyRebuild.NativeCanonicalWeilOrbitsMatrix
import AdditiveDichotomyRebuild.NativeCanonicalWeilTrace

/-! The elementary binary Pauli labels are identified with F₄ coordinates
wire by wire. Their projective pairing is the binary trace of the standard
Hermitian form. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics PauliNormalForm NativeCanonicalPauliFrame
open NativeCanonicalWeilTrace NativeCanonicalWeilOrbits Matrix
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {F : Type} [Field F] [CharP F 2] {n : ℕ}

def bitCoefficient (F : Type) [Field F] (a : Bit) : F :=
  if a = 0 then 0 else 1

omit [CharP F 2] in
@[simp] theorem bitCoefficient_zero : bitCoefficient F 0 = 0 := by simp [bitCoefficient]
omit [CharP F 2] in
@[simp] theorem bitCoefficient_one : bitCoefficient F 1 = 1 := by simp [bitCoefficient]

private theorem bitCoefficient_xor (a b : Bit) :
    bitCoefficient F (xorBit a b) = bitCoefficient F a + bitCoefficient F b := by
  fin_cases a <;> fin_cases b <;>
    simp [bitCoefficient,xorBit,GateSemantics.flipBit,CharTwo.two_eq_zero,one_add_one_eq_two]

def binaryFieldValue (w : F) (a b : Bit) : F :=
  bitCoefficient F a + bitCoefficient F b * w

theorem binaryFieldValue_injective (w : F) (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    Function.Injective (fun p : Bit × Bit => binaryFieldValue w p.1 p.2) := by
  have hws : 1+w ≠ 0 := by
    intro he
    have h : w = -1 := eq_neg_of_add_eq_zero_right he
    exact hw1 (by simpa only [CharTwo.neg_eq] using h)
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all [binaryFieldValue,bitCoefficient,eq_comm]

def binaryFieldLabelHom (w : F) (n : ℕ) : BinaryLabel n →* Labels F n where
  toFun p := Multiplicative.ofAdd (fun i => binaryFieldValue w (p.1.bits i) (p.2.bits i))
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    simp [binaryFieldValue,zeroBits]
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    funext i
    change binaryFieldValue w (xorBit (p.1.bits i) (q.1.bits i))
      (xorBit (p.2.bits i) (q.2.bits i)) =
        binaryFieldValue w (p.1.bits i) (p.2.bits i) +
          binaryFieldValue w (q.1.bits i) (q.2.bits i)
    simp only [binaryFieldValue,bitCoefficient_xor]
    ring

theorem binaryFieldLabelHom_injective (w : F) (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    Function.Injective (binaryFieldLabelHom w n) := by
  intro p q h
  have he (i : Fin n) : (p.1.bits i,p.2.bits i) = (q.1.bits i,q.2.bits i) :=
    binaryFieldValue_injective w hw0 hw1 (congrFun (congrArg Multiplicative.toAdd h) i)
  exact Prod.ext (BinaryMask.ext (funext fun i => congrArg Prod.fst (he i)))
    (BinaryMask.ext (funext fun i => congrArg Prod.snd (he i)))

def binaryFieldLabelEquiv [Finite F] (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) (n : ℕ) :
    BinaryLabel n ≃* Labels F n := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype (Labels F n) := Fintype.ofEquiv (Fin n → F) Multiplicative.ofAdd
  have hcard : Fintype.card F = 4 := Nat.card_eq_fintype_card.symm.trans hF
  have hbin : Fintype.card (BinaryLabel n) = Fintype.card (Labels F n) := by
    rw [Fintype.card_prod,mask_card,show Fintype.card (Labels F n) =
      Fintype.card (Fin n → F) from (Fintype.card_congr Multiplicative.ofAdd).symm]
    simp [Bits,Bit,hcard,← mul_pow]
  exact MulEquiv.ofBijective (binaryFieldLabelHom (w:F) n)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨binaryFieldLabelHom_injective (w:F) w.ne_zero (fun h => hw (Units.ext h)),hbin⟩)

private theorem fourField_unit_sq_add_eq_one [Finite F] (hF : Nat.card F = 4)
    (w : Fˣ) (hw : w ≠ 1) : (w : F)^2 + (w : F) = 1 := by
  have hd : Nat.card Fˣ = 3 := by rw [Nat.card_units,hF]
  have hc : w^3 = 1 := by rw [← hd,pow_card_eq_one']
  have hc' : (w : F)^3 = 1 := congrArg Units.val hc
  have hfactor : ((w : F)-1) * ((w : F)^2 + (w : F) + 1) = 0 := by
    calc
      _ = (w : F)^3-1 := by ring
      _ = 0 := sub_eq_zero.mpr hc'
  have hsum := (mul_eq_zero.mp hfactor).resolve_left
    (sub_ne_zero.mpr (show (w : F) ≠ 1 from fun h => hw (Units.ext h)))
  rw [← CharTwo.neg_eq (1 : F)] at hsum
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hsum)

theorem binaryFieldValue_mul_scalar [Finite F] (hF : Nat.card F = 4)
    (w : Fˣ) (hw : w ≠ 1) (a b : Bit) :
    (w : F) * binaryFieldValue (w : F) a b =
      binaryFieldValue (w : F) b (xorBit a b) := by
  have hs := fourField_unit_sq_add_eq_one hF w hw
  have hsq : (w : F)^2 = 1 + (w : F) := by
    calc
      _ = ((w : F)^2 + (w : F)) - (w : F) := by ring
      _ = _ := by rw [hs,sub_eq_add_neg,CharTwo.neg_eq]
  simp only [binaryFieldValue,bitCoefficient_xor]
  calc
    _ = bitCoefficient F a * w + bitCoefficient F b * (w : F)^2 := by ring
    _ = _ := by rw [hsq]; ring

private def fourTrace [Finite F] (hF : Nat.card F = 4) (x : F) : F :=
  x + (fourField hF).bar x

omit [CharP F 2] in
private theorem bar_bitCoefficient [Finite F] (hF : Nat.card F = 4) (a : Bit) :
    (fourField hF).bar (bitCoefficient F a) = bitCoefficient F a := by
  fin_cases a <;> simp [bitCoefficient]

private theorem fourTrace_binaryPair [Finite F] (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1)
    (a b c d : Bit) :
    fourTrace hF ((fourField hF).bar (binaryFieldValue (w : F) a b) * binaryFieldValue (w : F) c d) =
      bitCoefficient F b * bitCoefficient F c + bitCoefficient F d * bitCoefficient F a := by
  have hsum : (w : F) + (fourField hF).bar (w : F) = 1 := by
    rw [(fourField hF).bar_apply]
    change (w : F) + (w : F)^2 = 1
    rw [add_comm]
    exact fourField_unit_sq_add_eq_one hF w hw
  rw [fourTrace,map_mul,(fourField hF).bar_bar]
  simp only [binaryFieldValue,map_add,map_mul,bar_bitCoefficient hF a,bar_bitCoefficient hF b,
    bar_bitCoefficient hF c,bar_bitCoefficient hF d]
  calc
    _ = 2 * (bitCoefficient F a * bitCoefficient F c +
          bitCoefficient F b * bitCoefficient F d * ((w : F) * (fourField hF).bar (w:F))) +
        (bitCoefficient F b * bitCoefficient F c + bitCoefficient F d * bitCoefficient F a) *
          ((w:F) + (fourField hF).bar (w:F)) := by ring
    _ = _ := by simp [CharTwo.two_eq_zero,hsum]

private def fourTraceSign (x : F) : ℂ := by
  classical
  exact if x = 0 then 1 else -1

omit [CharP F 2] in
private theorem fourTraceSign_bitProduct (a b : Bit) :
    fourTraceSign (bitCoefficient F a * bitCoefficient F b) = bitSign a b := by
  fin_cases a <;> fin_cases b <;> simp [fourTraceSign,bitCoefficient,bitSign]

private theorem fourTraceSign_add {x y : F} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    fourTraceSign (x+y) = fourTraceSign x * fourTraceSign y := by
  have h : (1 : F) + 1 = 0 := one_add_one_eq_two.trans CharTwo.two_eq_zero
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp [fourTraceSign,h]

private theorem primeValues_add {x y : F} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    x+y=0 ∨ x+y=1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp [one_add_one_eq_two,CharTwo.two_eq_zero]

omit [CharP F 2] in
private theorem bitProduct_prime (a b : Bit) :
    bitCoefficient F a * bitCoefficient F b = 0 ∨ bitCoefficient F a * bitCoefficient F b = 1 := by
  fin_cases a <;> fin_cases b <;> simp [bitCoefficient]

private theorem fourTraceSign_sum {I : Type*} (S : Finset I) (v : I → F)
    (h : ∀ i ∈ S, v i = 0 ∨ v i = 1) :
    (∑ i ∈ S, v i = 0 ∨ ∑ i ∈ S, v i = 1) ∧
    fourTraceSign (∑ i ∈ S, v i) = ∏ i ∈ S, fourTraceSign (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fourTraceSign]
  | insert i S hi ih =>
    have hvi : v i = 0 ∨ v i = 1 := h i (Finset.mem_insert_self i S)
    obtain ⟨hp,hs⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact ⟨primeValues_add hvi hp, (fourTraceSign_add hvi hp).trans (congrArg (fourTraceSign (v i) * ·) hs)⟩

/-- Literal Pauli commutators equal the sign of the Hermitian trace in
the standard coordinate basis. -/
theorem binary_pauli_pairing_eq_hermitianTrace [Finite F] (hF : Nat.card F = 4)
    (w : Fˣ) (hw : w ≠ 1) (p q : BinaryLabel n) :
    (pairingValue p q : ℂ) = fourTraceSign (fourTrace hF
      (gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F)
        ((binaryFieldLabelEquiv hF w hw n p).toAdd)
        ((binaryFieldLabelEquiv hF w hw n q).toAdd))) := by
  let x := (binaryFieldLabelEquiv hF w hw n p).toAdd
  let y := (binaryFieldLabelEquiv hF w hw n q).toAdd
  let v (i : Fin n) := bitCoefficient F (p.2.bits i)*bitCoefficient F (q.1.bits i) +
    bitCoefficient F (q.2.bits i)*bitCoefficient F (p.1.bits i)
  have he (i : Fin n) : fourTrace hF ((fourField hF).bar (x i) * y i) = v i :=
    fourTrace_binaryPair hF w hw _ _ _ _
  have ht : fourTrace hF (gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F) x y) =
      ∑ i, v i := by
    rw [gramForm_apply,Matrix.one_mulVec]
    simp only [dotProduct,fourTrace,map_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => he i
  change (pairingValue p q : ℂ) = fourTraceSign (fourTrace hF
    (gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F) x y))
  rw [ht,(fourTraceSign_sum Finset.univ v (fun i _ => primeValues_add
    (bitProduct_prime _ _) (bitProduct_prime _ _))).2]
  simp only [pairingValue,Units.val_mul,characterUnit_val,character,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [show v i = _ from rfl,fourTraceSign_add (bitProduct_prime _ _) (bitProduct_prime _ _),
    fourTraceSign_bitProduct,fourTraceSign_bitProduct]

/-- The natural unitary action in orthonormal coordinates preserves exactly
the standard binary Pauli pairing. -/
theorem preserves_binary_pauli_pairing_of_preserves_hermitian [Finite F]
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1)
    (A : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (hA : ∀ x y, gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F) (A x) (A y) =
      gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F) x y) :
    let e := binaryFieldLabelEquiv hF w hw n
    let σ := MulAut.congr e.symm (linearLabelAction A)
    ∀ p q, pairingValue (σ p) (σ q) = pairingValue p q := by
  intro e σ p q
  have hσ (r : BinaryLabel n) : (e (σ r)).toAdd = A (e r).toAdd := by
    change (e (e.symm (linearLabelAction A (e r)))).toAdd = A (e r).toAdd
    rw [e.apply_symm_apply,linearLabelAction_toAdd]
  apply Units.ext
  rw [binary_pauli_pairing_eq_hermitianTrace hF w hw,binary_pauli_pairing_eq_hermitianTrace hF w hw]
  change fourTraceSign (fourTrace hF (gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F)
      (e (σ p)).toAdd (e (σ q)).toAdd)) = fourTraceSign (fourTrace hF
        (gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F) (e p).toAdd (e q).toAdd))
  rw [hσ,hσ,hA]

/-- Coordinatewise field involution on the actual additive natural
module. It acts on the binary labels through their literal coordinates. -/
def labelFieldInvolution [Finite F] (hF : Nat.card F = 4) (n : ℕ) : MulAut (Labels F n) where
  toFun x := Multiplicative.ofAdd (fun i => (fourField hF).bar (x.toAdd i))
  invFun x := Multiplicative.ofAdd (fun i => (fourField hF).bar (x.toAdd i))
  left_inv x := Multiplicative.toAdd.injective (funext (fun i => (fourField hF).bar_bar _))
  right_inv x := Multiplicative.toAdd.injective (funext (fun i => (fourField hF).bar_bar _))
  map_mul' x y := Multiplicative.toAdd.injective (funext (fun i => map_add (fourField hF).bar _ _))

abbrev binaryLabelFieldInvolution [Finite F] (hF : Nat.card F = 4)
    (w : Fˣ) (hw : w ≠ 1) (n : ℕ) : MulAut (BinaryLabel n) :=
  MulAut.congr (binaryFieldLabelEquiv hF w hw n).symm (labelFieldInvolution hF n)

theorem binaryLabelFieldInvolution_coordinate [Finite F] (hF : Nat.card F = 4)
    (w : Fˣ) (hw : w ≠ 1) (p : BinaryLabel n) (i : Fin n) :
    ((binaryFieldLabelEquiv hF w hw n) (binaryLabelFieldInvolution hF w hw n p)).toAdd i =
      (fourField hF).bar ((binaryFieldLabelEquiv hF w hw n p).toAdd i) := by
  let e := binaryFieldLabelEquiv hF w hw n
  change (e (e.symm (labelFieldInvolution hF n (e p)))).toAdd i = _
  rw [e.apply_symm_apply]
  rfl

theorem binaryLabelFieldInvolution_preserves_pairing [Finite F] (hF : Nat.card F = 4)
    (w : Fˣ) (hw : w ≠ 1) (p q : BinaryLabel n) :
    pairingValue (binaryLabelFieldInvolution hF w hw n p)
      (binaryLabelFieldInvolution hF w hw n q) = pairingValue p q := by
  let h := fourField hF
  let e := binaryFieldLabelEquiv hF w hw n
  let t := binaryLabelFieldInvolution hF w hw n
  let B := gramForm h (1 : Matrix (Fin n) (Fin n) F)
  have hB : B (e (t p)).toAdd (e (t q)).toAdd = h.bar (B (e p).toAdd (e q).toAdd) := by
    simp only [B,gramForm_apply,Matrix.one_mulVec,dotProduct,map_sum,map_mul,
      e,t,binaryLabelFieldInvolution_coordinate]
  apply Units.ext
  rw [binary_pauli_pairing_eq_hermitianTrace hF w hw,binary_pauli_pairing_eq_hermitianTrace hF w hw]
  change fourTraceSign (fourTrace hF (B (e (t p)).toAdd (e (t q)).toAdd)) =
    fourTraceSign (fourTrace hF (B (e p).toAdd (e q).toAdd))
  rw [hB]
  congr 1
  simp only [fourTrace,h,(fourField hF).bar_bar]
  rw [add_comm]

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
