import AdditiveDichotomyRebuild.NativeHeisenbergUnitaryEquivalence
import AdditiveDichotomyRebuild.PauliSamplingCoordinates

/-! # An actual unitary standard frame for canonical binary Heisenberg relations

The input consists of actual unitary matrices and their canonical binary
Heisenberg multiplication equations. No matrix basis, frame, irreducibility,
or equivalence to the standard representation is supplied. Nondegeneracy,
full operator bases, and the implementing unitary are derived.
-/

namespace AdditiveDichotomyRebuild.NativeCanonicalPauliFrame

open GateSemantics PauliNormalForm NativeExtraspecialOperatorBasis
  NativeHeisenbergUnitaryEquivalence
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

@[ext] structure BinaryMask (n : ℕ) where
  bits : Bits n
  deriving Fintype, DecidableEq

instance (n : ℕ) : CommGroup (BinaryMask n) where
  mul a b := ⟨xorBits a.bits b.bits⟩
  one := ⟨zeroBits n⟩
  inv a := a
  mul_assoc a b c := BinaryMask.ext (xorBits_assoc a.bits b.bits c.bits)
  one_mul a := BinaryMask.ext (xorBits_zero_left a.bits)
  mul_one a := BinaryMask.ext (xorBits_zero_right a.bits)
  inv_mul_cancel a := BinaryMask.ext (xorBits_self a.bits)
  mul_comm a b := BinaryMask.ext (xorBits_comm a.bits b.bits)

@[simp] theorem mask_mul_bits {n : ℕ} (a b : BinaryMask n) :
    (a * b).bits = xorBits a.bits b.bits := rfl
@[simp] theorem mask_one_bits (n : ℕ) : (1 : BinaryMask n).bits = zeroBits n := rfl

abbrev BinaryLabel (n : ℕ) := BinaryMask n × BinaryMask n

def maskEquiv (n : ℕ) : BinaryMask n ≃ Bits n where
  toFun := BinaryMask.bits
  invFun := BinaryMask.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem mask_card (n : ℕ) : Fintype.card (BinaryMask n) = Fintype.card (Bits n) :=
  Fintype.card_congr (maskEquiv n)

def characterUnit {n : ℕ} (b a : Bits n) : ℂˣ :=
  Units.mk0 (character b a) (character_ne_zero b a)

@[simp] theorem characterUnit_val {n : ℕ} (b a : Bits n) :
    (characterUnit b a : ℂ) = character b a := rfl

def pairingValue {n : ℕ} (p g : BinaryLabel n) : ℂˣ :=
  characterUnit p.2.bits g.1.bits * characterUnit g.2.bits p.1.bits

def commutatorPairing (n : ℕ) : BinaryLabel n →* (BinaryLabel n →* ℂˣ) where
  toFun p := {
    toFun := pairingValue p
    map_one' := by apply Units.ext; simp [pairingValue]
    map_mul' g h := by
      apply Units.ext
      simp only [pairingValue, Units.val_mul, characterUnit_val, Prod.snd_mul,
        Prod.fst_mul, mask_mul_bits, character_xor_left, character_xor_right]
      ring }
  map_one' := by ext g; simp [pairingValue]
  map_mul' p q := by
    ext g
    change (pairingValue (p * q) g : ℂ) = (pairingValue p g : ℂ) * (pairingValue q g : ℂ)
    simp only [pairingValue, Units.val_mul, characterUnit_val, Prod.snd_mul,
      Prod.fst_mul, mask_mul_bits, character_xor_left, character_xor_right]
    ring

@[simp] theorem commutatorPairing_apply {n : ℕ} (p g : BinaryLabel n) :
    commutatorPairing n p g = pairingValue p g := rfl

theorem character_separates_masks {n : ℕ} {a b : Bits n}
    (h : ∀ x : Bits n, character x a = character x b) : a = b := by
  funext i
  have hi := h (basisBits i)
  rw [character_basis_left, character_basis_left] at hi
  rcases bit_eq_zero_or_one (a i) with ha | ha <;>
    rcases bit_eq_zero_or_one (b i) with hb | hb <;> simp_all <;> norm_num at hi

theorem commutatorPairing_injective (n : ℕ) : Function.Injective (commutatorPairing n) := by
  intro p q hpq
  apply Prod.ext
  · apply BinaryMask.ext
    apply character_separates_masks
    intro x
    have h := congrArg (fun f : BinaryLabel n →* ℂˣ =>
      (f (1, ⟨x⟩) : ℂ)) hpq
    simpa [pairingValue] using h
  · apply BinaryMask.ext
    apply character_separates_masks
    intro x
    have h := congrArg (fun f : BinaryLabel n →* ℂˣ =>
      (f (⟨x⟩, 1) : ℂ)) hpq
    simpa [pairingValue, character_comm] using h

/-- Literal normalized Heisenberg multiplication, with the canonical XZ
ordering and the correct binary sign. It is a matrix equation, not an
abstract equivalence-to-Paulis certificate. -/
def CanonicalProducts {n : ℕ} (R : BinaryLabel n → (QubitMatrix n)ˣ) : Prop :=
  ∀ p q, R p * R q =
    scalarHom (characterUnit p.2.bits q.1.bits) * R (p * q)

theorem canonical_conjugation {n : ℕ} (R : BinaryLabel n → (QubitMatrix n)ˣ)
    (hR : CanonicalProducts R) (g p : BinaryLabel n) :
    R g * R p * (R g)⁻¹ = scalarHom (commutatorPairing n p g) * R p := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  have hphase : pairingValue p g * characterUnit p.2.bits g.1.bits =
      characterUnit g.2.bits p.1.bits := by
    apply Units.ext
    simp only [pairingValue, Units.val_mul, characterUnit_val]
    calc
      _ = (character p.2.bits g.1.bits * character p.2.bits g.1.bits) *
          character g.2.bits p.1.bits := by ring
      _ = _ := by rw [character_mul_self, one_mul]
  calc
    R g * R p = scalarHom (characterUnit g.2.bits p.1.bits) * R (g * p) := hR g p
    _ = scalarHom (pairingValue p g * characterUnit p.2.bits g.1.bits) * R (p * g) := by
      rw [hphase, mul_comm p g]
    _ = scalarHom (pairingValue p g) * (scalarHom (characterUnit p.2.bits g.1.bits) * R (p * g)) := by
      rw [map_mul, mul_assoc]
    _ = (scalarHom (commutatorPairing n p g) * R p) * R g := by
      rw [← hR p g, mul_assoc]
      rfl

/-- Derive the operator-basis hypotheses from the canonical actual relations. -/
def canonicalSystem {n : ℕ} (R : BinaryLabel n → (QubitMatrix n)ˣ)
    (hU : ∀ p, FiniteFormExtension.IsUnitaryMatrix (R p : QubitMatrix n))
    (hR : CanonicalProducts R) : System (BinaryLabel n) (Bits n) where
  representative := R
  unitary := hU
  pairing := commutatorPairing n
  pairing_injective := commutatorPairing_injective n
  conjugation := canonical_conjugation R hR
  cardinality := by rw [Fintype.card_prod, mask_card, pow_two]

/-- The standard physical representative is the existing normal-form matrix. -/
def standardRepresentative {n : ℕ} (p : BinaryLabel n) : (QubitMatrix n)ˣ :=
  normalUnit 1 (by norm_num) p.1.bits p.2.bits

@[simp] theorem standardRepresentative_val {n : ℕ} (p : BinaryLabel n) :
    (standardRepresentative p : QubitMatrix n) = normalMatrix 1 p.1.bits p.2.bits := rfl

theorem standard_products (n : ℕ) : CanonicalProducts (standardRepresentative (n := n)) := by
  intro p q
  apply Units.ext
  change normalMatrix 1 p.1.bits p.2.bits * normalMatrix 1 q.1.bits q.2.bits =
    (character p.2.bits q.1.bits) • (1 : QubitMatrix n) *
      normalMatrix 1 (xorBits p.1.bits q.1.bits) (xorBits p.2.bits q.2.bits)
  simp only [normalMatrix_mul, smul_mul_assoc, one_mul,
    PauliSamplingCoordinates.normalMatrix_smul, mul_one]

theorem standard_unitary (n : ℕ) (p : BinaryLabel n) :
    FiniteFormExtension.IsUnitaryMatrix (standardRepresentative p : QubitMatrix n) := by
  rw [standardRepresentative_val, PauliSamplingCoordinates.normalMatrix_eq_scalar_pauli]
  apply FiniteFormExtension.phase_unitary
  · have h := congrArg norm (PauliSamplingCoordinates.pauliPhase_fourth
      (PauliSamplingCoordinates.maskLabel p.1.bits p.2.bits))
    simp only [norm_pow, norm_one] at h
    have hn : ‖PauliSamplingCoordinates.pauliPhase
        (PauliSamplingCoordinates.maskLabel p.1.bits p.2.bits)‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (4 : ℕ) ≠ 0)).mp h
    simp [hn]
  · constructor <;> simp

def standardSystem (n : ℕ) : System (BinaryLabel n) (Bits n) :=
  canonicalSystem standardRepresentative (standard_unitary n) (standard_products n)

/-- The global physical unitary is a conclusion. Canonical relations and
the actual Hilbert dimension suffice; a common eigenbasis is not an input. -/
theorem canonical_standard_frame {n : ℕ} (R : BinaryLabel n → (QubitMatrix n)ˣ)
    (hU : ∀ p, FiniteFormExtension.IsUnitaryMatrix (R p : QubitMatrix n))
    (hR : CanonicalProducts R) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∀ a b : Bits n,
      (R (⟨a⟩, ⟨b⟩) : QubitMatrix n) =
        W.val * normalMatrix 1 a b * W.val.conjTranspose := by
  have hp : SameProducts (standardSystem n) (canonicalSystem R hU hR) := by
    intro p q
    refine ⟨character p.2.bits q.1.bits, ?_, ?_⟩
    · have h := congrArg (fun U : (QubitMatrix n)ˣ => (U : QubitMatrix n))
        (standard_products n p q)
      simpa only [standardSystem, canonicalSystem, Units.val_mul, scalarHom_val, characterUnit_val,
        smul_mul_assoc, one_mul] using h
    · have h := congrArg (fun U : (QubitMatrix n)ˣ => (U : QubitMatrix n)) (hR p q)
      simpa only [standardSystem, canonicalSystem, Units.val_mul, scalarHom_val, characterUnit_val,
        smul_mul_assoc, one_mul] using h
  obtain ⟨W, hW⟩ := exists_unitary_conjugation (standardSystem n) (canonicalSystem R hU hR) hp
  exact ⟨W, fun a b => hW (⟨a⟩, ⟨b⟩)⟩

/-- In particular the same internally constructed W simultaneously sends
all standard physical X_i and Z_i to the given canonical generators. -/
theorem canonical_XZ_frame {n : ℕ} (R : BinaryLabel n → (QubitMatrix n)ˣ)
    (hU : ∀ p, FiniteFormExtension.IsUnitaryMatrix (R p : QubitMatrix n))
    (hR : CanonicalProducts R) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∀ i : Fin n,
      (R (⟨basisBits i⟩, 1) : QubitMatrix n) = W.val * xPauli i * W.val.conjTranspose ∧
      (R (1, ⟨basisBits i⟩) : QubitMatrix n) = W.val * zPauli i * W.val.conjTranspose := by
  obtain ⟨W, hW⟩ := canonical_standard_frame R hU hR
  refine ⟨W, fun i => ⟨?_, ?_⟩⟩
  · change (R (⟨basisBits i⟩, ⟨zeroBits n⟩) : QubitMatrix n) = _
    simpa only [normalMatrix_xPauli] using hW (basisBits i) (zeroBits n)
  · change (R (⟨zeroBits n⟩, ⟨basisBits i⟩) : QubitMatrix n) = _
    simpa only [normalMatrix_zPauli] using hW (zeroBits n) (basisBits i)

end
end AdditiveDichotomyRebuild.NativeCanonicalPauliFrame
