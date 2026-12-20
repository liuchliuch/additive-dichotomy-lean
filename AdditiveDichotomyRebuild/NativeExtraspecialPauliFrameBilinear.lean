import AdditiveDichotomyRebuild.FiniteBinarySymplecticBasis
import AdditiveDichotomyRebuild.NativeSymplecticPauliNormalization

/-! The actual binary commutator pairing gives a nondegenerate alternating
F₂ form. Both its vector-space structure and its symplectic basis are derived. -/
namespace AdditiveDichotomyRebuild.NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialOperatorBasis NativeSymplecticPauliNormalization
  FiniteBinarySymplecticBasis GateSemantics Module
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

instance binaryLabelModule [Fact (∀ p : P, p * p = 1)] : Module F₂ (Additive P) :=
  AddCommGroup.zmodModule (fun p => by
    rw [two_nsmul]
    change p.toMul * p.toMul = 1
    exact (Fact.out : ∀ p : P, p * p = 1) _)

def sign (a : F₂) : ℂ := if a = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]

theorem sign_injective : Function.Injective sign := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [sign] <;> norm_num at h

theorem sign_add (a b : F₂) : sign (a + b) = sign a * sign b := by
  fin_cases a <;> fin_cases b <;> norm_num [sign, show (2 : F₂) = 0 by decide]
  all_goals decide

theorem scalarHom_injective : Function.Injective (scalarHom (ι := ι)) := by
  intro c d h
  apply Units.ext
  obtain ⟨i⟩ := ‹Nonempty ι›
  have he := congrArg (fun U : MatUnit ι => (U : Mat ι) i i) h
  simpa only [scalarHom_val, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using he

variable (s : System P ι)

theorem pairing_self (p : P) : s.pairing p p = 1 := by
  have h := s.conjugation p p
  simp only [mul_inv_cancel_right] at h
  have hs : scalarHom (s.pairing p p) = (1 : MatUnit ι) := by
    apply mul_right_cancel (b := s.representative p)
    simpa only [one_mul] using h.symm
  apply scalarHom_injective (ι := ι)
  simpa only [map_one] using hs

def binaryValue (p q : P) : F₂ := if s.pairing p q = 1 then 0 else 1

variable [Fact (∀ p : P, p * p = 1)]

omit [Nonempty ι] in
theorem sign_binaryValue (p q : P) : sign (binaryValue s p q) = (s.pairing p q : ℂ) := by
  have hs : (s.pairing p q : ℂ) * (s.pairing p q : ℂ) = 1 := by
    exact congrArg (fun z : ℂˣ => (z : ℂ)) (pairing_square s Fact.out p q)
  by_cases h : s.pairing p q = 1
  · simp [binaryValue, h]
  · have hn : (s.pairing p q : ℂ) ≠ 1 := fun he => h (Units.ext he)
    have he := (mul_self_eq_one_iff.mp hs).resolve_left hn
    simp [binaryValue, h, he]

omit [Nonempty ι] in
theorem binaryValue_mul_left (p q r : P) :
    binaryValue s (p * q) r = binaryValue s p r + binaryValue s q r := by
  apply sign_injective
  simp only [sign_add, sign_binaryValue, map_mul, MonoidHom.mul_apply, Units.val_mul]

omit [Nonempty ι] in
theorem binaryValue_mul_right (p q r : P) :
    binaryValue s p (q * r) = binaryValue s p q + binaryValue s p r := by
  apply sign_injective
  simp only [sign_add, sign_binaryValue, map_mul, Units.val_mul]

def rightAddHom (p : P) : Additive P →+ F₂ where
  toFun q := binaryValue s p q.toMul
  map_zero' := by simp [binaryValue]
  map_add' q r := binaryValue_mul_right s p _ _

def formAddHom : Additive P →+ (Additive P →ₗ[F₂] F₂) where
  toFun p := (rightAddHom s p.toMul).toZModLinearMap 2
  map_zero' := by ext q; simp [rightAddHom, binaryValue]
  map_add' p q := by ext r; exact binaryValue_mul_left s _ _ _

def form : LinearMap.BilinForm F₂ (Additive P) := (formAddHom s).toZModLinearMap 2

omit [Nonempty ι] in
@[simp] theorem form_apply (p q : Additive P) :
    form s p q = binaryValue s p.toMul q.toMul := rfl

theorem form_alternating : (form s).IsAlt := by
  intro p
  simp [binaryValue, pairing_self]

theorem form_nondegenerate : (form s).Nondegenerate := by
  have hl (p : Additive P) (hp : ∀ q, form s p q = 0) : p = 0 := by
    have he : s.pairing p.toMul = 1 := by
      ext q
      have h := congrArg sign (hp (Additive.ofMul q))
      change sign (binaryValue s p.toMul q) = sign 0 at h
      simpa only [form_apply, sign_binaryValue, sign_zero, MonoidHom.one_apply,
        Units.val_one] using h
    have h := s.pairing_injective (he.trans (map_one s.pairing).symm)
    exact h
  constructor
  · exact hl
  · intro q hq
    apply hl q
    intro p
    rw [FiniteBinarySymplecticBasis.symmetric_of_alternating (form s) (form_alternating s)]
    exact hq p

/-- The actual Hilbert dimension fixes the number of internally chosen pairs. -/
theorem physical_symplectic_basis {n : ℕ} (s : System P (Bits n)) :
    ∃ b : Basis (Fin n ⊕ Fin n) F₂ (Additive P),
      (∀ i j, (s.pairing (b (Sum.inl i)).toMul (b (Sum.inl j)).toMul : ℂ) = 1) ∧
      (∀ i j, (s.pairing (b (Sum.inr i)).toMul (b (Sum.inr j)).toMul : ℂ) = 1) ∧
      (∀ i j, (s.pairing (b (Sum.inl i)).toMul (b (Sum.inr j)).toMul : ℂ) =
        if i = j then -1 else 1) ∧
      (∀ i j, (s.pairing (b (Sum.inr i)).toMul (b (Sum.inl j)).toMul : ℂ) =
        if i = j then -1 else 1) := by
  obtain ⟨k, b, hk, hee, hff, hef, hfe⟩ :=
    symplectic_basis_exists (form s) (form_alternating s) (form_nondegenerate s)
  have hc : Fintype.card P = 2 ^ (2 * k) := by
    have h := Module.card_eq_pow_finrank (K := F₂) (V := Additive P)
    simpa only [Fintype.card_additive, ZMod.card, hk] using h
  have hp : 2 ^ (2 * k) = 2 ^ (2 * n) := by
    rw [← hc, s.cardinality]
    simp [Bits, Bit, ← pow_mul, Nat.mul_comm]
  have hkn : k = n := by
    have h := Nat.pow_right_injective (by decide : 2 ≤ 2) hp
    omega
  subst k
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro i j
    have h := congrArg sign (hee i j)
    simpa only [form_apply, sign_binaryValue, sign_zero] using h
  · intro i j
    have h := congrArg sign (hff i j)
    simpa only [form_apply, sign_binaryValue, sign_zero] using h
  · intro i j
    have h := congrArg sign (hef i j)
    simpa only [form_apply, sign_binaryValue, apply_ite, sign_one, sign_zero] using h
  · intro i j
    have h := congrArg sign (hfe i j)
    simpa only [form_apply, sign_binaryValue, apply_ite, sign_one, sign_zero] using h

end
end AdditiveDichotomyRebuild.NativeExtraspecialPauliFrameBilinear
