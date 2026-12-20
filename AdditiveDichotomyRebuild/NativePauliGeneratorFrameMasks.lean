import AdditiveDichotomyRebuild.NativeHeisenbergGeneratorFrame
import Mathlib.GroupTheory.NoncommPiCoprod

/-! Commuting actual involutions define the binary-mask group representation.
The representation and its universal property are constructed internally. -/
namespace AdditiveDichotomyRebuild.NativePauliGeneratorFrameMasks
open GateSemantics PauliNormalForm NativeCanonicalPauliFrame
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

abbrev BinaryBit := BinaryMask 1

def maskPi (n : ℕ) : BinaryMask n ≃* (Fin n → BinaryBit) where
  toFun a i := ⟨fun _ => a.bits i⟩
  invFun a := ⟨fun i => (a i).bits 0⟩
  left_inv a := by rfl
  right_inv a := by funext i; apply BinaryMask.ext; funext j; fin_cases j; rfl
  map_mul' a b := rfl

def generatorMask {n : ℕ} (i : Fin n) : BinaryMask n := ⟨basisBits i⟩
def bitGenerator : BinaryBit := ⟨fun _ => 1⟩

@[simp] theorem maskPi_generator {n : ℕ} (i : Fin n) :
    maskPi n (generatorMask i) = Pi.mulSingle i bitGenerator := by
  funext j
  apply BinaryMask.ext
  funext k
  by_cases h : j = i
  · subst j; simp [maskPi, generatorMask, basisBits, bitGenerator]
  · simp [maskPi, generatorMask, basisBits, zeroBits, h]

variable {H : Type*} [Group H]

def involutionHom (U : H) (hU : U * U = 1) : BinaryBit →* H where
  toFun b := if b.bits 0 = 0 then 1 else U
  map_one' := by simp [zeroBits]
  map_mul' a b := by
    rcases bit_eq_zero_or_one (a.bits 0) with ha | ha <;>
      rcases bit_eq_zero_or_one (b.bits 0) with hb | hb <;>
      simp [xorBits, xorBit, ha, hb, flipBit, hU]

@[simp] theorem involutionHom_generator (U : H) (hU : U * U = 1) :
    involutionHom U hU bitGenerator = U := by simp [involutionHom, bitGenerator]

variable {n : ℕ} (U : Fin n → H) (hU : ∀ i, U i * U i = 1)
  (hcomm : ∀ i j, Commute (U i) (U j))

include hcomm in
theorem involutionHom_pairwise :
    Pairwise (fun i j : Fin n => ∀ a b : BinaryBit,
      Commute (involutionHom (U i) (hU i) a) (involutionHom (U j) (hU j) b)) := by
  intro i j _ a b
  dsimp [involutionHom]
  split_ifs <;> simp [hcomm]

def maskHom : BinaryMask n →* H :=
  (MonoidHom.noncommPiCoprod (fun i => involutionHom (U i) (hU i))
    (involutionHom_pairwise U hU hcomm)).comp (maskPi n).toMonoidHom

@[simp] theorem maskHom_generator (i : Fin n) :
    maskHom U hU hcomm (generatorMask i) = U i := by
  simp [maskHom]

/-- The actual basis masks generate the entire binary-mask group. -/
theorem maskHom_ext {f g : BinaryMask n →* H}
    (h : ∀ i, f (generatorMask i) = g (generatorMask i)) : f = g := by
  have hp : f.comp (maskPi n).symm.toMonoidHom =
      g.comp (maskPi n).symm.toMonoidHom := by
    apply MonoidHom.pi_ext
    intro i b
    have hb : b = 1 ∨ b = bitGenerator := by
      rcases bit_eq_zero_or_one (b.bits 0) with hb | hb
      · left; apply BinaryMask.ext; funext k; fin_cases k; exact hb
      · right; apply BinaryMask.ext; funext k; fin_cases k; exact hb
    rcases hb with rfl | rfl
    · simp
    · have he : (maskPi n).symm (Pi.mulSingle i bitGenerator) = generatorMask i := by
        apply (maskPi n).injective
        simp
      simpa [he] using h i
  ext a
  have he := congrArg (fun F : (Fin n → BinaryBit) →* H => F (maskPi n a)) hp
  simpa using he

end
end AdditiveDichotomyRebuild.NativePauliGeneratorFrameMasks
