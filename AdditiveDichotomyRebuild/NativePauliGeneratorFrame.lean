import AdditiveDichotomyRebuild.NativePauliGeneratorFrameMasks

/-! # The physical Pauli frame from actual anticommuting involution generators

Only the 2n unitary generator matrices and their literal square, same-family
commutation and cross-family anticommutation equations are inputs. Both full
binary-mask representations and the implementing unitary are conclusions.
-/
namespace AdditiveDichotomyRebuild.NativePauliGeneratorFrame
open GateSemantics PauliNormalForm NativeCanonicalPauliFrame
  NativeExtraspecialOperatorBasis NativeHeisenbergGeneratorFrame
  NativePauliGeneratorFrameMasks
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

def characterHom (b : Bits n) : BinaryMask n →* ℂˣ where
  toFun a := characterUnit b a.bits
  map_one' := by apply Units.ext; simp
  map_mul' a c := by apply Units.ext; simp [character_xor_right]

def conjugated (U : (QubitMatrix n)ˣ) (f : BinaryMask n →* (QubitMatrix n)ˣ) :
    BinaryMask n →* (QubitMatrix n)ˣ where
  toFun a := U * f a * U⁻¹
  map_one' := by simp
  map_mul' a b := by simp [map_mul, mul_assoc]

def scalarTwist (c : BinaryMask n →* ℂˣ)
    (f : BinaryMask n →* (QubitMatrix n)ˣ) : BinaryMask n →* (QubitMatrix n)ˣ where
  toFun a := scalarHom (c a) * f a
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul, map_mul, map_mul]
    have hc : f a * scalarHom (c b) = scalarHom (c b) * f a :=
      (FormConventionBridge.scalarMatrixUnit_commute _ _).symm
    simp only [mul_assoc]
    rw [← mul_assoc (f a), hc]
    simp only [mul_assoc]

theorem sign_commutation_symm (U V : (QubitMatrix n)ˣ) (a b : Bits n)
    (h : U * V = scalarHom (characterUnit a b) * V * U) :
    V * U = scalarHom (characterUnit a b) * U * V := by
  have hc : scalarHom (ι := Bits n) (characterUnit a b) *
      scalarHom (characterUnit a b) = 1 := by
    rw [← map_mul]
    have he : characterUnit a b * characterUnit a b = 1 := by
      apply Units.ext; simp
    rw [he, map_one]
  calc
    V * U = (scalarHom (characterUnit a b) * scalarHom (characterUnit a b)) * (V * U) := by rw [hc, one_mul]
    _ = scalarHom (characterUnit a b) * (scalarHom (characterUnit a b) * V * U) := by simp only [mul_assoc]
    _ = scalarHom (characterUnit a b) * U * V := by rw [← h, mul_assoc]

/-- The individual generator cross relations force all string cross relations. -/
theorem all_cross_of_generator_cross
    (X Z : BinaryMask n →* (QubitMatrix n)ˣ)
    (h : ∀ i j : Fin n, Z (generatorMask i) * X (generatorMask j) =
      scalarHom (characterUnit (basisBits i) (basisBits j)) *
        X (generatorMask j) * Z (generatorMask i)) :
    ∀ b a, Z b * X a = scalarHom (characterUnit b.bits a.bits) * X a * Z b := by
  have hz (i : Fin n) (a : BinaryMask n) :
      Z (generatorMask i) * X a =
        scalarHom (characterUnit (basisBits i) a.bits) * X a * Z (generatorMask i) := by
    have he : conjugated (Z (generatorMask i)) X =
        scalarTwist (characterHom (basisBits i)) X := by
      apply maskHom_ext
      intro j
      change Z (generatorMask i) * X (generatorMask j) * (Z (generatorMask i))⁻¹ =
        scalarHom (characterUnit (basisBits i) (basisBits j)) * X (generatorMask j)
      rw [h, mul_inv_cancel_right]
    have he' := congrArg (fun f : BinaryMask n →* (QubitMatrix n)ˣ => f a) he
    change Z (generatorMask i) * X a * (Z (generatorMask i))⁻¹ =
      scalarHom (characterUnit (basisBits i) a.bits) * X a at he'
    exact (mul_inv_eq_iff_eq_mul).mp he'
  intro b a
  have he : conjugated (X a) Z = scalarTwist (characterHom a.bits) Z := by
    apply maskHom_ext
    intro i
    change X a * Z (generatorMask i) * (X a)⁻¹ =
      scalarHom (characterUnit a.bits (basisBits i)) * Z (generatorMask i)
    have hi := sign_commutation_symm _ _ _ _ (hz i a)
    have hc : characterUnit (basisBits i) a.bits = characterUnit a.bits (basisBits i) := by
      apply Units.ext; exact character_comm _ _
    rw [hc] at hi
    rw [hi, mul_inv_cancel_right]
  have he' := congrArg (fun f : BinaryMask n →* (QubitMatrix n)ˣ => f b) he
  change X a * Z b * (X a)⁻¹ = scalarHom (characterUnit a.bits b.bits) * Z b at he'
  have hc : characterUnit a.bits b.bits = characterUnit b.bits a.bits := by
    apply Units.ext; exact character_comm _ _
  have hr := sign_commutation_symm _ _ _ _ ((mul_inv_eq_iff_eq_mul).mp he')
  simpa only [hc] using hr

/-- Standard physical Pauli generators follow from the literal canonical
relations of 2n actual unitary matrices. -/
theorem generators_standard_frame
    (X Z : Fin n → Matrix.unitaryGroup (Bits n) ℂ)
    (hXX : ∀ i, (X i).val * (X i).val = 1)
    (hZZ : ∀ i, (Z i).val * (Z i).val = 1)
    (hXcomm : ∀ i j, (X i).val * (X j).val = (X j).val * (X i).val)
    (hZcomm : ∀ i j, (Z i).val * (Z j).val = (Z j).val * (Z i).val)
    (hXZ : ∀ i j, (X i).val * (Z j).val =
      (if i = j then (-1 : ℂ) else 1) • ((Z j).val * (X i).val)) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∀ i : Fin n,
      (X i).val = W.val * xPauli i * W.val.conjTranspose ∧
      (Z i).val = W.val * zPauli i * W.val.conjTranspose := by
  have hx2 (i) : X i * X i = 1 := Subtype.ext (hXX i)
  have hz2 (i) : Z i * Z i = 1 := Subtype.ext (hZZ i)
  have hxc (i j) : Commute (X i) (X j) := Subtype.ext (hXcomm i j)
  have hzc (i j) : Commute (Z i) (Z j) := Subtype.ext (hZcomm i j)
  let XM := maskHom X hx2 hxc
  let ZM := maskHom Z hz2 hzc
  let XU := Unitary.toUnits.comp XM
  let ZU := Unitary.toUnits.comp ZM
  have hXU (i) : XU (generatorMask i) = Unitary.toUnits (X i) := by simp [XU, XM]
  have hZU (i) : ZU (generatorMask i) = Unitary.toUnits (Z i) := by simp [ZU, ZM]
  have hg : ∀ i j : Fin n, ZU (generatorMask i) * XU (generatorMask j) =
      scalarHom (characterUnit (basisBits i) (basisBits j)) *
        XU (generatorMask j) * ZU (generatorMask i) := by
    intro i j
    apply sign_commutation_symm
    rw [hXU, hZU]
    apply Units.ext
    change (X j).val * (Z i).val =
      (character (basisBits i) (basisBits j) • (1 : QubitMatrix n)) * (Z i).val * (X j).val
    have hc : character (basisBits i) (basisBits j) =
        if j = i then (-1 : ℂ) else 1 := by
      rw [character_basis_left]
      by_cases hij : j = i
      · subst j; simp [basisBits]
      · simp [basisBits, zeroBits, hij, Ne.symm hij]
    simpa only [hc, smul_mul_assoc, one_mul] using hXZ j i
  have hall := all_cross_of_generator_cross XU ZU hg
  let t : CanonicalXZ n := {
    X := XU
    Z := ZU
    unitary_X := fun a => (XM a).property
    unitary_Z := fun b => (ZM b).property
    cross := hall }
  obtain ⟨W, hW⟩ := standard_generator_frame t
  refine ⟨W, fun i => ?_⟩
  have hi := hW i
  change (XU (generatorMask i) : QubitMatrix n) = _ ∧
    (ZU (generatorMask i) : QubitMatrix n) = _ at hi
  simpa only [hXU, hZU, Unitary.val_toUnits_apply] using hi

end
end AdditiveDichotomyRebuild.NativePauliGeneratorFrame
