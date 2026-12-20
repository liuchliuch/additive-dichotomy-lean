import AdditiveDichotomyRebuild.FiniteUnarySymmetry
import AdditiveDichotomyRebuild.FiniteTowerPreparation
import AdditiveDichotomyRebuild.FiniteCharacterUnaryAdapter

/-!
# A constructed finite special-unitary lift of the actual unary symmetry group

The lift is the determinant-one preimage of the actual subgroup of PU(2).
Its kernel is the two literal scalar matrices I and -I. No chosen section is
assumed to be multiplicative, and no finite ordinary lift is an input.
-/

namespace AdditiveDichotomyRebuild.NativeFiniteUnaryLift

open GateSemantics UnarySymmetryGroups UnaryCharacterExactification
open NativeDeterminantNormalization FiniteUnarySymmetry
open ReplicaTensorEquations InvertibleUnarySolutions SingularUnarySolutions
open TensorFrameReflection TensorSquareReduction

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The actual special-unitary subgroup on the literal unary basis. -/
def specialUnitary : Subgroup U2 where
  carrier := {A | (matrix A).det = 1}
  one_mem' := by simp
  mul_mem' := by
    intro A B ha hb
    change (matrix A).det = 1 at ha
    change (matrix B).det = 1 at hb
    change (matrix (A * B)).det = 1
    rw [matrix_mul, Matrix.det_mul, ha, hb, one_mul]
  inv_mem' := by
    intro A ha
    change (matrix A).det = 1 at ha
    change (matrix A⁻¹).det = 1
    rw [matrix_inv, Matrix.det_conjTranspose, ha]
    simp

/-- A scalar correction produces a determinant-one representative of every
actual projective class. The root is used only for existence, not as a homomorphism. -/
theorem exists_specialUnitary_representative (A : U2) :
    ∃ B : U2, B ∈ specialUnitary ∧ projectivize B = projectivize A := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((matrix A).det⁻¹) (by norm_num : 0 < (2 : ℕ))
  have hn : ‖z‖ = 1 := by
    have he : ‖z‖ ^ 2 = (1 : ℝ) ^ 2 := by
      rw [← norm_pow, hz, norm_inv, unitary_det_norm (matrix_unitary A)]
      norm_num
    exact (pow_left_inj₀ (norm_nonneg z) zero_le_one (by decide : (2 : ℕ) ≠ 0)).mp he
  have hz0 : z ≠ 0 := by intro h; simp [h] at hn
  let B : U2 := ofFrame ⟨z • matrix A, unitary_smul_of_norm_one (matrix_unitary A) hn⟩
  refine ⟨B, ?_, ?_⟩
  · change (z • matrix A).det = 1
    rw [Matrix.det_smul]
    simpa only [Bit, Fintype.card_fin, hz] using inv_mul_cancel₀
      (unitary_det_ne_zero (matrix_unitary A))
  · exact ((projectivize_eq_iff A B).mpr ⟨z, hz0, rfl⟩).symm

/-- The full determinant-one preimage, rather than a set of incoherently
chosen representatives. It is a genuine subgroup of U(2). -/
def determinantLift (Q : Subgroup PU2) : Subgroup U2 :=
  specialUnitary ⊓ Q.comap projectivize

def liftProjection (Q : Subgroup PU2) : determinantLift Q →* Q where
  toFun A := ⟨projectivize A.val, A.property.2⟩
  map_one' := by apply Subtype.ext; exact map_one projectivize
  map_mul' A B := by apply Subtype.ext; exact map_mul projectivize A.val B.val

theorem liftProjection_surjective (Q : Subgroup PU2) :
    Function.Surjective (liftProjection Q) := by
  intro q
  obtain ⟨A, hA⟩ := QuotientGroup.mk'_surjective scalarUnitaries q.val
  obtain ⟨B, hB, he⟩ := exists_specialUnitary_representative A
  have hq : projectivize B = q.val := he.trans hA
  refine ⟨⟨B, hB, ?_⟩, ?_⟩
  · change projectivize B ∈ Q
    rw [hq]
    exact q.property
  · exact Subtype.ext hq

theorem determinantLift_projective_image (Q : Subgroup PU2) :
    (determinantLift Q).map projectivize = Q := by
  ext q
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact hA.2
  · intro hq
    obtain ⟨A, he⟩ := liftProjection_surjective Q ⟨q, hq⟩
    exact ⟨A.val, A.property, congrArg Subtype.val he⟩

def minusIdentity : U2 := scalarPhase (-1) (by norm_num)

@[simp] theorem matrix_minusIdentity : matrix minusIdentity = (-1 : ℂ) • (1 : UnaryMatrix) := rfl

theorem minusIdentity_ne_one : minusIdentity ≠ 1 := by
  intro h
  have he := congrArg (fun A : U2 => matrix A 0 0) h
  norm_num [matrix_minusIdentity] at he

@[simp] theorem projectivize_minusIdentity : projectivize minusIdentity = 1 :=
  (projectivize_eq_one_iff _).mpr ⟨-1, rfl⟩

theorem minusIdentity_mem (Q : Subgroup PU2) : minusIdentity ∈ determinantLift Q := by
  constructor
  · change (matrix minusIdentity).det = 1
    rw [matrix_minusIdentity, Matrix.det_smul, Matrix.det_one]
    norm_num [Bit]
  · change projectivize minusIdentity ∈ Q
    simp

def minusKernel (Q : Subgroup PU2) : (liftProjection Q).ker :=
  ⟨⟨minusIdentity, minusIdentity_mem Q⟩, by
    apply Subtype.ext
    exact projectivize_minusIdentity⟩

theorem minusKernel_ne_one (Q : Subgroup PU2) : minusKernel Q ≠ 1 := by
  intro h
  exact minusIdentity_ne_one (congrArg (fun a : (liftProjection Q).ker => a.val.val) h)

theorem kernel_eq_one_or_minus (Q : Subgroup PU2) (a : (liftProjection Q).ker) :
    a = 1 ∨ a = minusKernel Q := by
  have he : projectivize a.val.val = 1 := congrArg Subtype.val a.property
  obtain ⟨z, hz⟩ := (projectivize_eq_one_iff a.val.val).mp he
  have hd : (matrix a.val.val).det = 1 := a.val.property.1
  rw [hz, Matrix.det_smul, Matrix.det_one] at hd
  have hzsq : z ^ 2 = 1 := by simpa only [Bit, Fintype.card_fin, mul_one] using hd
  rcases sq_eq_one_iff.mp hzsq with h | h
  · left
    apply Subtype.ext
    apply Subtype.ext
    apply U2.ext
    simpa [h] using hz
  · right
    apply Subtype.ext
    apply Subtype.ext
    apply U2.ext
    simpa only [h, minusKernel, matrix_minusIdentity] using hz

def kernelBit (Q : Subgroup PU2) (a : (liftProjection Q).ker) : Bool :=
  if a = 1 then false else true

theorem kernelBit_injective (Q : Subgroup PU2) : Function.Injective (kernelBit Q) := by
  intro a b h
  rcases kernel_eq_one_or_minus Q a with rfl | rfl <;>
    rcases kernel_eq_one_or_minus Q b with rfl | rfl <;>
    simp_all [kernelBit, minusKernel_ne_one]

theorem kernelBit_surjective (Q : Subgroup PU2) : Function.Surjective (kernelBit Q) := by
  intro b
  cases b
  · exact ⟨1, by simp [kernelBit]⟩
  · exact ⟨minusKernel Q, by simp [kernelBit, minusKernel_ne_one]⟩

instance kernelFinite (Q : Subgroup PU2) : Finite (liftProjection Q).ker :=
  Finite.of_injective (kernelBit Q) (kernelBit_injective Q)

theorem kernel_card (Q : Subgroup PU2) : Nat.card (liftProjection Q).ker = 2 := by
  rw [Nat.card_congr (Equiv.ofBijective (kernelBit Q)
    ⟨kernelBit_injective Q, kernelBit_surjective Q⟩)]
  simp [Nat.card_eq_fintype_card]

theorem determinantLift_finite (Q : Subgroup PU2) [Finite Q] : Finite (determinantLift Q) := by
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Fintype (liftProjection Q).ker := Fintype.ofFinite _
  letI := Group.fintypeOfKerOfCodom (liftProjection Q)
  infer_instance

theorem determinantLift_card (Q : Subgroup PU2) :
    Nat.card (determinantLift Q) = 2 * Nat.card Q := by
  rw [(liftProjection Q).ker.card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
      (liftProjection Q) (liftProjection_surjective Q)).toEquiv,
    kernel_card, mul_comm]

/-- The finite lift used by the native unary bootstrap. -/
def lift (G : GateLibrary) : Subgroup U2 := determinantLift (H G)

theorem lift_projective_image (G : GateLibrary) : (lift G).map projectivize = H G :=
  determinantLift_projective_image (H G)

theorem residual_lift_finite {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) : Finite (lift G) := by
  letI : Finite (H G) := residual_H_finite hf hm
  exact determinantLift_finite (H G)

theorem lift_card (G : GateLibrary) : Nat.card (lift G) = 2 * Nat.card (H G) :=
  determinantLift_card (H G)

theorem lift_exactUnarySymmetry {G : GateLibrary} (hexact : HasExactUnaryCharacters G)
    (a : lift G) : ExactUnarySymmetry G (toFrame a.val) :=
  hexact _ ((projectivize_mem_H_iff G a.val).mp a.property.2)

theorem lift_native_commutes {G : GateLibrary} (hexact : HasExactUnaryCharacters G)
    (a : lift G) (g : Fin G.size) :
    G.matrix g * tensorPower (matrix a.val) (G.arity g) =
      tensorPower (matrix a.val) (G.arity g) * G.matrix g := by
  have he := lift_exactUnarySymmetry hexact a g
  have hh := congrArg (fun X => X * G.matrix g) he
  simpa only [NativeCharacter, conjugate, toFrame, one_smul, mul_assoc,
    (G.unitary g).1, mul_one] using hh

/-- Exactness gives ordinary commutation with every generated width-group
element, including arbitrary ordered placements and physical permutations. -/
theorem lift_width_commutes {G : GateLibrary} (hexact : HasExactUnaryCharacters G)
    (n : ℕ) (a : lift G) (u : ProjectiveTower.widthGroup G n) :
    (u.val : QubitMatrix n) * tensorPower (matrix a.val) n =
      tensorPower (matrix a.val) n * (u.val : QubitMatrix n) := by
  have hN := (exactUnarySymmetry_iff_native G (toFrame a.val)).mp
    (lift_exactUnarySymmetry hexact a)
  have h := (commutesWithReplicatedWidthGroup_iff G n 1 _).mp
    (nativeTensorEquations_commutes_all_widths hN n) u.val u.property
  rw [replicated_one_bridge, homogeneous_one_bridge,
    ← reindex_mul, ← reindex_mul] at h
  exact reindex_injective (siteOneEquiv n) (siteOneEquiv n) h

/-- Under exact characters this constructed lift covers the actual K. -/
theorem lift_projective_image_K {G : GateLibrary} (hexact : HasExactUnaryCharacters G) :
    (lift G).map projectivize = K G := by
  rw [lift_projective_image]
  apply le_antisymm
  · intro q hq
    obtain ⟨A, hA, rfl⟩ := hq
    exact (projectivize_mem_K_iff G A).mpr (hexact _ hA)
  · exact K_le_H G

/-- Preparation does not change the actual subgroup used by this lift. -/
theorem lift_preparedLibrary (G : GateLibrary) :
    lift (FiniteTowerPreparation.preparedLibrary G) = lift G := by
  unfold lift
  rw [FiniteTowerPreparation.H_preparedLibrary]

/-- The original residual hypotheses construct a finite ordinary lift of
the exact unary group of the prepared library, without a caller-supplied lift. -/
theorem prepared_lift_projective_image (G : GateLibrary) :
    (lift G).map projectivize = K (FiniteTowerPreparation.preparedLibrary G) := by
  rw [← lift_preparedLibrary G]
  exact lift_projective_image_K (FiniteTowerPreparation.preparedLibrary_hasExactUnaryCharacters G)

/-- The same original H-lift commutes with every width of the prepared tower. -/
theorem prepared_lift_width_commutes (G : GateLibrary) (n : ℕ) (a : lift G)
    (u : ProjectiveTower.widthGroup (FiniteTowerPreparation.preparedLibrary G) n) :
    (u.val : QubitMatrix n) * tensorPower (matrix a.val) n =
      tensorPower (matrix a.val) n * (u.val : QubitMatrix n) := by
  have ha : a.val ∈ lift (FiniteTowerPreparation.preparedLibrary G) := by
    rw [lift_preparedLibrary]
    exact a.property
  exact lift_width_commutes
    (FiniteTowerPreparation.preparedLibrary_hasExactUnaryCharacters G) n ⟨a.val, ha⟩ u

/-- For a projectively finite tower with exact unary characters and no
common monomial frame, the finite lift constructed from the library
gives the character formula at every width and the exponential error
bound at widths allowed for the representation. -/
theorem source_character_multiplicity_for_constructed_lift
    (G : GateLibrary) (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (FiniteCharacterUnaryAdapter.pullbackLift (lift G)) V) :
    letI : Finite (lift G) := residual_lift_finite hf hm
    letI : Fintype (lift G) := Fintype.ofFinite (lift G)
    (∀ n : ℕ, FiniteCharacterAsymptotics.characterAverage τ n =
      (Module.finrank ℂ (FiniteCharacterMultiplicity.multiplicitySpace τ n) : ℂ)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 ∧
      0 ≤ FiniteCharacterAsymptotics.remainderConstant τ ∧
      ∀ n : ℕ, FiniteCharacterAsymptotics.AllowedAt τ n →
        ‖(Module.finrank ℂ (FiniteCharacterMultiplicity.multiplicitySpace τ n) : ℂ) -
          ((Module.finrank ℂ V : ℂ) / Nat.card (K G)) * 2 ^ n‖ ≤
          FiniteCharacterAsymptotics.remainderConstant τ * ρ ^ n := by
  letI : Finite (lift G) := residual_lift_finite hf hm
  letI : Fintype (lift G) := Fintype.ofFinite (lift G)
  exact FiniteCharacterUnaryAdapter.source_character_multiplicity_for_K
    G (lift G) (lift_projective_image_K hexact) τ

end
end AdditiveDichotomyRebuild.NativeFiniteUnaryLift
