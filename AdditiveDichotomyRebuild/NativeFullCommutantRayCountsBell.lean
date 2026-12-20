import AdditiveDichotomyRebuild.NativeFullCommutantRayCountsBellForms

/-! Exact counting of ordered native Bell cross-rays. -/

namespace AdditiveDichotomyRebuild.NativeFullCommutantRayCounts

open GateSemantics ReplicaTensorEquations TwoReplicaUnitaryRigidity QubitLegFlattenings
open SingularTensorCover SingularTensorProjectors FiniteSingularTensorCover
open NativeBellCharacterBridge BellFormTransport UnarySymmetryGroups
open UnaryCharacterExactification NativeHRepresentativeCover TensorSolutionFlows
open Matrix
open scoped Matrix BigOperators

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-- A literal representative of the form obtained by the projective unary action. -/
def indexedBellForm {G : GateLibrary} (hHK : H G = K G) (B : NativeBellForm G)
    (q : H G) : NativeBellForm G :=
  exactMulNativeForm (toFrame (representative G q))
    ((projectivize_mem_K_iff G (representative G q)).mp (by
      rw [projectivize_representative, ← hHK]
      exact q.property)) B

theorem nativeBellForm_eq_smul_indexed {G : GateLibrary} (hHK : H G = K G)
    (B C : NativeBellForm G) :
    ∃ (q : H G) (c : ℂ), c ≠ 0 ∧ C.frame.matrix = c • (indexedBellForm hHK B q).frame.matrix := by
  let q : H G := ⟨projectivize (ofFrame (ratioFrame C B)), ratio_mem_H C B⟩
  obtain ⟨c, hc, he⟩ := frame_eq_smul_H_representative (ratioFrame C B) q rfl
  refine ⟨q, c, hc, ?_⟩
  have h := congrArg (fun M : UnaryMatrix => M * B.frame.matrix) he
  change (C.frame.matrix * B.frame.matrix.conjTranspose) * B.frame.matrix =
    (c • matrix (representative G q)) * B.frame.matrix at h
  rw [mul_assoc, B.frame.unitary.1, mul_one, smul_mul_assoc] at h
  exact h

private theorem bellCross_smul_factors (a b : ℂ) (A B : UnaryMatrix) :
    bellCross (a • A) (b • B) = (a * star b) • bellCross A B := by
  ext i j
  simp only [bellCross, Matrix.smul_apply, smul_eq_mul, star_mul']
  ring

private theorem bellCross_left_factor {A B C D : UnaryMatrix} {c : ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (h : bellCross A B = c • bellCross C D) :
    ∃ a : ℂ, a ≠ 0 ∧ A = a • C := by
  have hb : ∃ i j, B i j ≠ 0 := by
    by_contra! h
    exact hB (Matrix.ext h)
  obtain ⟨i,j,hij⟩ := hb
  have hstar := star_ne_zero.mpr hij
  have hAC : A = (c * star (D i j) / star (B i j)) • C := by
    ext k l
    have he := congrArg (fun M : TwoReplicaUnitaryRigidity.PairMatrix => M (k,l) (i,j)) h
    change A k l * star (B i j) = c * (C k l * star (D i j)) at he
    change A k l = (c * star (D i j) / star (B i j)) * C k l
    apply mul_right_cancel₀ hstar
    rw [he]
    field_simp
  refine ⟨c * star (D i j) / star (B i j), ?_, hAC⟩
  intro hz
  rw [hz, zero_smul] at hAC
  exact hA hAC

private theorem bellCross_right_factor {A B C D : UnaryMatrix} {c : ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (h : bellCross A B = c • bellCross C D) :
    ∃ b : ℂ, b ≠ 0 ∧ B = b • D := by
  have had := congrArg Matrix.conjTranspose h
  simp only [bellCross_adjoint, Matrix.conjTranspose_smul] at had
  exact bellCross_left_factor hB hA had

private theorem unary_ne_zero_of_unitary {A : UnaryMatrix} (h : IsUnitary A) : A ≠ 0 := by
  intro ha
  have hh := h.1
  rw [ha, conjTranspose_zero, zero_mul] at hh
  exact zero_ne_one hh

private theorem indexedForm_smul_eq_implies_eq {G : GateLibrary} {hHK : H G = K G}
    {B : NativeBellForm G} {p q : H G}
    (h : ∃ c : ℂ, c ≠ 0 ∧ (indexedBellForm hHK B p).frame.matrix =
      c • (indexedBellForm hHK B q).frame.matrix) : p = q := by
  obtain ⟨c,hc,he⟩ := h
  change matrix (representative G p) * B.frame.matrix =
    c • (matrix (representative G q) * B.frame.matrix) at he
  have hr := congrArg (fun X : UnaryMatrix => X * B.frame.matrix.conjTranspose) he
  simp only [smul_mul_assoc, mul_assoc, B.frame.unitary.2, mul_one] at hr
  have hn := (projectivize_eq_iff (representative G q) (representative G p)).mpr ⟨c,hc,hr⟩
  rw [projectivize_representative, projectivize_representative] at hn
  exact Subtype.ext hn.symm

/-- Relative to any base form, the projective unary action is free and transitive. -/
theorem existsUnique_indexedBellForm {G : GateLibrary} (hHK : H G = K G)
    (B C : NativeBellForm G) :
    ∃! q : H G, ∃ c : ℂ, c ≠ 0 ∧ C.frame.matrix = c • (indexedBellForm hHK B q).frame.matrix := by
  obtain ⟨q,c,hc,he⟩ := nativeBellForm_eq_smul_indexed hHK B C
  refine ⟨q, ⟨c,hc,he⟩, ?_⟩
  rintro r ⟨d,hd,hd'⟩
  apply indexedForm_smul_eq_implies_eq
  refine ⟨d⁻¹ * c, mul_ne_zero (inv_ne_zero hd) hc, ?_⟩
  calc
    (indexedBellForm hHK B r).frame.matrix = d⁻¹ • C.frame.matrix := by
      rw [hd', smul_smul, inv_mul_cancel₀ hd, one_smul]
    _ = _ := by rw [he, smul_smul]

/-- The native Bell crosspoint is a scaled literal outer product. -/
theorem native_encoded_bellCross {G : GateLibrary} (hexact : TensorSquareReduction.HasExactUnaryCharacters G)
    (B C : NativeBellForm G) :
    NativeTensorEquations G 2 (encodePairMatrix (bellCross B.frame.matrix C.frame.matrix)) := by
  let c := BellPauliVectorization.rootTwo⁻¹ * star BellPauliVectorization.rootTwo⁻¹
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero BellPauliVectorization.rootTwo_ne_zero)
    (star_ne_zero.mpr (inv_ne_zero BellPauliVectorization.rootTwo_ne_zero))
  have he : localBellCrosspoint B C =
      c • encodePairMatrix (bellCross B.frame.matrix C.frame.matrix) := by
    ext y x
    simp only [localBellCrosspoint, formVector, BellPauliVectorization.vec, Pi.smul_apply, smul_eq_mul,
      star_mul', Matrix.smul_apply, c, encodePairMatrix]
    change (BellPauliVectorization.rootTwo⁻¹ * B.frame.matrix (y 0) (y 1)) *
      (star BellPauliVectorization.rootTwo⁻¹ * star (C.frame.matrix (x 0) (x 1))) =
      (BellPauliVectorization.rootTwo⁻¹ * star BellPauliVectorization.rootTwo⁻¹) *
        (B.frame.matrix (y 0) (y 1) * star (C.frame.matrix (x 0) (x 1)))
    ring
  have h := localBellCrosspoint_nativeEquations hexact B C
  rw [he] at h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using nativeTensorEquations_smul h c⁻¹

/-- The ordered pair of projective unary symmetries indexing a Bell
crosspoint is uniquely determined by its native matrix ray. -/
def indexedBellRay {G : GateLibrary} (hHK : H G = K G) (B : NativeBellForm G)
    (qr : H G × H G) : Submodule ℂ (LocalMatrix 2) :=
  matrixRay (encodePairMatrix
    (bellCross (indexedBellForm hHK B qr.1).frame.matrix (indexedBellForm hHK B qr.2).frame.matrix))

theorem indexedBellRay_injective {G : GateLibrary} (hHK : H G = K G) (B : NativeBellForm G) :
    Function.Injective (indexedBellRay hHK B) := by
  intro p q h
  obtain ⟨u,hu⟩ := Submodule.span_singleton_eq_span_singleton.mp h.symm
  let A := indexedBellForm hHK B p.1
  let C := indexedBellForm hHK B q.1
  let D := indexedBellForm hHK B p.2
  let E := indexedBellForm hHK B q.2
  have he : bellCross A.frame.matrix D.frame.matrix =
      (u : ℂ) • bellCross C.frame.matrix E.frame.matrix := by
    apply encodePairMatrix_injective
    exact hu.symm
  have ha := unary_ne_zero_of_unitary A.frame.unitary
  have hd := unary_ne_zero_of_unitary D.frame.unitary
  exact Prod.ext (indexedForm_smul_eq_implies_eq (bellCross_left_factor ha hd he))
    (indexedForm_smul_eq_implies_eq (bellCross_right_factor ha hd he))

theorem range_indexedBellRay {G : GateLibrary} (hHK : H G = K G) (B : NativeBellForm G) :
    Set.range (indexedBellRay hHK B) = bellNativeRays G := by
  ext L
  constructor
  · rintro ⟨⟨p,q⟩,rfl⟩
    let C := indexedBellForm hHK B p
    let D := indexedBellForm hHK B q
    exact ⟨bellCross C.frame.matrix D.frame.matrix,
      ⟨1, one_ne_zero, _, _, C.frame.unitary, D.frame.unitary, (one_smul ℂ _).symm⟩,
      native_encoded_bellCross (exactCharacters_of_K_eq_H hHK.symm) C D, rfl⟩
  · intro h
    obtain ⟨p,rfl⟩ := (range_bellParameterRay G).symm ▸ h
    let C := nativeFormOfCrossLeft ⟨p.val.1,p.property.1⟩ ⟨p.val.2,p.property.2.1⟩
      (bellRepresentative_native G p)
    let D := nativeFormOfCrossRight ⟨p.val.1,p.property.1⟩ ⟨p.val.2,p.property.2.1⟩
      (bellRepresentative_native G p)
    obtain ⟨q,a,ha,heC⟩ := nativeBellForm_eq_smul_indexed hHK B C
    obtain ⟨r,b,hb,heD⟩ := nativeBellForm_eq_smul_indexed hHK B D
    refine ⟨(q,r), ?_⟩
    change matrixRay (encodePairMatrix (bellCross (indexedBellForm hHK B q).frame.matrix
      (indexedBellForm hHK B r).frame.matrix)) =
      matrixRay (encodePairMatrix (bellCross C.frame.matrix D.frame.matrix))
    rw [heC, heD, bellCross_smul_factors, encodePairMatrix_smul,
      matrixRay_smul (mul_ne_zero ha (star_ne_zero.mpr hb))]

/-- The singular regular stratum is empty or has exactly (q^2) points. -/
theorem bellNativeRays_card_eq {G : GateLibrary} (hHK : H G = K G)
    (h : (bellNativeRays G).Nonempty) :
    Nat.card (bellNativeRays G) = Nat.card (K G) ^ 2 := by
  obtain ⟨B⟩ := nativeForm_nonempty_of_bellNativeRays_nonempty h
  rw [← range_indexedBellRay hHK B,
    ← Nat.card_congr (Equiv.ofInjective _ (indexedBellRay_injective hHK B)),
    Nat.card_prod, ← hHK, pow_two]

theorem invertibleNativeRays_disjoint_bellNativeRays (G : GateLibrary) :
    Disjoint (invertibleNativeRays G) (bellNativeRays G) := by
  apply Set.disjoint_left.mpr
  intro L hI hB
  obtain ⟨A,hA,_,rfl⟩ := hI
  obtain ⟨P,hP,_,hRay⟩ := hB
  obtain ⟨u, hu⟩ := Submodule.span_singleton_eq_span_singleton.mp hRay
  have hEq : encodePairMatrix P = (u : ℂ) • A := hu.symm
  have h4 : Matrix.rank A = 4 := by
    simpa [GateSemantics.Bits, GateSemantics.Bit] using Matrix.rank_of_isUnit A hA
  have h1 : Matrix.rank (encodePairMatrix P) = 1 :=
    (rank_encodePairMatrix P).trans (bellToBell_rank_one hP)
  rw [hEq, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero u.ne_zero),
    h4] at h1
  omega

/-- The actual regular rays form the disjoint union of the counted strata. -/
theorem regularNativeRays_card_eq_sum {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hHK : H G = K G) :
    Nat.card (regularNativeRays G) = 2 * Nat.card (K G) ^ 2 + Nat.card (bellNativeRays G) := by
  have h := Set.ncard_union_eq (invertibleNativeRays_disjoint_bellNativeRays G)
    (residual_invertibleNativeRays_finite hf hp hm) (residual_bellNativeRays_finite hf hp hm)
  change Nat.card (regularNativeRays G) =
    Nat.card (invertibleNativeRays G) + Nat.card (bellNativeRays G) at h
  rw [invertibleNativeRays_card_eq hf hp hm hHK] at h
  exact h

theorem regularNativeRays_card_cases {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hHK : H G = K G) :
    ((bellNativeRays G).Nonempty ∧ Nat.card (regularNativeRays G) = 3 * Nat.card (K G) ^ 2) ∨
      (bellNativeRays G = ∅ ∧ Nat.card (regularNativeRays G) = 2 * Nat.card (K G) ^ 2) := by
  by_cases h : (bellNativeRays G).Nonempty
  · left
    refine ⟨h, ?_⟩
    rw [regularNativeRays_card_eq_sum hf hp hm hHK, bellNativeRays_card_eq hHK h]
    ring
  · right
    have hzero := Set.not_nonempty_iff_eq_empty.mp h
    refine ⟨hzero, ?_⟩
    rw [regularNativeRays_card_eq_sum hf hp hm hHK, hzero]
    simp

end

end AdditiveDichotomyRebuild.NativeFullCommutantRayCounts
