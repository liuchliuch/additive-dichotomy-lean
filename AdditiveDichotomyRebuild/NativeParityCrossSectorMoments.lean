import AdditiveDichotomyRebuild.NativeParityCrossSource

/-! Exact first and second moments on each literal physical parity
sector of the original finite one-axis tower. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NumberConservingTower NativeParityTranspositionTrace
open NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis
open NativeBellCharacterBridge NativeBellMultiplicityAdapter NativeFiniteLiftSecondBulkSpan
open NativeFullCommutantNoRays NativeUnaryBootstrapAssembly NativeMultiplicityMoments
open NativeFiniteUnaryLift UnarySymmetryGroups UnaryCharacterExactification
open FiniteCharacterUnaryAdapter RestrictedBulkCommutant ActualUnaryBulkExclusion
open TensorFrameReflection TensorSquareReduction MultiplicitySliceCompression DesignCommutantGenerators
open FiniteMomentCommutant
open HomogeneousRayReflection Filter Representation
open OneSitePauliAlgebra (pauliZ)
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The original parity restriction takes its values in the actual
unitary group, using the adjoint of the original width matrices. -/
def paritySectorUnitary (G : GateLibrary) (n : ℕ) (e : Bit)
    (hP : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n)) :
    widthGroup G n →* Matrix.unitaryGroup (parityLabels n e) ℂ where
  toFun g := ⟨(parityWidthRepresentation G n e hP g).val, by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
    have he : ((parityWidthRepresentation G n e hP g).val).conjTranspose =
        (parityWidthRepresentation G n e hP g).inv := by
      change tensorZParityRestriction e g.val.val.conjTranspose = tensorZParityRestriction e g.val.inv
      exact congrArg (tensorZParityRestriction e)
        ((matrixUnit_inv_eq_conjTranspose g.val (widthGroup_isUnitary g.property)).symm)
    rw [he]
    exact (parityWidthRepresentation G n e hP g).val_inv⟩
  map_one' := Subtype.ext (congrArg Units.val (map_one (parityWidthRepresentation G n e hP)))
  map_mul' g h := Subtype.ext (congrArg Units.val (map_mul (parityWidthRepresentation G n e hP) g h))

/-- The actual full first commutant has only the two possible diagonal
axis powers in its spanning family. -/
theorem eventually_full_first_commutant_le_axis_span (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (hno : homogeneousRaySet G = ∅)
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame)) :
    ∀ᶠ n in atTop,
      compressedMatrixCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) 1 ≤
        Submodule.span ℂ ({1, tensorPower pauliZ n} : Set (QubitMatrix n)) := by
  filter_upwards [full_first_commutant_eq G hf hm hexact hno] with n hn
  have he : compressedMatrixCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) 1 =
      compressedMatrixRaySpan n 1 (fun a : characterLift G hf hm => normalizedUnaryRay a.val) := hn
  rw [he]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  simp only [one_mul,mul_one]
  rw [normalizedUnaryRay_matrixPower]
  apply Submodule.smul_mem
  let b := pullbackLiftEquiv (lift G) a
  change liftPower G n b ∈ _
  obtain ⟨c,d,hd⟩ := liftPower_mem_axis_span G hAxis n b
  rw [hd]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- The literal coordinate inclusion of a physical parity sector. -/
def parityCoordinateEmbedding (n : ℕ) (e : Bit) : parityLabels n e ↪ Bits n :=
  ⟨Subtype.val,Subtype.val_injective⟩

private theorem parityCoordinate_off {n : ℕ} {e : Bit} {y : Bits n}
    (hy : y ∉ Set.range (parityCoordinateEmbedding n e)) :
    weight y % 2 ≠ e.val := by
  intro he
  exact hy ⟨⟨y,he⟩,rfl⟩

private theorem parityCoordinateIntertwines (G : GateLibrary) (n : ℕ) (e : Bit)
    (hP : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n))
    (g : widthGroup G n) :
    (widthUnitaryRepresentation G n g).val * inclusionMatrix (parityCoordinateEmbedding n e) =
      inclusionMatrix (parityCoordinateEmbedding n e) * (paritySectorUnitary G n e hP g).val := by
  apply left_intertwines_inclusion
  intro y hy i
  exact hP g y i.val (fun he => parityCoordinate_off hy (he.trans i.property))

private theorem scalar_parity_sector_commutant (G : GateLibrary) {n : ℕ} (e : Bit)
    (hP : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n))
    (hspan : compressedMatrixCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) 1 ≤
      Submodule.span ℂ ({1, tensorPower pauliZ n} : Set (QubitMatrix n)))
    (T : Mat (parityLabels n e))
    (hT : ∀ g, Commute T (parityWidthRepresentation G n e hP g : Mat (parityLabels n e))) :
    ∃ c : ℂ, T = c • 1 := by
  let p := parityCoordinateEmbedding n e
  let A := fun g : widthGroup G n => (g.val.val : QubitMatrix n)
  apply scalar_commutant_of_block_compression p A _ _ _ T hT
  · intro g y hy i
    exact hP g y i.val (fun he => parityCoordinate_off hy (he.trans i.property))
  · intro g y hy i
    exact hP g i.val y (fun he => parityCoordinate_off hy (he.symm.trans i.property))
  · intro X hX
    let C : QubitMatrix n →ₗ[ℂ] Mat (parityLabels n e) :=
      { toFun := fun M => Matrix.submatrix M p p
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hle : Submodule.span ℂ ({1, tensorPower pauliZ n} : Set (QubitMatrix n)) ≤
        (ℂ ∙ (1 : Mat (parityLabels n e))).comap C := by
      apply Submodule.span_le.mpr
      intro M hM
      have haxis : ∃ c d : ℂ, M = c • 1 + d • tensorPower pauliZ n := by
        rcases Set.mem_insert_iff.mp hM with h | h
        · exact ⟨1,0,by simpa using h⟩
        · refine ⟨0,1,?_⟩
          simpa using Set.mem_singleton_iff.mp h
      obtain ⟨c,hc⟩ := scalar_axis_compression (Equiv.refl (parityLabels n e)) haxis
      exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
    have hX' : X ∈ compressedMatrixCommutant A 1 :=
      (mem_compressedMatrixCommutant A 1 X).2
        ⟨fun g => (hX g).eq.symm,one_mul _,mul_one _⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hle (hspan hX'))
    exact ⟨c,hc.symm⟩

/-- No model representation or assumed rank-one commutant is needed:
the original first commutant and the literal same-sector compression
give irreducibility of the original parity restriction. -/
theorem eventually_one_axis_sector_irreducible (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (hno : homogeneousRaySet G = ∅)
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame)) :
    ∀ᶠ n in atTop, ∀ [Fintype (widthGroup G n)] (e : Bit) [Nonempty (parityLabels n e)]
      (hP : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n)),
      IsIrreducible (MultiplicityBellForms.representation (paritySectorUnitary G n e hP)) := by
  filter_upwards [eventually_full_first_commutant_le_axis_span G hf hm hexact hno hAxis] with n hn
  intro _ e _ hP
  have he : MultiplicityBellForms.representation (paritySectorUnitary G n e hP) =
      FiniteMomentCommutant.matrixRepresentation (parityWidthRepresentation G n e hP) := by
    ext g x i
    rfl
  rw [he]
  apply SmallMomentIrreducibility.isIrreducible_of_finrank_commutant_eq_one
  exact finrank_matrix_commutant_eq_one_of_scalars (parityWidthRepresentation G n e hP)
    (scalar_parity_sector_commutant G e hP hn)

/-- The fourth moment and its normalized finite form image on each
original parity sector come from the original first and second commutants. -/
theorem eventually_one_axis_sector_moments_with_nativeBell (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅)
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame)) :
    ∀ᶠ n in atTop, ∀ [Fintype (widthGroup G n)] (e : Bit) [Nonempty (parityLabels n e)]
      (hP : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n)),
      3 ≤ Fintype.card (parityLabels n e) →
      let σ := paritySectorUnitary G n e hP
      (FiniteMoment.fourthMoment (fun g => (σ g).val) = 2 ∨
        (FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 ∧ NormalizedFiniteFormImage σ ∧
          Nonempty (NativeBellForm G))) := by
  filter_upwards [eventually_one_axis_sector_irreducible G hf hm hexact hno hAxis,
    eventually_full_pairCommutant_eq_lift_source G hf hp hm hexact hno] with n hirr hspan
  intro _ e _ hP hd
  let σ := paritySectorUnitary G n e hP
  let J := inclusionMatrix (parityCoordinateEmbedding n e)
  let : IsIrreducible (MultiplicityBellForms.representation σ) := hirr e hP
  have hscalar (a : lift G) : ∃ c : ℂ, compress J (liftPower G n a) = c • 1 := by
    rw [inclusionMatrix_compress]
    exact scalar_axis_compression (Equiv.refl (parityLabels n e)) (liftPower_mem_axis_span G hAxis n a)
  have hb : bulkBellVector (G := G) (1 : QubitMatrix n) =
      (fun B : NativeBellForm G => bellVector B n) := by
    funext B
    simp [bulkBellVector,Matrix.one_mulVec]
  have hspan' : pairCommutant (fun g => (widthUnitaryRepresentation G n g).val) ≤
      Submodule.span ℂ (Set.range (sourceGenerator (liftPower G n) (bulkBellVector (G := G) (1 : QubitMatrix n)))) := by
    rw [hb]
    exact hspan.le
  obtain ⟨ξ, hU | ⟨B,hB,hT,hunit,htype,_,hC⟩⟩ :=
    native_pairCommutant_eq_unitary_or_form G hexact n (widthUnitaryRepresentation G n)
      σ (1 : QubitMatrix n) (fun g => by simp) J (inclusionMatrix_isometry _)
      (parityCoordinateIntertwines G n e hP) (liftPower G n) hscalar hspan'
  · exact Or.inl (fourthMoment_of_unitarySpan σ (by omega) hU)
  · have hM := fourthMoment_of_formSpan σ hd _ hB hC
    obtain ⟨b, hb⟩ := hunit
    refine Or.inr ⟨hM, normalizedFiniteFormImage_of_tensor σ b ξ ?_ ?_ hM, ⟨B⟩⟩
    · rw [hb]
      exact hT
    · rw [hb]
      exact htype

/-- The original parity sector has its actual fourth moment and, in the
moment-three case, its finite faithful form model. -/
theorem eventually_one_axis_sector_moments (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅)
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame)) :
    ∀ᶠ n in atTop, ∀ [Fintype (widthGroup G n)] (e : Bit) [Nonempty (parityLabels n e)]
      (hP : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n)),
      3 ≤ Fintype.card (parityLabels n e) →
      let σ := paritySectorUnitary G n e hP
      (FiniteMoment.fourthMoment (fun g => (σ g).val) = 2 ∨
        (FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 ∧ NormalizedFiniteFormImage σ)) := by
  filter_upwards [eventually_one_axis_sector_moments_with_nativeBell G hf hp hm hexact hno hAxis] with n hn
  intro _ e _ hP hd
  exact (hn e hP hd).imp_right fun h => ⟨h.1,h.2.1⟩

private theorem parity_compressedBell_eq {G : GateLibrary} {n : ℕ}
    (e : Bit) (B : NativeBellForm G) :
    compressedBell (inclusionMatrix (parityCoordinateEmbedding n e)) (bellVector B n) =
      (BellPauliVectorization.rootTwo⁻¹ ^ n) •
        tensorZParityRestriction e (tensorPower B.frame.matrix n) := by
  ext i j
  rw [bellVector_eq]
  simp [compressedBell, Matrix.mulVec, dotProduct, pairInclusion,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, inclusionMatrix,
    parityCoordinateEmbedding, Fintype.sum_prod_type, apply_ite, ite_mul, vec,
    tensorZParityRestriction, Matrix.submatrix_apply]

private theorem parity_compressedBell_ne_zero (G : GateLibrary)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame))
    {n : ℕ} (hn : Even n) (e : Bit) [Nonempty (parityLabels n e)] (B : NativeBellForm G) :
    compressedBell (inclusionMatrix (parityCoordinateEmbedding n e)) (bellVector B n) ≠ 0 := by
  rw [parity_compressedBell_eq]
  intro hz
  have hs : BellPauliVectorization.rootTwo⁻¹ ^ n ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero BellPauliVectorization.rootTwo_ne_zero)
  have hB := (smul_eq_zero.mp hz).resolve_left hs
  let F := tensorPower B.frame.matrix n
  let p := parityCoordinateEmbedding n e
  let J := inclusionMatrix p
  have hinter : F * J = J * tensorZParityRestriction e F := by
    apply left_intertwines_inclusion
    intro y hy i
    have hh := native_bellVector_zero_on_cross_of_one_axis G hG hAxis B hn y i.val
      (fun he => parityCoordinate_off hy (he.trans i.property))
    rw [bellVector_eq] at hh
    exact (mul_eq_zero.mp hh).resolve_left hs
  have hzero : F * J = 0 := by rw [hinter,hB,Matrix.mul_zero]
  have hj := congrArg (fun M => F.conjTranspose * M) hzero
  change F.conjTranspose * (F * J) = F.conjTranspose * 0 at hj
  rw [← Matrix.mul_assoc,(tensorPower_isUnitary B.frame.unitary n).1,Matrix.one_mul,Matrix.mul_zero] at hj
  exact (one_ne_zero : (1 : Mat (parityLabels n e)) ≠ 0)
    (by rw [← inclusionMatrix_isometry p, show inclusionMatrix p = J from rfl, hj, Matrix.mul_zero])

private theorem three_le_fourthMoment_of_tensor
    {Γ ι : Type*} [Group Γ] [Fintype Γ] [Fintype ι] [DecidableEq ι]
    (σ : Γ →* Matrix.unitaryGroup ι ℂ) (ξ : Γ →* ℂˣ)
    (hd : 3 ≤ Fintype.card ι) {T : Mat ι}
    (hT : T ∈ MultiplicityBellForms.tensorSpace σ ξ) (hn : T ≠ 0) :
    3 ≤ FiniteMoment.fourthMoment (fun g => (σ g).val) := by
  have hL : formSpan (vec T) ≤ pairCommutant (fun g => (σ g).val) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact fun g => identity_commutes (σ g).val
    · exact fun g => flip_commutes (σ g).val
    · exact contraction_commutes_character σ ξ hT
  have hD := Submodule.finrank_mono hL
  rw [finrank_formSpan hd _ ((vec_eq_zero_iff T).not.mpr hn)] at hD
  have hm := fourthMoment_eq_finrank_pairCommutant (matrixUnits σ) (matrixUnits_isUnitary σ)
  change FiniteMoment.fourthMoment (fun g => (σ g).val) =
    (Module.finrank ℂ (pairCommutant (fun g => (σ g).val)) : ℝ) at hm
  rw [hm]
  exact_mod_cast hD

/-- On even widths the existence of a native Bell form determines both
literal parity moments at once. Each Bell tensor compresses nontrivially
to every parity sector, with its common original width character. -/
theorem eventually_one_axis_sector_moments_by_nativeBell (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame)) :
    ∀ᶠ n in atTop, Even n → ∀ [Fintype (widthGroup G n)] (e : Bit) [Nonempty (parityLabels n e)]
      (hP : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n)),
      3 ≤ Fintype.card (parityLabels n e) →
      let σ := paritySectorUnitary G n e hP
      ((¬ Nonempty (NativeBellForm G) → FiniteMoment.fourthMoment (fun g => (σ g).val) = 2) ∧
        (Nonempty (NativeBellForm G) → FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 ∧
          NormalizedFiniteFormImage σ)) := by
  filter_upwards [eventually_one_axis_sector_moments_with_nativeBell G hf hp hm hexact hno hAxis] with n hM
  intro hn _ e _ hP hd
  let σ := paritySectorUnitary G n e hP
  refine ⟨fun h => (hM e hP hd).resolve_right (fun h' => h h'.2.2), ?_⟩
  rintro ⟨B⟩
  obtain ⟨ξ,hξ⟩ := exists_common_widthCharacter hexact n
  let J := inclusionMatrix (parityCoordinateEmbedding n e)
  have hT : compressedBell J (bellVector B n) ∈ MultiplicityBellForms.tensorSpace σ ξ :=
    compressedBell_mem (widthUnitaryRepresentation G n) σ ξ J
      (parityCoordinateIntertwines G n e hP) (bellVector B n) (hξ B)
  have hD := three_le_fourthMoment_of_tensor σ ξ hd hT
    (parity_compressedBell_ne_zero G hG hAxis hn e B)
  obtain ⟨h3,hform,_⟩ := (hM e hP hd).resolve_left (fun h => by
    change FiniteMoment.fourthMoment (fun g => (σ g).val) = 2 at h
    rw [h] at hD
    norm_num at hD)
  exact ⟨h3,hform⟩

private theorem native_Bell_axis_eq_or_neg (G : GateLibrary)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame))
    (B : NativeBellForm G) :
    B.frame.matrix * pauliZ = pauliZ * B.frame.matrix ∨
      B.frame.matrix * pauliZ = -(pauliZ * B.frame.matrix) := by
  obtain ⟨c,hc,h⟩ := native_Bell_axis_sign G hG hAxis B
  have he : (c - 1) * (c + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp he with he | he
  · left
    simpa [sub_eq_zero.mp he] using h
  · right
    simpa [eq_neg_of_add_eq_zero_left he] using h

private theorem unary_axis_positive_transpose {U : UnaryMatrix}
    (h : U * pauliZ = pauliZ * U) : U.transpose = U := by
  have h₀ := congrArg (fun M : UnaryMatrix => M 0 1) h
  have h₁ := congrArg (fun M : UnaryMatrix => M 1 0) h
  simp [Matrix.mul_apply,Fin.sum_univ_two,pauliZ] at h₀ h₁
  have h₀' : U 0 1 = 0 := by linear_combination -h₀ / 2
  have h₁' : U 1 0 = 0 := by linear_combination h₁ / 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀',h₁']

private theorem unary_axis_negative_off_diag_ne_zero {U : UnaryMatrix} (hu : IsUnitary U)
    (h : U * pauliZ = -(pauliZ * U)) : U 0 1 ≠ 0 ∧ U 1 0 ≠ 0 := by
  have h₀ := congrArg (fun M : UnaryMatrix => M 0 0) h
  have h₁ := congrArg (fun M : UnaryMatrix => M 1 1) h
  simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,pauliZ] at h₀ h₁
  have h₀' : U 0 0 = 0 := by linear_combination h₀ / 2
  have h₁' : U 1 1 = 0 := by linear_combination -h₁ / 2
  constructor
  · intro hz
    have he := congrArg (fun M : UnaryMatrix => M 0 0) hu.2
    simp [Matrix.mul_apply,Fin.sum_univ_two,h₀',hz] at he
  · intro hz
    have he := congrArg (fun M : UnaryMatrix => M 1 1) hu.2
    simp [Matrix.mul_apply,Fin.sum_univ_two,h₁',hz] at he

private def balancedBits (m : ℕ) (a b : Bit) : Bits (m+m) :=
  Fin.append (fun _ : Fin m => a) (fun _ : Fin m => b)

private theorem balancedBits_weight {m : ℕ} (a b : Bit) :
    weight (balancedBits m a b) = m * a.val + m * b.val := by
  rw [weight,Fin.sum_univ_add]
  simp only [balancedBits,Fin.append_left,Fin.append_right]
  simp

private theorem balancedBits_entry {m : ℕ} (U : UnaryMatrix) (a b c d : Bit) :
    tensorPower U (m+m) (balancedBits m a b) (balancedBits m c d) =
      U a c ^ m * U b d ^ m := by
  rw [tensorPower,Fin.prod_univ_add]
  simp only [balancedBits,Fin.append_left,Fin.append_right]
  simp

/-- In the one-axis branch, the native Bell tensor of an even width is
symmetric on the parity sector containing strings of half the width.
For widths divisible by four this is the even physical sector. -/
theorem parity_compressedBell_symmetric_at_middle (G : GateLibrary)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame))
    (hexact : HasExactUnaryCharacters G) (m : ℕ) (e : Bit) (he : m % 2 = e.val)
    (hP : ∀ g : widthGroup G (m+m), PreservesPhysicalParity (g.val.val : QubitMatrix (m+m)))
    (hI : IsIrreducible (MultiplicityBellForms.representation (paritySectorUnitary G (m+m) e hP)))
    (B : NativeBellForm G) :
    let T := compressedBell (inclusionMatrix (parityCoordinateEmbedding (m+m) e)) (bellVector B (m+m))
    T.transpose = T := by
  let x : parityLabels (m+m) e := ⟨balancedBits m 0 1,by
    rw [balancedBits_weight]
    simpa using he⟩
  let y : parityLabels (m+m) e := ⟨balancedBits m 1 0,by
    rw [balancedBits_weight]
    simpa using he⟩
  let : Nonempty (parityLabels (m+m) e) := ⟨x⟩
  let σ := paritySectorUnitary G (m+m) e hP
  let J := inclusionMatrix (parityCoordinateEmbedding (m+m) e)
  let T := compressedBell J (bellVector B (m+m))
  change T.transpose = T
  rcases native_Bell_axis_eq_or_neg G hG hAxis B with hpos | hneg
  · have h := unary_axis_positive_transpose hpos
    change (compressedBell J (bellVector B (m+m))).transpose =
      compressedBell J (bellVector B (m+m))
    rw [show J = inclusionMatrix (parityCoordinateEmbedding (m+m) e) from rfl,
      parity_compressedBell_eq]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, tensorZParityRestriction,
      Matrix.submatrix_apply, tensorPower]
    congr 1
    apply Finset.prod_congr rfl
    intro u _
    exact congrArg (fun M : UnaryMatrix => M (i.val u) (j.val u)) h
  · obtain ⟨ξ,hξ⟩ := exists_common_widthCharacter hexact (m+m)
    have hT : T ∈ MultiplicityBellForms.tensorSpace σ ξ :=
      compressedBell_mem (widthUnitaryRepresentation G (m+m)) σ ξ J
        (parityCoordinateIntertwines G (m+m) e hP) (bellVector B (m+m)) (hξ B)
    have hne : T ≠ 0 := parity_compressedBell_ne_zero G hG hAxis ⟨m,rfl⟩ e B
    let : IsIrreducible (MultiplicityBellForms.representation σ) := hI
    refine (MultiplicityBellForms.tensor_transpose_eq_or_neg σ ξ hT hne).resolve_right ?_
    intro hskew
    obtain ⟨h₀,h₁⟩ := unary_axis_negative_off_diag_ne_zero B.frame.unitary hneg
    have hxy : T x y ≠ 0 := by
      change compressedBell (inclusionMatrix (parityCoordinateEmbedding (m+m) e))
        (bellVector B (m+m)) x y ≠ 0
      rw [parity_compressedBell_eq]
      change BellPauliVectorization.rootTwo⁻¹ ^ (m+m) *
        tensorPower B.frame.matrix (m+m) (balancedBits m 0 1) (balancedBits m 1 0) ≠ 0
      rw [balancedBits_entry]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero BellPauliVectorization.rootTwo_ne_zero))
        (mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ h₁))
    have hsame : T y x = T x y := by
      change compressedBell (inclusionMatrix (parityCoordinateEmbedding (m+m) e))
        (bellVector B (m+m)) y x =
        compressedBell (inclusionMatrix (parityCoordinateEmbedding (m+m) e))
          (bellVector B (m+m)) x y
      rw [parity_compressedBell_eq]
      change _ * tensorPower B.frame.matrix (m+m) (balancedBits m 1 0) (balancedBits m 0 1) =
        _ * tensorPower B.frame.matrix (m+m) (balancedBits m 0 1) (balancedBits m 1 0)
      rw [balancedBits_entry,balancedBits_entry,mul_comm (B.frame.matrix 1 0 ^ m)]
    have hs : T y x = -T x y :=
      congrArg (fun M : Mat (parityLabels (m+m) e) => M x y) hskew
    rw [hsame] at hs
    exact hxy (by linear_combination hs / 2)

/-- An invertible symmetric tensor for the original width character of the
parity sector containing the half-width weights. -/
theorem parity_sector_symmetric_tensor_at_middle (G : GateLibrary)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame))
    (hexact : HasExactUnaryCharacters G) (m : ℕ) (e : Bit) (he : m % 2 = e.val)
    (hP : ∀ g : widthGroup G (m+m), PreservesPhysicalParity (g.val.val : QubitMatrix (m+m)))
    (hI : IsIrreducible (MultiplicityBellForms.representation (paritySectorUnitary G (m+m) e hP)))
    (B : NativeBellForm G) :
    ∃ (ξ : widthGroup G (m+m) →* ℂˣ) (T : (Mat (parityLabels (m+m) e))ˣ),
      (T : Mat (parityLabels (m+m) e)) ∈
        MultiplicityBellForms.tensorSpace (paritySectorUnitary G (m+m) e hP) ξ ∧
      (T : Mat (parityLabels (m+m) e)).transpose = T := by
  let x : parityLabels (m+m) e := ⟨balancedBits m 0 1,by
    rw [balancedBits_weight]
    simpa using he⟩
  let : Nonempty (parityLabels (m+m) e) := ⟨x⟩
  let σ := paritySectorUnitary G (m+m) e hP
  let J := inclusionMatrix (parityCoordinateEmbedding (m+m) e)
  let T := compressedBell J (bellVector B (m+m))
  obtain ⟨ξ,hξ⟩ := exists_common_widthCharacter hexact (m+m)
  have hT : T ∈ MultiplicityBellForms.tensorSpace σ ξ :=
    compressedBell_mem (widthUnitaryRepresentation G (m+m)) σ ξ J
      (parityCoordinateIntertwines G (m+m) e hP) (bellVector B (m+m)) (hξ B)
  have hne : T ≠ 0 := parity_compressedBell_ne_zero G hG hAxis ⟨m,rfl⟩ e B
  let : IsIrreducible (MultiplicityBellForms.representation σ) := hI
  obtain ⟨U,hU⟩ := MultiplicityBellForms.tensor_isUnit σ ξ hT hne
  refine ⟨ξ,U,?_⟩
  rw [hU]
  exact ⟨hT,parity_compressedBell_symmetric_at_middle G hG hAxis hexact m e he hP hI B⟩

private def nearMiddleBits (a : ℕ) (b c : Bit) : Bits ((a+1)+(a+1)) :=
  Fin.append (Fin.cons c (fun _ : Fin a => b)) (fun _ : Fin (a+1) => c)

private theorem nearMiddleBits_weight {a : ℕ} (b c : Bit) :
    weight (nearMiddleBits a b c) = a * b.val + (a+2) * c.val := by
  rw [weight,Fin.sum_univ_add]
  simp only [nearMiddleBits,Fin.append_left,Fin.append_right]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  fin_cases b <;> fin_cases c <;> simp <;> omega

private theorem nearMiddleBits_entry {a : ℕ} (U : UnaryMatrix) (b c d e : Bit) :
    tensorPower U ((a+1)+(a+1)) (nearMiddleBits a b c) (nearMiddleBits a d e) =
      U b d ^ a * U c e ^ (a+2) := by
  rw [tensorPower,Fin.prod_univ_add]
  simp only [nearMiddleBits,Fin.append_left,Fin.append_right]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show a+2 = (a+1)+1 by omega,pow_succ]
  ring

/-- For an antidiagonal native Bell frame, the transpose multiplier on
the other physical parity sector is the squared ratio of its two off-diagonal
entries. This computes the sign using two literal complementary bit strings. -/
theorem parity_compressedBell_other_axis_negative_transpose (G : GateLibrary)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame))
    (hexact : HasExactUnaryCharacters G) (a : ℕ) (e : Bit) (he : a % 2 = e.val)
    (hP : ∀ g : widthGroup G ((a+1)+(a+1)),
      PreservesPhysicalParity (g.val.val : QubitMatrix ((a+1)+(a+1))))
    (hI : IsIrreducible (MultiplicityBellForms.representation
      (paritySectorUnitary G ((a+1)+(a+1)) e hP)))
    (B : NativeBellForm G) (hneg : B.frame.matrix * pauliZ = -(pauliZ * B.frame.matrix)) :
    let T := compressedBell (inclusionMatrix (parityCoordinateEmbedding ((a+1)+(a+1)) e))
      (bellVector B ((a+1)+(a+1)))
    B.frame.matrix 1 0 ^ 2 • T.transpose = B.frame.matrix 0 1 ^ 2 • T := by
  let n := (a+1)+(a+1)
  let x : parityLabels n e := ⟨nearMiddleBits a 0 1,by
    rw [nearMiddleBits_weight]
    change (a * 0 + (a+2) * 1) % 2 = e.val
    omega⟩
  let y : parityLabels n e := ⟨nearMiddleBits a 1 0,by
    rw [nearMiddleBits_weight]
    simpa using he⟩
  let : Nonempty (parityLabels n e) := ⟨x⟩
  let σ := paritySectorUnitary G n e hP
  let J := inclusionMatrix (parityCoordinateEmbedding n e)
  let T := compressedBell J (bellVector B n)
  let b := B.frame.matrix 0 1
  let c := B.frame.matrix 1 0
  change c ^ 2 • T.transpose = b ^ 2 • T
  let d := BellPauliVectorization.rootTwo⁻¹ ^ n * (b ^ a * c ^ a)
  obtain ⟨hb,hc⟩ := unary_axis_negative_off_diag_ne_zero B.frame.unitary hneg
  have hd : d ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero BellPauliVectorization.rootTwo_ne_zero))
      (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hc))
  have hxy : T x y = d * c ^ 2 := by
    change compressedBell (inclusionMatrix (parityCoordinateEmbedding n e)) (bellVector B n)
      x y = d * c ^ 2
    rw [parity_compressedBell_eq]
    change BellPauliVectorization.rootTwo⁻¹ ^ n *
      tensorPower B.frame.matrix n (nearMiddleBits a 0 1) (nearMiddleBits a 1 0) = _
    rw [nearMiddleBits_entry,pow_add c a 2]
    dsimp only [d,b,c]
    ring
  have hyx : T y x = d * b ^ 2 := by
    change compressedBell (inclusionMatrix (parityCoordinateEmbedding n e)) (bellVector B n)
      y x = d * b ^ 2
    rw [parity_compressedBell_eq]
    change BellPauliVectorization.rootTwo⁻¹ ^ n *
      tensorPower B.frame.matrix n (nearMiddleBits a 1 0) (nearMiddleBits a 0 1) = _
    rw [nearMiddleBits_entry,pow_add b a 2]
    dsimp only [d,b,c]
    ring
  obtain ⟨ξ,hξ⟩ := exists_common_widthCharacter hexact n
  have hT : T ∈ MultiplicityBellForms.tensorSpace σ ξ :=
    compressedBell_mem (widthUnitaryRepresentation G n) σ ξ J
      (parityCoordinateIntertwines G n e hP) (bellVector B n) (hξ B)
  have hne : T ≠ 0 := parity_compressedBell_ne_zero G hG hAxis ⟨a+1,rfl⟩ e B
  let : IsIrreducible (MultiplicityBellForms.representation σ) := hI
  obtain ⟨z,hz⟩ := MultiplicityBellForms.tensor_eq_smul σ ξ hT hne
    (MultiplicityBellForms.transpose_mem_tensorSpace σ ξ hT)
  have heval : T y x = z * T x y :=
    congrArg (fun M : Mat (parityLabels n e) => M x y) hz
  have hratio : b ^ 2 = z * c ^ 2 := by
    apply mul_left_cancel₀ hd
    rw [← hyx,heval,hxy]
    ring
  rw [hz,smul_smul,mul_comm _ z,← hratio]

/-- The opposite parity sector has the literal antidiagonal transpose
sign determined by the squares of the two native off-diagonal entries. -/
theorem parity_compressedBell_other_axis_negative_sign (G : GateLibrary)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame))
    (hexact : HasExactUnaryCharacters G) (a : ℕ) (e : Bit) (he : a % 2 = e.val)
    (hP : ∀ g : widthGroup G ((a+1)+(a+1)),
      PreservesPhysicalParity (g.val.val : QubitMatrix ((a+1)+(a+1))))
    (hI : IsIrreducible (MultiplicityBellForms.representation
      (paritySectorUnitary G ((a+1)+(a+1)) e hP)))
    (B : NativeBellForm G) (hneg : B.frame.matrix * pauliZ = -(pauliZ * B.frame.matrix)) :
    let T := compressedBell (inclusionMatrix (parityCoordinateEmbedding ((a+1)+(a+1)) e))
      (bellVector B ((a+1)+(a+1)))
    (T.transpose = T ∧ B.frame.matrix 0 1 ^ 2 = B.frame.matrix 1 0 ^ 2) ∨
      (T.transpose = -T ∧ B.frame.matrix 0 1 ^ 2 = -(B.frame.matrix 1 0 ^ 2)) := by
  let n := (a+1)+(a+1)
  let x : parityLabels n e := ⟨nearMiddleBits a 1 0,by
    rw [nearMiddleBits_weight]
    simpa using he⟩
  let : Nonempty (parityLabels n e) := ⟨x⟩
  let σ := paritySectorUnitary G n e hP
  let J := inclusionMatrix (parityCoordinateEmbedding n e)
  let T := compressedBell J (bellVector B n)
  let b := B.frame.matrix 0 1
  let c := B.frame.matrix 1 0
  change (T.transpose = T ∧ b ^ 2 = c ^ 2) ∨ (T.transpose = -T ∧ b ^ 2 = -(c ^ 2))
  have hs : c ^ 2 • T.transpose = b ^ 2 • T :=
    parity_compressedBell_other_axis_negative_transpose G hG hAxis hexact a e he hP hI B hneg
  obtain ⟨ξ,hξ⟩ := exists_common_widthCharacter hexact n
  have hT : T ∈ MultiplicityBellForms.tensorSpace σ ξ :=
    compressedBell_mem (widthUnitaryRepresentation G n) σ ξ J
      (parityCoordinateIntertwines G n e hP) (bellVector B n) (hξ B)
  have hne : T ≠ 0 := parity_compressedBell_ne_zero G hG hAxis ⟨a+1,rfl⟩ e B
  let : IsIrreducible (MultiplicityBellForms.representation σ) := hI
  rcases MultiplicityBellForms.tensor_transpose_eq_or_neg σ ξ hT hne with hsym | hskew
  · left
    exact ⟨hsym,(smul_left_injective ℂ hne) (by simpa only [hsym] using hs.symm)⟩
  · right
    exact ⟨hskew,(smul_left_injective ℂ hne) (by simpa only [hskew,smul_neg,neg_smul] using hs.symm)⟩

/-- The two literal sectors share the same native width character. A
Bell form yields either a pair of symmetric tensors or one symmetric
and one skew-symmetric tensor. The orientation tracks the physical
parity of the half-width weights. -/
theorem parity_sector_bell_tensor_types (G : GateLibrary)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame))
    (hexact : HasExactUnaryCharacters G) (a : ℕ)
    (hP : ∀ g : widthGroup G ((a+1)+(a+1)),
      PreservesPhysicalParity (g.val.val : QubitMatrix ((a+1)+(a+1))))
    (hI : ∀ e, IsIrreducible (MultiplicityBellForms.representation
      (paritySectorUnitary G ((a+1)+(a+1)) e hP)))
    (B : NativeBellForm G) :
    let n := (a+1)+(a+1)
    ∃ (ξ : widthGroup G n →* ℂˣ) (T : (e : Bit) → (Mat (parityLabels n e))ˣ),
      (∀ e, (T e).val ∈ MultiplicityBellForms.tensorSpace (paritySectorUnitary G n e hP) ξ) ∧
      (((T 0).val.transpose = (T 0).val ∧ (T 1).val.transpose = (T 1).val) ∨
        ((T 0).val.transpose = (T 0).val ∧ (T 1).val.transpose = -(T 1).val) ∨
        ((T 0).val.transpose = -(T 0).val ∧ (T 1).val.transpose = (T 1).val)) := by
  let n := (a+1)+(a+1)
  let σ (e : Bit) := paritySectorUnitary G n e hP
  let J (e : Bit) := inclusionMatrix (parityCoordinateEmbedding n e)
  let S (e : Bit) := compressedBell (J e) (bellVector B n)
  let nonemptySector (e : Bit) : Nonempty (parityLabels n e) := by
    change Nonempty (parityLabels (((a+1)+a)+1) e)
    infer_instance
  obtain ⟨ξ,hξ⟩ := exists_common_widthCharacter hexact n
  have hS (e : Bit) : S e ∈ MultiplicityBellForms.tensorSpace (σ e) ξ :=
    compressedBell_mem (widthUnitaryRepresentation G n) (σ e) ξ (J e)
      (parityCoordinateIntertwines G n e hP) (bellVector B n) (hξ B)
  have hne (e : Bit) : S e ≠ 0 := by
    let _ := nonemptySector e
    exact parity_compressedBell_ne_zero G hG hAxis ⟨a+1,rfl⟩ e B
  have hU (e : Bit) : IsUnit (S e) := by
    let _ := nonemptySector e
    let _ := hI e
    exact MultiplicityBellForms.tensor_isUnit (σ e) ξ (hS e) (hne e)
  choose T hT using hU
  refine ⟨ξ,T,fun e => by rw [hT]; exact hS e,?_⟩
  simp only [hT]
  have hsym (e : Bit) (he : (a+1) % 2 = e.val) : (S e).transpose = S e :=
    parity_compressedBell_symmetric_at_middle G hG hAxis hexact (a+1) e he hP (hI e) B
  have hsign (e : Bit) : (S e).transpose = S e ∨ (S e).transpose = -(S e) := by
    let _ := nonemptySector e
    let _ := hI e
    exact MultiplicityBellForms.tensor_transpose_eq_or_neg (σ e) ξ (hS e) (hne e)
  by_cases hm : (a+1) % 2 = 0
  · have h₀ := hsym 0 hm
    exact (hsign 1).elim (fun h₁ => Or.inl ⟨h₀,h₁⟩) (fun h₁ => Or.inr (Or.inl ⟨h₀,h₁⟩))
  · have hm' : (a+1) % 2 = (1 : Bit).val := by
      change (a+1) % 2 = 1
      omega
    have h₁ := hsym 1 hm'
    exact (hsign 0).elim (fun h₀ => Or.inl ⟨h₀,h₁⟩) (fun h₀ => Or.inr (Or.inr ⟨h₀,h₁⟩))

/-- The original finite one-axis tower supplies the form-type alternatives
at every sufficiently large even width with a native Bell form. -/
theorem eventually_one_axis_sector_bell_tensor_types (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (hno : homogeneousRaySet G = ∅)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame)) :
    ∀ᶠ n in atTop, ∀ [Fintype (widthGroup G n)], Even n → 0 < n → NativeBellForm G →
      let hP := widthGroup_preservesPhysicalParity_of_totalZ G hG n
      ∃ (ξ : widthGroup G n →* ℂˣ) (T : (e : Bit) → (Mat (parityLabels n e))ˣ),
        (∀ e, (T e).val ∈ MultiplicityBellForms.tensorSpace (paritySectorUnitary G n e hP) ξ) ∧
        (((T 0).val.transpose = (T 0).val ∧ (T 1).val.transpose = (T 1).val) ∨
          ((T 0).val.transpose = (T 0).val ∧ (T 1).val.transpose = -(T 1).val) ∨
          ((T 0).val.transpose = -(T 0).val ∧ (T 1).val.transpose = (T 1).val)) := by
  filter_upwards [eventually_one_axis_sector_irreducible G hf hm hexact hno hAxis] with n hirr
  intro _ he hn B
  obtain ⟨m,rfl⟩ := he
  cases m with
  | zero => omega
  | succ a =>
      let hP := widthGroup_preservesPhysicalParity_of_totalZ G hG ((a+1)+(a+1))
      exact parity_sector_bell_tensor_types G hG hAxis hexact a hP (fun e => hirr e hP) B

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
