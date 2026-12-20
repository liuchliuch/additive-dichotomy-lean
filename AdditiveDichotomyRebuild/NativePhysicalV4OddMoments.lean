import AdditiveDichotomyRebuild.NativePhysicalV4LibraryFrame
import AdditiveDichotomyRebuild.NativeParityCrossSectorMoments

/-! In the no-form V4 branch the literal native source commutant compresses
to identity and flip on the actual odd-width logical block. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NumberConservingTower NativeParityTranspositionTrace
open PauliSamplingCoordinates NativeExtraspecialOperatorBasis
open NativePauliEvenToUnary TransverseControlReduction
open NativeBellCharacterBridge NativeBellMultiplicityAdapter NativeFiniteLiftSecondBulkSpan
open NativeFiniteUnaryLift UnarySymmetryGroups TensorSquareReduction UnaryCharacterExactification
open DesignCommutantGenerators MultiplicitySliceCompression NativeMultiplicityMoments
open HomogeneousRayReflection Filter Representation
open OneSitePauliAlgebra (pauliX pauliZ)
open scoped BigOperators Matrix Kronecker

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- The four fixed physical unary Pauli frames, with their actual phases. -/
def physicalAxisFrame (t : Fin 4) : UnaryFrame :=
  ⟨unaryPauli t, ⟨by rw [unaryPauli_hermitian,unaryPauli_square],
    by rw [unaryPauli_hermitian,unaryPauli_square]⟩⟩

/-- Every actual projective unary symmetry is one of the physical V4 rays.
This is the upper containment used in the moment calculation. -/
def PhysicalV4AxisCover (G : GateLibrary) : Prop :=
  ∀ u ∈ H G, ∃ t : Fin 4,
    u = UnarySymmetryGroups.projectivize (ofFrame (physicalAxisFrame t))

/-- The actual finite unary lift has no other tensor powers up to scalar. -/
theorem liftPower_scalar_globalPauli (G : GateLibrary) (hA : PhysicalV4AxisCover G)
    (n : ℕ) (a : lift G) :
    ∃ t : Fin 4, ∃ c : ℂ, liftPower G n a = c • globalPauli n t := by
  have ha : UnarySymmetryGroups.projectivize a.val ∈ H G := by
    rw [← lift_projective_image]
    exact Subgroup.mem_map.mpr ⟨a.val,a.property,rfl⟩
  obtain ⟨t,ht⟩ := hA _ ha
  obtain ⟨c,_,hc⟩ := (UnarySymmetryGroups.projectivize_eq_iff _ _).mp ht.symm
  refine ⟨t,c^n,?_⟩
  rw [liftPower,hc,tensorPower_smul]
  rfl

section NoForm

variable {Γ ι κ α β : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Every native source generator except a Bell term compresses to the
identity or the flip. If the Bell index is empty, this gives the exact
commutant before making any irreducibility assumption. -/
theorem pairCommutant_eq_unitarySpan_of_emptyBell
    (ρ : Γ →* Matrix.unitaryGroup ι ℂ) (σ : Γ →* Matrix.unitaryGroup κ ℂ)
    (J : Matrix ι κ ℂ) (hJ : J.conjTranspose * J = 1)
    (hInter : ∀ g, (ρ g).val * J = J * (σ g).val)
    (A : α → Matrix ι ι ℂ) (b : β → PairVector ι) (hb : ¬ Nonempty β)
    (hspan : pairCommutant (fun g => (ρ g).val) ≤
      Submodule.span ℂ (Set.range (sourceGenerator A b)))
    (hScalar : ∀ a, ∃ c : ℂ, compress J (A a) = c • (1 : Matrix κ κ ℂ)) :
    pairCommutant (fun g => (σ g).val) = unitarySpan := by
  apply le_antisymm _ (unitarySpan_le_pairCommutant _)
  apply pairCommutant_le_of_source ρ σ J hJ hInter A b hspan
  apply source_compression_mem J A b hScalar
  · exact Submodule.subset_span ⟨0,rfl⟩
  · exact Submodule.subset_span ⟨1,rfl⟩
  · intro i _
    exact (hb ⟨i⟩).elim

end NoForm

private theorem even_parity_ne_flipped {k : ℕ} (hk : Odd k) (y x : parityLabels k 0) :
    y.val ≠ flipAll x.val := by
  intro h
  have hy : weight y.val % 2 = 0 := y.property
  have hx : weight x.val % 2 = 0 := x.property
  rw [h,flipAll_parity_odd hk,hx] at hy
  omega

private theorem oddEven_restrict_globalX {k : ℕ} (hk : Odd k) :
    tensorZParityRestriction 0 (globalX k) = 0 := by
  ext y x
  rw [globalX_eq_flipAllPerm]
  change (if y.val = flipAll x.val then (1 : ℂ) else 0) = 0
  exact ite_eq_right (even_parity_ne_flipped hk y x)

private theorem even_restrict_globalZ (k : ℕ) :
    tensorZParityRestriction 0 (globalZ k) = 1 := by
  classical
  ext y x
  change tensorPower pauliZ k y.val x.val = _
  by_cases h : y = x
  · subst y
    rw [Matrix.one_apply_eq]
    exact (tensorZ_diag_eq_iff_parity x.val (0 : Bit)).mpr x.property
  · rw [Matrix.one_apply_ne h,tensorZ_apply,ite_eq_right (Subtype.val_injective.ne h)]

private theorem oddEven_restrict_globalY {k : ℕ} (hk : Odd k) :
    tensorZParityRestriction 0 (globalY k) = 0 := by
  ext y x
  have he := congrArg (fun M : QubitMatrix k => M y.val x.val) (globalX_mul_globalZ k)
  have hz : ((globalX k) * (globalZ k)) y.val x.val = 0 := by
    rw [globalX_eq_flipAllPerm,permutationMatrix_left_apply]
    change tensorPower pauliZ k (flipAll y.val) x.val = 0
    exact (tensorZ_apply _ _).trans (ite_eq_right (Ne.symm (even_parity_ne_flipped hk x y)))
  change globalY k y.val x.val = 0
  rw [hz,Matrix.smul_apply,smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero k (neg_ne_zero.mpr Complex.I_ne_zero))

/-- Odd-width physical Pauli powers compress to scalars on the literal even
parity gauge line, including the two axes which compress to zero there. -/
theorem oddEven_restrict_globalPauli_scalar {k : ℕ} (hk : Odd k) (t : Fin 4) :
    ∃ c : ℂ, tensorZParityRestriction 0 (globalPauli k t) =
      c • (1 : Mat (parityLabels k 0)) := by
  fin_cases t
  · refine ⟨1,?_⟩
    change tensorZParityRestriction 0 (globalPauli k 0) = 1 • (1 : Mat (parityLabels k 0))
    rw [one_smul,globalPauli_zero]
    classical
    ext y x
    simp [tensorZParityRestriction,Matrix.one_apply,Subtype.val_inj]
  · exact ⟨0,by rw [zero_smul]; exact oddEven_restrict_globalX hk⟩
  · exact ⟨0,by rw [zero_smul]; exact oddEven_restrict_globalY hk⟩
  · exact ⟨1,by rw [one_smul]; exact even_restrict_globalZ k⟩

/-- The exact unitary representation underlying oddLogicalProjectiveWidthGroup. -/
def oddLogicalUnitary (G : GateLibrary) (hG : libraryCommutesWithGlobals G) (k : ℕ) :
    widthGroup G k →* Matrix.unitaryGroup (parityLabels k 0) ℂ :=
  paritySectorUnitary G k 0 (widthGroup_preserves_evenParity G hG k)

@[simp] theorem oddLogicalUnitary_matrixUnits (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) (k : ℕ) :
    matrixUnits (oddLogicalUnitary G hG k) =
      parityWidthRepresentation G k 0 (widthGroup_preserves_evenParity G hG k) := by
  apply MonoidHom.ext
  intro g
  exact Units.ext rfl

def oddEvenInclusion (k : ℕ) : Matrix (Bits k) (parityLabels k 0) ℂ :=
  inclusionMatrix (parityCoordinateEmbedding k 0)

theorem oddEvenInclusion_intertwines (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) (k : ℕ) (g : widthGroup G k) :
    (widthUnitaryRepresentation G k g).val * oddEvenInclusion k =
      oddEvenInclusion k * (oddLogicalUnitary G hG k g).val := by
  apply left_intertwines_inclusion
  intro y hy i
  apply widthGroup_preserves_evenParity G hG k g
  intro h
  exact hy ⟨⟨y,h.trans i.property⟩,rfl⟩

/-- All native lift generators have scalar compression at odd widths. -/
theorem oddEven_liftPower_scalar (G : GateLibrary) (hA : PhysicalV4AxisCover G)
    {k : ℕ} (hk : Odd k) (a : lift G) :
    ∃ c : ℂ, compress (oddEvenInclusion k) (liftPower G k a) = c • 1 := by
  obtain ⟨i,c,hc⟩ := liftPower_scalar_globalPauli G hA k a
  obtain ⟨d,hd⟩ := oddEven_restrict_globalPauli_scalar hk i
  refine ⟨c*d,?_⟩
  rw [hc,map_smul]
  have he : compress (oddEvenInclusion k) (globalPauli k i) =
      tensorZParityRestriction 0 (globalPauli k i) :=
    inclusionMatrix_compress (parityCoordinateEmbedding k 0) _
  rw [he,hd,smul_smul]

/-- The actual odd-width block has exact fourth moment two and is
irreducible in the original no-Bell V4 case. -/
theorem eventually_oddLogical_moment_two_noBell (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅) (hG : libraryCommutesWithGlobals G)
    (hA : PhysicalV4AxisCover G) (hb : ¬ Nonempty (NativeBellForm G)) :
    ∀ᶠ k in atTop, Odd k → ∀ [Fintype (widthGroup G k)],
      2 ≤ Fintype.card (parityLabels k 0) →
      (FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG k g).val) = 2 ∧
        IsIrreducible (FiniteMomentCommutant.matrixRepresentation
          (parityWidthRepresentation G k 0 (widthGroup_preserves_evenParity G hG k)))) := by
  filter_upwards [eventually_full_pairCommutant_eq_lift_source G hf hp hm hexact hno] with k hSpan
  intro hk _ hd
  let σ := oddLogicalUnitary G hG k
  let J := oddEvenInclusion k
  have hC : pairCommutant (fun g => (σ g).val) = unitarySpan :=
    pairCommutant_eq_unitarySpan_of_emptyBell (widthUnitaryRepresentation G k) σ J
      (inclusionMatrix_isometry _) (oddEvenInclusion_intertwines G hG k)
      (liftPower G k) (fun B : NativeBellForm G => bellVector B k) hb hSpan.le
      (oddEven_liftPower_scalar G hA hk)
  have hM := fourthMoment_of_unitarySpan σ hd hC
  refine ⟨hM,?_⟩
  rw [← oddLogicalUnitary_matrixUnits G hG k]
  let : Nonempty (parityLabels k 0) := ⟨⟨fun _ => 0,by simp [weight]⟩⟩
  apply SmallMomentIrreducibility.isIrreducible_of_fourthMoment_lt_four
    (matrixUnits (oddLogicalUnitary G hG k)) (matrixUnits_isUnitary _)
  change FiniteMoment.fourthMoment (fun g => (σ g).val) < 4
  rw [hM]
  norm_num

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
