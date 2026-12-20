import AdditiveDichotomyRebuild.NativeParityCrossPhysicalCompression
import AdditiveDichotomyRebuild.NativeFiniteLiftSecondBulkSpan
import AdditiveDichotomyRebuild.NativeFullCommutantMultiplicity

/-! The one-axis hypothesis specializes the actual full two-replica
source span and removes the Bell terms on the mixed parity block. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NumberConservingTower NativeParityTranspositionTrace
open NativeExtraspecialOperatorBasis NativeParityOrthogonalGraph
open NativeBellCharacterBridge NativeBellMultiplicityAdapter NativeFiniteLiftSecondBulkSpan
open NativeFullCommutantNoRays NativeFullCommutantMultiplicity CanonicalNativeBulk
open NativeFiniteUnaryLift UnarySymmetryGroups UnaryCharacterExactification
open TensorFrameReflection TensorSquareReduction MultiplicitySliceCompression DesignCommutantGenerators
open HomogeneousRayReflection Filter Representation
open OneSitePauliAlgebra (pauliZ)
open scoped BigOperators Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem unary_Z_square : pauliZ * pauliZ = 1 :=
  PauliSamplingCoordinates.unaryPauli_square (3 : Fin 4)

private theorem unary_Z_hermitian : pauliZ.conjTranspose = pauliZ :=
  PauliSamplingCoordinates.unaryPauli_hermitian (3 : Fin 4)

/-- The literal physical Z determines the nonidentity projective axis in
the one-axis branch. -/
def physicalZFrame : UnaryFrame :=
  ⟨pauliZ, ⟨by rw [unary_Z_hermitian,unary_Z_square],
    by rw [unary_Z_hermitian,unary_Z_square]⟩⟩

private theorem totalZ_transpose (n : ℕ) : (tensorPower pauliZ n).transpose = tensorPower pauliZ n := by
  classical
  ext y x
  change tensorPower pauliZ n x y = tensorPower pauliZ n y x
  by_cases he : x = y
  · subst x
    rfl
  · simp only [tensorZ_apply, he, Ne.symm he, ite_false]

private theorem conjugated_Z_is_native_symmetry (G : GateLibrary)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (B : NativeBellForm G) :
    ProjectiveUnarySymmetry G
      ⟨B.frame.matrix * pauliZ * B.frame.matrix.conjTranspose,
        (B.frame.unitary.mul physicalZFrame.unitary).mul
          (conjTranspose_isUnitary B.frame.unitary)⟩ := by
  intro g
  let U := G.matrix g
  let Z := tensorPower pauliZ (G.arity g)
  let L := tensorPower B.frame.matrix (G.arity g)
  let χ := nativeMultiplier B g
  have hL : U * L * U.transpose = χ • L := nativeMultiplier_equation B g
  have htr : Z * U.transpose = U.transpose * Z := by
    have h := congrArg Matrix.transpose (hG g).eq
    simpa only [Matrix.transpose_mul,totalZ_transpose] using h
  have hLZ : U * (L * Z) * U.transpose = χ • (L * Z) := by
    calc
      _ = (U * L) * (Z * U.transpose) := by simp only [mul_assoc]
      _ = (U * L) * (U.transpose * Z) := by rw [htr]
      _ = (U * L * U.transpose) * Z := by simp only [mul_assoc]
      _ = _ := by rw [hL,smul_mul_assoc]
  refine ⟨χ * star χ,
    mul_ne_zero (nativeMultiplier_ne_zero B g) (star_ne_zero.mpr (nativeMultiplier_ne_zero B g)),?_⟩
  change conjugate U (tensorPower (B.frame.matrix * pauliZ * B.frame.matrix.conjTranspose) (G.arity g)) =
    (χ * star χ) • tensorPower (B.frame.matrix * pauliZ * B.frame.matrix.conjTranspose) (G.arity g)
  rw [tensorPower_mul,tensorPower_mul,tensorPower_conjTranspose]
  exact form_ratio_covariance U (L * Z) L (G.unitary g) χ χ hLZ hL

/-- A native Bell frame either preserves or reverses the physical unary axis. -/
theorem native_Bell_axis_sign (G : GateLibrary)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame))
    (B : NativeBellForm G) :
    ∃ c : ℂ, c*c=1 ∧ B.frame.matrix * pauliZ = c • (pauliZ * B.frame.matrix) := by
  let D : UnaryFrame :=
    ⟨B.frame.matrix * pauliZ * B.frame.matrix.conjTranspose,
      (B.frame.unitary.mul physicalZFrame.unitary).mul
        (conjTranspose_isUnitary B.frame.unitary)⟩
  have hmem : projectivize (ofFrame D) ∈ H G :=
    (frame_mem_H_iff G D).2 (conjugated_Z_is_native_symmetry G hG B)
  have htrace : Matrix.trace D.matrix = 0 := by
    change Matrix.trace ((B.frame.matrix * pauliZ) * B.frame.matrix.conjTranspose) = 0
    rw [Matrix.trace_mul_comm,← mul_assoc,B.frame.unitary.1,one_mul]
    norm_num [Matrix.trace,Fin.sum_univ_two,pauliZ]
  have hn : projectivize (ofFrame D) ≠ 1 := by
    intro he
    have he' : projectivize (1 : U2) = projectivize (ofFrame D) := by rw [map_one,he]
    obtain ⟨c,hc,hd⟩ := (projectivize_eq_iff _ _).mp he'
    have hd' : D.matrix = c • (1 : UnaryMatrix) := hd
    rw [hd'] at htrace
    have hc' : c + c = 0 := by
      simpa [Matrix.trace,Fin.sum_univ_two,Matrix.smul_apply] using htrace
    exact hc (by linear_combination hc' / 2)
  have hD := (hAxis _ hmem).resolve_left hn
  obtain ⟨c,_,hc⟩ := (projectivize_eq_iff _ _).mp hD.symm
  have hDZ : D.matrix = c • pauliZ := hc
  have hDsq : D.matrix * D.matrix = 1 := by
    change (B.frame.matrix * pauliZ * B.frame.matrix.conjTranspose) *
      (B.frame.matrix * pauliZ * B.frame.matrix.conjTranspose) = 1
    calc
      _ = B.frame.matrix * pauliZ * (B.frame.matrix.conjTranspose * B.frame.matrix) *
          pauliZ * B.frame.matrix.conjTranspose := by simp only [mul_assoc]
      _ = _ := by
        rw [B.frame.unitary.1,mul_one,mul_assoc B.frame.matrix pauliZ pauliZ,
          unary_Z_square,mul_one,B.frame.unitary.2]
  refine ⟨c, ?_, ?_⟩
  · rw [hDZ,smul_mul_smul_comm,unary_Z_square] at hDsq
    have hentry := congrArg (fun M : UnaryMatrix => M 0 0) hDsq
    simpa only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using hentry
  · calc
      B.frame.matrix * pauliZ = D.matrix * B.frame.matrix := by
        change _ = (B.frame.matrix * pauliZ * B.frame.matrix.conjTranspose) * B.frame.matrix
        rw [mul_assoc,B.frame.unitary.1,mul_one]
      _ = _ := by rw [hDZ,smul_mul_assoc]

/-- Even tensor powers of every actual Bell form preserve total parity
in the one-axis branch. Their normalized Bell vectors vanish on the
mixed parity block. -/
theorem native_bellVector_zero_on_cross_of_one_axis (G : GateLibrary)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame))
    (B : NativeBellForm G) {n : ℕ} (hn : Even n)
    (y x : Bits n) (hxy : weight y % 2 ≠ weight x % 2) :
    bellVector B n (y,x) = 0 := by
  obtain ⟨c,hc,hBZ⟩ := native_Bell_axis_sign G hG hAxis B
  have hcn : c ^ n = 1 := by
    obtain ⟨m,hm⟩ := hn
    rw [hm,← two_mul,pow_mul,pow_two,hc,one_pow]
  have hp : PreservesPhysicalParity (tensorPower B.frame.matrix n) := by
    apply (preservesPhysicalParity_iff_totalZ _).2
    change tensorPower B.frame.matrix n * tensorPower pauliZ n =
      tensorPower pauliZ n * tensorPower B.frame.matrix n
    rw [← tensorPower_mul,hBZ,tensorPower_smul,hcn,one_smul,tensorPower_mul]
  rw [bellVector_eq]
  change BellPauliVectorization.rootTwo⁻¹ ^ n * tensorPower B.frame.matrix n y x = 0
  rw [hp y x hxy,mul_zero]

/-- In the physical one-axis case, every actual finite-lift tensor power
is proportional to either identity or total Z. -/
theorem liftPower_mem_axis_span (G : GateLibrary)
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame))
    (n : ℕ) (a : lift G) :
    ∃ c d : ℂ, liftPower G n a = c • 1 + d • tensorPower pauliZ n := by
  have ha : projectivize a.val ∈ H G := by
    rw [← lift_projective_image]
    exact Subgroup.mem_map.mpr ⟨a.val,a.property,rfl⟩
  rcases hAxis _ ha with he | he
  · have he' : projectivize (1 : U2) = projectivize a.val := by rw [map_one,he]
    obtain ⟨c,_,hc⟩ := (projectivize_eq_iff _ _).mp he'
    refine ⟨c^n,0,?_⟩
    rw [liftPower,hc,matrix_one,tensorPower_smul,tensorPower_one,zero_smul,add_zero]
  · obtain ⟨c,_,hc⟩ := (projectivize_eq_iff _ _).mp he.symm
    refine ⟨0,c^n,?_⟩
    rw [liftPower,hc,tensorPower_smul,zero_smul,zero_add]
    rfl

/-- For an original finite tower without homogeneous product eigenrays,
the canonical supported span is eventually the literal full commutant
span on the original physical tensor square. -/
theorem eventually_full_pairCommutant_eq_lift_source (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅) :
    ∀ᶠ n in atTop,
      pairCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) =
        Submodule.span ℂ (Set.range
          (sourceGenerator (liftPower G n) (fun B : NativeBellForm G => bellVector B n))) := by
  let κ := Real.log 2 / 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hκ' : κ < Real.log 2 := by dsimp [κ]; linarith
  filter_upwards [canonical_native_bulk_lift_span G hf hp hm hexact κ hκ,
    eventually_bulk_eq_top G hf hm hexact hno κ hκ'] with n hn hb
  have he := hn (Bits n) (widthUnitaryRepresentation G n) (1 : QubitMatrix n)
    (by simp) (by intro g; simp)
    (by rw [hb,orthogonalProjectionMatrix_top]; simp)
  have hb' : bulkBellVector (G := G) (1 : QubitMatrix n) =
      (fun B : NativeBellForm G => bellVector B n) := by
    funext B
    simp [bulkBellVector,Matrix.one_mulVec]
  rw [hb'] at he
  simpa [compress,widthUnitaryRepresentation] using he

/-- In sufficiently large even widths, two literal restrictions in any
common coordinates have irreducible off-diagonal action in the original
one-axis case. -/
theorem eventually_original_one_axis_offDiagonal_irreducible (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (hAxis : ∀ a ∈ H G, a = 1 ∨ a = projectivize (ofFrame physicalZFrame)) :
    ∀ᶠ n in atTop, Even n → ∀ [Fintype (widthGroup G n)],
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (e₀ : ι ≃ parityLabels n 0) (e₁ : ι ≃ parityLabels n 1)
      (u v : widthGroup G n →* MatUnit ι),
      (∀ g, (u g : Mat ι) =
        (g.val.val : QubitMatrix n).submatrix (Subtype.val ∘ e₀) (Subtype.val ∘ e₀)) →
      (∀ g, (v g : Mat ι) =
        (g.val.val : QubitMatrix n).submatrix (Subtype.val ∘ e₁) (Subtype.val ∘ e₁)) →
      IsIrreducible (offDiagonal u v) := by
  filter_upwards [eventually_full_pairCommutant_eq_lift_source G hf hp hm hexact hno] with n hspan
  intro hn _ ι _ _ _ e₀ e₁ u v hu hv
  apply offDiagonal_irreducible_of_one_axis_source_span G e₀ e₁
    (widthGroup_preservesPhysicalParity_of_totalZ G hG n) u v hu hv
    (liftPower G n) (fun B : NativeBellForm G => bellVector B n)
  · exact liftPower_mem_axis_span G hAxis n
  · exact fun B => native_bellVector_zero_on_cross_of_one_axis G hG hAxis B hn
  · exact hspan.le

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
