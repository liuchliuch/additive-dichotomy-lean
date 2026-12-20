import AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing
import AdditiveDichotomyRebuild.NativeResidualProductRayAssembly
import AdditiveDichotomyRebuild.NativeBulkMultiplicityRigidity
import AdditiveDichotomyRebuild.NativeFiniteIrreducibleTypes
import AdditiveDichotomyRebuild.NativeFiniteLocalMomentWireAlternating
import AdditiveDichotomyRebuild.NativePhysicalWireAlternatingFaithful
import Mathlib.Analysis.SpecificLimits.Normed

/-! The literal prepared-tower moment representations and its one fixed
coefficient field yield the numerical degree condition for every allowed
bulk type. The finite local moment classification is the only input. -/
namespace AdditiveDichotomyRebuild.NativeResidualBulkNumericFromMoments

open GateSemantics ProjectiveTower TensorSquareReduction TensorFrameReflection FiniteTowerPreparation
open NativeBulkMultiplicityRigidity NativeUnaryBootstrapAssembly NativeMultiplicityOccurrence
open NativeMultiplicitySliceRealization NativeIrreducibleSliceCoordinates
open NativeFiniteIrreducibleTypes NativeFiniteLocalMomentDegreesWithPairing
open NativeDihedralSocleExtraction NativeResidualProductRayAssembly
open FiniteCharacterAsymptotics SparseDegreeArithmetic Representation Filter
open FixedNumberField FixedFieldLift ScalarFieldDegreeBound BoundedScalarPrimes
open NativeParityOrthogonalGraph (sectorImage)
open NativeClassTwoOperatorSystemRepresentatives (matrixUnitHom)
open scoped Matrix MonoidAlgebra

noncomputable section

local instance physicalSliceInner (ι : Type) [Fintype ι] :
    InnerProductSpace ℂ (EuclideanSpace ℂ ι) :=
  PiLp.innerProductSpace (fun _ : ι => ℂ)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private abbrev coefficientDegree (G : GateLibrary) : ℚ :=
  Module.finrank ℚ (normalizedCoefficientField (tensorSquareLibrary G))

/-- A primitive scalar on the actual invariant slice bounds its prime
using the checked source field. The slice need not descend to that field. -/
private theorem prepared_slice_prime_mem_of_scalar
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (n : ℕ)
    (S : Subrepresentation (CanonicalNativeBulk.physicalRepresentation (preparedLibrary G) n))
    {q : ℚ} (hq : 0 < q)
    (hsmall : 0 < Module.finrank ℂ S.toSubmodule)
    (hlarge : (q/2) * (2:ℚ)^n ≤ (Module.finrank ℂ S.toSubmodule : ℚ))
    {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : IsPrimitiveRoot z p)
    (hscalar : ∃ a : widthGroup (preparedLibrary G) n, S.toRepresentation a = z • 1) :
    p ∈ scalarPrimeCandidates (coefficientDegree G) q := by
  let G' := preparedLibrary G
  let F := normalizedCoefficientField (tensorSquareLibrary G)
  let Δ := normalizedFieldWidthGroup (tensorSquareLibrary G) n
  let : Finite Δ := normalizedFieldWidthGroup_finite _ _
    ((TensorProjectiveReflection.allWidthsProjectivelyFinite_tensorSquareLibrary_iff G).mpr hf n)
  let e : EuclideanSpace ℂ (Bits n) ≃ₗ[ℂ] State n := WithLp.linearEquiv 2 ℂ _
  let W := S.toSubmodule.map e.toLinearMap
  have hWdim : Module.finrank ℂ W = Module.finrank ℂ S.toSubmodule :=
    e.finrank_map_eq S.toSubmodule
  have hWpos : 0 < Module.finrank ℂ W := hWdim.symm ▸ hsmall
  obtain ⟨a,ha⟩ := hscalar
  let aF : Δ := (FixedNumberField.widthRepresentation G' n).rangeRestrict a
  have hExt : FixedNumberField.extendUnitHom F n aF.val = a.val :=
    FixedNumberField.extendUnit_widthRepresentation G' n a
  have hMat : ((aF : Matrix.GeneralLinearGroup (Bits n) F) : Matrix (Bits n) (Bits n) F).map
      (algebraMap F ℂ) = (a.val : QubitMatrix n) :=
    congrArg (fun u : AmbientGroup n => (u : QubitMatrix n)) hExt
  have hF : ∀ w : W,
      ((((aF : Matrix.GeneralLinearGroup (Bits n) F) : Matrix (Bits n) (Bits n) F).map
        (algebraMap F ℂ)).mulVecLin) (w : State n) = z • (w : State n) := by
    intro w
    obtain ⟨x,hx,hxw⟩ := w.property
    change e x = (w : State n) at hxw
    have h := congrArg (fun A : Module.End ℂ S.toSubmodule => (A ⟨x,hx⟩).val) ha
    change CanonicalNativeBulk.physicalRepresentation G' n a x = z • x at h
    have he := congrArg e h
    rw [map_smul] at he
    rw [hMat,← hxw]
    exact he
  have hscalarBound := scalar_prime_bound_of_primitive_witness Δ W hp hz hWpos ⟨aF,hF⟩
  have hsize : (q/2) * (Fintype.card (Bits n) : ℚ) ≤ (Module.finrank ℂ W : ℚ) := by
    simpa only [hWdim,Bits,Bit,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
      using hlarge
  apply (mem_scalarPrimeCandidates _ _ _).2
  exact ⟨hp,prime_bound_of_dimension_ratio hp.one_lt.le
    (by exact_mod_cast Fintype.card_pos (α := Bits n)) (by exact_mod_cast hWpos)
    hq hsize hscalarBound⟩

private theorem prepared_slice_pairing_prime_mem
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (n : ℕ)
    (S : Subrepresentation (CanonicalNativeBulk.physicalRepresentation (preparedLibrary G) n))
    {q : ℚ} (hq : 0 < q) (hsmall : 0 < Module.finrank ℂ S.toSubmodule)
    (hlarge : (q/2) * (2:ℚ)^n ≤ (Module.finrank ℂ S.toSubmodule : ℚ))
    {P : Type} [CommGroup P] {p : ℕ} (hp : p.Prime)
    (D : SectorPairingData
      (MultiplicityBellForms.representation (nativeSliceRepresentation S)) P p) :
    p ∈ scalarPrimeCandidates (coefficientDegree G) q := by
  let G' := preparedLibrary G
  let E := NativeIrreducibleCoordinateTransport.coordinateEquiv S.toRepresentation
    (NativeIrreducibleCoordinateTransport.subrepresentation_unitary
      (CanonicalNativeBulk.physicalRepresentation G' n)
      (CanonicalNativeBulk.physicalRepresentation_isUnitary G' n) S) (sliceBasis S)
  let : Nontrivial S.toSubmodule := Module.nontrivial_of_finrank_pos hsmall
  let : Nontrivial (SliceIndex S → ℂ) := E.toLinearEquiv.symm.injective.nontrivial
  obtain ⟨z,hz,a,ha⟩ := D.exists_primitive_scalar hp
  apply prepared_slice_prime_mem_of_scalar G hf n S hq hsmall hlarge hp hz
  refine ⟨a,?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := E.toLinearEquiv.surjective y
  have h := congrArg (fun T => T x) (E.toIntertwiningMap.isIntertwining' a)
  change E ((MultiplicityBellForms.representation (nativeSliceRepresentation S)) a x) =
    S.toRepresentation a (E x) at h
  rw [ha] at h
  change S.toRepresentation a (E x) = (z:ℂ) • E x
  simpa only [LinearMap.smul_apply,Module.End.one_apply,map_smul] using h.symm

private theorem eventually_width_add_one_lt_exp_mul {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 < c * (2 : ℝ)^n := by
  have hBound := (isLittleO_coe_const_pow_of_one_lt (R := ℝ)
    (by norm_num : 1 < (2 : ℝ))).bound (show 0 < c / 4 by positivity)
  filter_upwards [hBound, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have hn₁' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hPower : 0 < (2 : ℝ)^n := by positivity
  have hLinear : (n : ℝ) ≤ (c / 4) * (2 : ℝ)^n := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_of_nonneg hPower.le] using hn
  calc
    (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    _ ≤ 2 * ((c / 4) * (2 : ℝ)^n) := mul_le_mul_of_nonneg_left hLinear (by norm_num)
    _ = (c / 2) * (2 : ℝ)^n := by ring
    _ < c * (2 : ℝ)^n := mul_lt_mul_of_pos_right (by linarith) hPower

/-- A sufficiently large actual invariant slice still sees the literal
alternating wire permutations after projectivization. -/
private theorem physical_slice_bigWireAlternating
    (G : GateLibrary) (n : ℕ) (hn : wireAlternatingCutoff ≤ n)
    (S : Subrepresentation (CanonicalNativeBulk.physicalRepresentation G n))
    (hd : n + 1 < Module.finrank ℂ S.toSubmodule) :
    BigWireAlternating (sectorImage (matrixUnitHom (nativeSliceRepresentation S))) := by
  let A := nativeSliceRepresentation S
  let U := matrixUnitHom A
  let wire := NativePhysicalWireAlternatingFaithful.widthGroupWirePermutation G n
  let E := NativeIrreducibleCoordinateTransport.coordinateEquiv S.toRepresentation
    (NativeIrreducibleCoordinateTransport.subrepresentation_unitary
      (CanonicalNativeBulk.physicalRepresentation G n)
      (CanonicalNativeBulk.physicalRepresentation_isUnitary G n) S) (sliceBasis S)
  let e : EuclideanSpace ℂ (Bits n) ≃ₗ[ℂ] State n := WithLp.linearEquiv 2 ℂ _
  let J : (SliceIndex S → ℂ) →ₗ[ℂ] State n :=
    e.toLinearMap.comp (S.toSubmodule.subtype.comp E.toLinearEquiv.toLinearMap)
  have hJ : Function.Injective J :=
    e.injective.comp (Subtype.val_injective.comp E.toLinearEquiv.injective)
  have hEquiv (p : Equiv.Perm (Fin n)) (x : SliceIndex S → ℂ) :
      J ((U (wire p)).val *ᵥ x) = applyMatrix (physicalPermutation p) (J x) := by
    have h := congrArg (fun T => (T x : S.toSubmodule).val)
      (E.toIntertwiningMap.isIntertwining' (wire p))
    change (E ((A (wire p)).val *ᵥ x)).val =
      (physicalPermutation p).toEuclideanLin (E x).val at h
    exact congrArg e h
  have hd' : n + 1 < Fintype.card (SliceIndex S) := by
    simpa only [SliceIndex, Fintype.card_fin] using hd
  have hf := NativePhysicalWireAlternatingFaithful.projective_physical_alternating_injective
    (le_trans (by norm_num [wireAlternatingCutoff]) hn) U wire J hJ hEquiv hd'
  let a := wire.comp (alternatingGroup (Fin n)).subtype
  exact bigWireAlternating_of_injective_wire hn
    (NativePhysicalWireAlternatingFaithful.projectiveWireAlternatingInRange U a)
    (NativePhysicalWireAlternatingFaithful.projectiveWireAlternatingInRange_injective U a hf)

/-- Precomposition by a genuine type equivalence identifies the two
actual bulk Hom carriers. -/
private def intertwiningDomainEquiv
    {L V W H : Type} [Group L] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup H] [Module ℂ H]
    {ρ : Representation ℂ L V} {τ : Representation ℂ L W}
    (e : Representation.Equiv ρ τ) (σ : Representation ℂ L H) :
    IntertwiningMap τ σ ≃ₗ[ℂ] IntertwiningMap ρ σ where
  toFun f := f.comp e.toIntertwiningMap
  invFun f := f.comp e.symm.toIntertwiningMap
  left_inv f := by
    ext x
    change f (e (e.symm x)) = f x
    rw [Representation.Equiv.apply_symm_apply]
  right_inv f := by
    ext x
    change f (e.symm (e x)) = f x
    rw [Representation.Equiv.symm_apply_apply]
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

/-- A finite prime set independent of width and unary character follows
from the actual prepared tower and the finite local classification.
The only arithmetic bound on exceptional degrees is the maximum of the
three explicit lists. -/
theorem prepared_residual_bulk_numeric_of_local_moment_classification_above
    {cutoff : ℕ} (classification : LocalFourthMomentClassificationAbove cutoff)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ < Real.log 2) :
    let G' := preparedLibrary G
    let hf' := preparedFinite G hf
    let hm' := preparedNonmonomial G hm
    let he' := preparedLibrary_hasExactUnaryCharacters G
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
      ResidualBulkNumeric G' hf' hm' he' κ P (max (cutoff : ℝ) 1333) := by
  let G' := preparedLibrary G
  let hf' := preparedFinite G hf
  let hm' := preparedNonmonomial G hm
  let he' := preparedLibrary_hasExactUnaryCharacters G
  let L := characterLift G' hf' hm'
  let τ := typeRepresentation L
  let source := sourceHypotheses G' hf' hm' he'
  obtain ⟨c,hc,hLower⟩ := source.uniform_allowed_bulk_lower_bound κ hκ2 τ
  obtain ⟨q,hq,hqc⟩ := exists_rat_btwn hc
  have hqPos : (0:ℚ) < q := by exact_mod_cast hq
  let primes := scalarPrimeCandidates (coefficientDegree G) q
  have hNumeric : ∀ᶠ n : ℕ in atTop, ∀ i : TypeIndex L, AllowedAt (τ i) n →
      NumericDegreeAlternatives primes (max (cutoff : ℝ) 1333)
        (Module.finrank ℂ (IntertwiningMap (τ i) (bulkLift G' hf' hm' he' κ n)) : ℝ) := by
    filter_upwards [hLower, prepared_multiplicity_moments G hf hp hm κ hκ0 hκ2 τ,
      eventually_width_add_one_lt_exp_mul hc, eventually_ge_atTop wireAlternatingCutoff]
      with n hn hMoment hGrowth hWidth
    letI : Finite (widthGroup G' n) := prepared_widthGroup_finite G hf n
    letI : Fintype (widthGroup G' n) := Fintype.ofFinite _
    intro i hi
    let : Nontrivial (Carrier L i) := IsSimpleModule.nontrivial ℂ[L] (τ i).asModule
    obtain ⟨v,hv⟩ := exists_ne (0 : Carrier L i)
    let S := physicalSlice G' hf' hm' he' κ (τ i) n v
    let d := Module.finrank ℂ S.toSubmodule
    have hd : d = Module.finrank ℂ (IntertwiningMap (τ i) (bulkLift G' hf' hm' he' κ n)) :=
      (physicalSliceEquiv G' hf' hm' he' κ (τ i) n hv).toLinearEquiv.finrank_eq.symm
    rw [← hd]
    by_cases hsmall : cutoff ≤ d ∧ 5 ≤ d
    swap
    · refine Or.inl ?_
      by_cases hd : d < cutoff
      · exact (by exact_mod_cast hd.le : (d : ℝ) ≤ cutoff).trans (le_max_left _ _)
      · exact (by exact_mod_cast (show d ≤ 1333 by omega) : (d : ℝ) ≤ 1333).trans (le_max_right _ _)
    have hReal : (↑q / 2 : ℝ) * (2:ℝ)^n ≤ (d:ℝ) := by
      rw [hd]
      exact (mul_le_mul_of_nonneg_right (show (↑q / 2 : ℝ) ≤ c by linarith)
        (by positivity : 0 ≤ (2:ℝ)^n)).trans (hn i hi)
    have hlarge : (q/2) * (2:ℚ)^n ≤ (d:ℚ) := by exact_mod_cast hReal
    have hDimReal : (n : ℝ) + 1 < (d : ℝ) := by
      rw [hd]
      exact hGrowth.trans_le (hn i hi)
    have hDim : n + 1 < d := by exact_mod_cast hDimReal
    let A := nativeSliceRepresentation S
    have hAlt : BigWireAlternating (sectorImage (matrixUnitHom A)) :=
      physical_slice_bigWireAlternating G' n hWidth S hDim
    obtain ⟨_,hM⟩ := hMoment i hi v hv
    have hLocal : ∃ kind : NumericalRepresentationType, LocalDegreeWithPairing kind A := by
      rcases hM with h | ⟨h,hForm⟩
      · exact ⟨.unitary,classification.unitary A hsmall.1 hAlt h⟩
      · rcases classification.form A hsmall.1 hAlt h hForm with h | h
        · exact ⟨.orthogonal,h⟩
        · exact ⟨.symplectic,h⟩
    obtain ⟨kind,hClass⟩ := hLocal
    have hNumber : NumericDegreeAlternatives primes 1333 (d : ℝ) := by
      apply hClass.toNumeric
      intro P _ p hp' D
      exact prepared_slice_pairing_prime_mem G hf n S hqPos (by omega : 0 < d) hlarge hp' D
    rcases hNumber with hbounded | hNumber
    · exact Or.inl (hbounded.trans (le_max_right _ _))
    · exact Or.inr hNumber
  refine ⟨primes,scalarPrimeCandidates_prime _ _,?_⟩
  intro V _ _ _ σ _
  obtain ⟨i,⟨E⟩⟩ := typeRepresentation_complete L σ
  filter_upwards [hNumeric] with n hn
  intro ha
  have hi : AllowedAt (τ i) n :=
    BulkMultiplicityOccurrence.allowedAt_of_injective_intertwiner (τ i) σ ha
      E.toIntertwiningMap E.toLinearEquiv.injective
  change NumericDegreeAlternatives primes (max (cutoff : ℝ) 1333)
    (Module.finrank ℂ (IntertwiningMap σ (bulkLift G' hf' hm' he' κ n)) : ℝ)
  rw [(intertwiningDomainEquiv E (bulkLift G' hf' hm' he' κ n)).finrank_eq]
  exact hn i hi

theorem prepared_residual_bulk_numeric_of_local_moment_classification
    (classification : LocalFourthMomentClassification)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ < Real.log 2) :
    let G' := preparedLibrary G
    let hf' := preparedFinite G hf
    let hm' := preparedNonmonomial G hm
    let he' := preparedLibrary_hasExactUnaryCharacters G
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
      ResidualBulkNumeric G' hf' hm' he' κ P 1333 := by
  simpa only [Nat.cast_ofNat,max_eq_right (by norm_num : (5:ℝ) ≤ 1333)] using
    prepared_residual_bulk_numeric_of_local_moment_classification_above classification G hf hp hm κ hκ0 hκ2

end
end AdditiveDichotomyRebuild.NativeResidualBulkNumericFromMoments
