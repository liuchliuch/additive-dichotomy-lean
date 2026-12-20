import AdditiveDichotomyRebuild.NativeUnaryBootstrapAssembly
import AdditiveDichotomyRebuild.NativeIrreducibleSliceCoordinates

/-!
# The second native bulk commutant with actual finite-lift indices

Projective representatives and the constructed special-unitary lift generate
the same source span. Every generator commutes on the actual invariant bulk,
so the native supported spanning theorem yields an equality there.
-/
namespace AdditiveDichotomyRebuild.NativeFiniteLiftSecondBulkSpan

open GateSemantics ProjectiveTower UnarySymmetryGroups TensorSquareReduction
open UnaryCharacterExactification NativeFiniteUnaryLift ResidualNativeSourceSpan
open CanonicalNativeBulk NativeBulkCoordinates NativeIrreducibleSliceCoordinates
open NativeBellCharacterBridge NativeBellMultiplicityAdapter
open MultiplicitySliceCompression DesignCommutantGenerators
open Filter
open scoped Topology Matrix Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The literal tensor powers of members of the constructed finite lift. -/
def liftPower (G : GateLibrary) (n : ℕ) (a : lift G) : QubitMatrix n :=
  tensorPower (UnarySymmetryGroups.matrix a.val) n

theorem hPower_eq_smul_liftPower (G : GateLibrary) (n : ℕ) (q : H G) :
    ∃ a : lift G, ∃ c : ℂ, c ≠ 0 ∧ hPower G n q = c • liftPower G n a := by
  have hq : (q : PU2) ∈ (lift G).map projectivize := by
    rw [lift_projective_image]
    exact q.property
  obtain ⟨a, ha, he⟩ := Subgroup.mem_map.mp hq
  obtain ⟨z, hz, hm⟩ := (projectivize_eq_iff a (representative G q)).mp
    (he.trans (projectivize_representative G q).symm)
  refine ⟨⟨a, ha⟩, z ^ n, pow_ne_zero n hz, ?_⟩
  change tensorPower (UnarySymmetryGroups.matrix (representative G q)) n = _
  rw [hm, tensorPower_smul]
  rfl

theorem liftPower_eq_smul_hPower (G : GateLibrary) (n : ℕ) (a : lift G) :
    ∃ q : H G, ∃ c : ℂ, c ≠ 0 ∧ liftPower G n a = c • hPower G n q := by
  have ha : projectivize a.val ∈ H G := by
    rw [← lift_projective_image]
    exact Subgroup.mem_map.mpr ⟨a.val, a.property, rfl⟩
  let q : H G := ⟨projectivize a.val, ha⟩
  obtain ⟨z, hz, hm⟩ := (projectivize_eq_iff (representative G q) a.val).mp
    (projectivize_representative G q)
  refine ⟨q, z ^ n, pow_ne_zero n hz, ?_⟩
  change tensorPower (UnarySymmetryGroups.matrix a.val) n = _
  rw [hm, tensorPower_smul]
  rfl

/-- A scalar cover of one unary family induces inclusion of all three
literal two-replica source families. -/
theorem source_span_le_of_scalar_cover
    {r α β δ : Type*} [Fintype r] [DecidableEq r]
    (A : α → Matrix r r ℂ) (B : β → Matrix r r ℂ) (b : δ → PairVector r)
    (hAB : ∀ a, ∃ d : β, ∃ c : ℂ, A a = c • B d) :
    Submodule.span ℂ (Set.range (sourceGenerator A b)) ≤
      Submodule.span ℂ (Set.range (sourceGenerator B b)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨((⟨a, a'⟩ | ⟨a, a'⟩) | ⟨i, j⟩), rfl⟩
  · obtain ⟨d, c, ha⟩ := hAB a
    obtain ⟨d', c', ha'⟩ := hAB a'
    change A a ⊗ₖ A a' ∈ _
    rw [ha, ha', Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (Sum.inl (d, d')), rfl⟩)
  · obtain ⟨d, c, ha⟩ := hAB a
    obtain ⟨d', c', ha'⟩ := hAB a'
    change (A a ⊗ₖ A a') * flipMatrix ∈ _
    rw [ha, ha', Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (Sum.inr (d, d')), rfl⟩)
  · exact Submodule.subset_span ⟨Sum.inr (i, j), rfl⟩

/-- Compression preserves the exact source span while changing the index
from chosen H-representatives to the actual finite unary lift. -/
theorem compressed_H_source_span_eq_lift
    {v : Type*} [Fintype v] [DecidableEq v]
    (G : GateLibrary) (n : ℕ) (K : Matrix (Bits n) v ℂ) :
    Submodule.span ℂ (Set.range (sourceGenerator
      (fun q => compress K (hPower G n q)) (bulkBellVector (G := G) K))) =
    Submodule.span ℂ (Set.range (sourceGenerator
      (fun a => compress K (liftPower G n a)) (bulkBellVector (G := G) K))) := by
  apply le_antisymm
  · apply source_span_le_of_scalar_cover
    intro q
    obtain ⟨a, c, _, hc⟩ := hPower_eq_smul_liftPower G n q
    exact ⟨a, c, by rw [hc, map_smul]⟩
  · apply source_span_le_of_scalar_cover
    intro a
    obtain ⟨q, c, _, hc⟩ := liftPower_eq_smul_hPower G n a
    exact ⟨q, c, by rw [hc, map_smul]⟩

/-- The first source family commutes with the tensor-square action. -/
theorem kronecker_mem_pairCommutant
    {F v : Type*} [Group F] [Fintype v] [DecidableEq v]
    (ρ : F →* Matrix.unitaryGroup v ℂ) (A B : Matrix v v ℂ)
    (hA : ∀ g, A * (ρ g).val = (ρ g).val * A)
    (hB : ∀ g, B * (ρ g).val = (ρ g).val * B) :
    A ⊗ₖ B ∈ pairCommutant (fun g => (ρ g).val) := by
  intro g
  change (A ⊗ₖ B) * ((ρ g).val ⊗ₖ (ρ g).val) =
    ((ρ g).val ⊗ₖ (ρ g).val) * (A ⊗ₖ B)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA g, hB g]

/-- Mixed outer products with a shared character commute even if either
restricted vector vanishes. -/
theorem outer_mem_pairCommutant
    {F v : Type*} [Group F] [Fintype v] [DecidableEq v]
    (ρ : F →* Matrix.unitaryGroup v ℂ) (ξ : F →* ℂˣ)
    (b c : PairVector v)
    (hb : ∀ g, (tensorSquareMatrix (ρ g).val).mulVec b = (ξ g : ℂ) • b)
    (hc : ∀ g, (tensorSquareMatrix (ρ g).val).mulVec c = (ξ g : ℂ) • c) :
    MultiplicitySliceCompression.outer b c ∈ pairCommutant (fun g => (ρ g).val) := by
  by_cases hbn : b = 0
  · subst b
    have hz : MultiplicitySliceCompression.outer (0 : PairVector v) c = 0 := by
      ext i j
      simp [MultiplicitySliceCompression.outer]
    intro g
    change MultiplicitySliceCompression.outer (0 : PairVector v) c * _ =
      _ * MultiplicitySliceCompression.outer (0 : PairVector v) c
    rw [hz, Matrix.zero_mul, Matrix.mul_zero]
  by_cases hcn : c = 0
  · subst c
    have hz : MultiplicitySliceCompression.outer b (0 : PairVector v) = 0 := by
      ext i j
      simp [MultiplicitySliceCompression.outer]
    intro g
    change MultiplicitySliceCompression.outer b (0 : PairVector v) * _ =
      _ * MultiplicitySliceCompression.outer b (0 : PairVector v)
    rw [hz, Matrix.zero_mul, Matrix.mul_zero]
  intro g
  have hu : GateSemantics.IsUnitary (tensorSquareMatrix (ρ g).val) := by
    constructor
    · exact tensorSquareMatrix_left_unitary _ (ρ g).property.1
    · have hu' : (ρ g).val * (ρ g).val.conjTranspose = 1 := (ρ g).property.2
      rw [← tensorSquareMatrix_conjTranspose, ← tensorSquareMatrix_mul,
        hu', tensorSquareMatrix_one]
  have hphase := SingularUnarySolutions.unitary_eigenphase hu hbn (hb g)
  exact ((SingularUnarySolutions.unitary_commutes_outer_iff hu hbn hcn).mpr
    ⟨(ξ g : ℂ), hphase, hb g, hc g⟩).symm

/-- Every finite-lift/Bell generator is in the genuine restricted
second commutant. This is the reverse inclusion to the analytic span. -/
theorem lift_source_span_le_pairCommutant
    {v : Type*} [Fintype v] [DecidableEq v]
    (G : GateLibrary) (hexact : HasExactUnaryCharacters G) (n : ℕ)
    (ρ : widthGroup G n →* Matrix.unitaryGroup v ℂ)
    (K : Matrix (Bits n) v ℂ)
    (hK : ∀ u, (widthUnitaryRepresentation G n u).val * K = K * (ρ u).val) :
    Submodule.span ℂ (Set.range (sourceGenerator
      (fun a => compress K (liftPower G n a)) (bulkBellVector (G := G) K))) ≤
      pairCommutant (fun u => (ρ u).val) := by
  have hA : ∀ a : lift G, ∀ u,
      compress K (liftPower G n a) * (ρ u).val = (ρ u).val * compress K (liftPower G n a) := by
    intro a
    apply compress_commutes_of_intertwines (widthUnitaryRepresentation G n) ρ K hK
    exact fun u => (lift_width_commutes hexact n a u).symm
  obtain ⟨ξ, hξ⟩ := exists_common_bulkCharacter G hexact n ρ K hK
  apply Submodule.span_le.mpr
  rintro _ ⟨((⟨a, b⟩ | ⟨a, b⟩) | ⟨i, j⟩), rfl⟩
  · exact kronecker_mem_pairCommutant ρ _ _ (hA a) (hA b)
  · have hk := kronecker_mem_pairCommutant ρ _ _ (hA a) (hA b)
    intro u
    change (_ * flipMatrix) * tensorSquareMatrix (ρ u).val = _
    rw [Matrix.mul_assoc, flip_commutes, ← Matrix.mul_assoc, hk u, Matrix.mul_assoc]
    rfl
  · exact outer_mem_pairCommutant ρ ξ _ _ (hξ i) (hξ j)

/-- The original supported native spanning theorem, now as equality with
the literal finite-lift source family on the same canonical bulk. -/
theorem canonical_native_bulk_lift_span
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n in atTop, ∀ (v : Type) [Fintype v] [DecidableEq v]
      (ρ : widthGroup G n →* Matrix.unitaryGroup v ℂ) (K : Matrix (Bits n) v ℂ),
      K.conjTranspose * K = 1 →
      (∀ u, (widthUnitaryRepresentation G n u).val * K = K * (ρ u).val) →
      K * K.conjTranspose = ActualUnaryBulkExclusion.orthogonalProjectionMatrix (bulk G κ n) →
      pairCommutant (fun u => (ρ u).val) =
        Submodule.span ℂ (Set.range (sourceGenerator
          (fun a => compress K (liftPower G n a)) (bulkBellVector (G := G) K))) := by
  filter_upwards [canonical_native_bulk_source_span G hf hp hm κ hκ] with n hn
  intro v _ _ ρ K hi hK hP
  apply le_antisymm
  · rw [← compressed_H_source_span_eq_lift]
    exact hn v ρ K hi hK hP
  · exact lift_source_span_le_pairCommutant G hexact n ρ K hK

/-- The actual canonical-bulk coordinate action has exactly the finite-L
three-family second commutant. Its isometry, physical range projection and
intertwining are all constructed, rather than supplied. -/
theorem canonical_native_second_bulk_commutant
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n in atTop,
      pairCommutant (fun u => (nativeBulkRepresentation G κ n u).val) =
        Submodule.span ℂ (Set.range (sourceGenerator
          (fun a => compress (bulkMatrix G κ n) (liftPower G n a))
          (bulkBellVector (G := G) (bulkMatrix G κ n)))) := by
  filter_upwards [canonical_native_bulk_lift_span G hf hp hm hexact κ hκ] with n hn
  exact hn (BulkIndex G κ n) (nativeBulkRepresentation G κ n) (bulkMatrix G κ n)
    (bulkMatrix_isometry G κ n) (bulkMatrix_intertwines G κ n) (bulkMatrix_projection G κ n)

end
end AdditiveDichotomyRebuild.NativeFiniteLiftSecondBulkSpan
