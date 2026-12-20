import AdditiveDichotomyRebuild.NativeFusionVisibilityCharacter
import AdditiveDichotomyRebuild.NativeFiniteIrreducibleTypes
import AdditiveDichotomyRebuild.BulkMultiplicityOccurrence
import AdditiveDichotomyRebuild.NativeUnaryBootstrapAssembly

/-! Every allowed gauge type occurs on the original physical space at
large even widths, with the actual determinant-one unary lift. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics Representation Filter
open FiniteCharacterAsymptotics FiniteCharacterMultiplicity BulkMultiplicityOccurrence
open NativeFiniteIrreducibleTypes NativeFusionVisibility
open NativeUnaryBootstrapAssembly ProjectiveTower

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {L : Subgroup U2} [Fintype L]

omit [Fintype L] in
/-- Every scalar in a determinant-one unary lift squares to one. -/
theorem scalar_coefficient_even_pow (hdet : ∀ a : L, (matrix a.val).det = 1)
    {a : L} (ha : a ∈ scalarKernel L) {n : ℕ} (he : Even n) :
    scalarCoefficient a ^ n = 1 := by
  have hs : scalarCoefficient a ^ 2 = 1 := by
    have h := congrArg Matrix.det (scalar_matrix ha)
    rw [hdet a, Matrix.det_smul, Matrix.det_one, mul_one] at h
    simpa only [Bit, Fintype.card_fin] using h.symm
  have hm : n = 2 * (n / 2) := by obtain ⟨j, hj⟩ := he; omega
  rw [hm, pow_mul, hs, one_pow]

omit [Fintype L] in
/-- At even widths the two scalar lifts both act as the identity. -/
theorem physicalGaugeCharacter_even (hdet : ∀ a : L, (matrix a.val).det = 1)
    {n : ℕ} (he : Even n) :
    HasCharacter (scalarKernel L) 1 (physicalRepresentation L n) := by
  intro a
  rw [physicalRepresentation_allowedAt n a.val a.property,
    scalar_coefficient_even_pow hdet a.property he]
  rfl

/-- The actual physical width space contains every simple type of
trivial scalar character, with a single eventual cutoff for all types. -/
theorem eventually_physicalGauge_complete_even (hdet : ∀ a : L, (matrix a.val).det = 1) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ContainsAll (scalarKernel L) 1 (physicalRepresentation L n) := by
  obtain ⟨_, _, N, hN⟩ :=
    uniform_physical_bulk_occurrence_all_types (typeRepresentation L)
      (fun _ => ⊥) (fun _ => ⊤) (fun _ => isCompl_bot_top) 0 0 0
      (Real.log_pos (by norm_num)) (Filter.Eventually.of_forall fun n => by
        have he : (⊥ : Subrepresentation (physicalRepresentation L n)).toSubmodule = ⊥ := rfl
        simp [he])
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn he W _ _ σ _ hσ
  obtain ⟨i, ⟨e⟩⟩ := typeRepresentation_complete L σ
  have ht : AllowedAt (typeRepresentation L i) n := by
    intro a ha
    rw [scalar_coefficient_even_pow hdet ha he, one_smul]
    apply LinearMap.ext
    intro x
    apply e.toLinearEquiv.injective
    have hs : σ a = 1 := by simpa using hσ ⟨a, ha⟩
    have hel := congrArg (fun f : Carrier L i →ₗ[ℂ] W => f x)
      (e.toIntertwiningMap.isIntertwining' a)
    change e (typeRepresentation L i a x) = σ a (e x) at hel
    simpa [hs] using hel
  let S : Subrepresentation (physicalRepresentation L n) := ⊤
  have hnt : Nontrivial ((typeRepresentation L i).IntertwiningMap S.toRepresentation) :=
    (hN n hn i ht).2
  obtain ⟨f, hf⟩ := exists_ne (0 : (typeRepresentation L i).IntertwiningMap S.toRepresentation)
  let j := CompleteMultiplicityTypes.inclusion (physicalRepresentation L n) S
  let g := (j.comp f).comp e.symm.toIntertwiningMap
  refine ⟨g, ?_⟩
  intro hz
  apply hf
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have h := congrArg (fun p : σ.IntertwiningMap (physicalRepresentation L n) => p (e x)) hz
  change (f (e.symm (e x))).val = 0 at h
  rwa [Representation.Equiv.symm_apply_apply] at h

/-- The previous uniform occurrence theorem, applied to the actual
finite determinant-one lift of the original unary symmetry group. -/
theorem eventually_nativeDihedral_gauge (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) :
    ∀ᶠ n : ℕ in atTop, Even n →
      HasCharacter (scalarKernel (characterLift G hf hm)) 1
        (physicalRepresentation (characterLift G hf hm) n) ∧
      ContainsAll (scalarKernel (characterLift G hf hm)) 1
        (physicalRepresentation (characterLift G hf hm) n) := by
  have hdet (a : characterLift G hf hm) : (matrix a.val).det = 1 :=
    a.property.1
  filter_upwards [eventually_physicalGauge_complete_even hdet] with n hn he
  exact ⟨physicalGaugeCharacter_even hdet he, hn he⟩

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
