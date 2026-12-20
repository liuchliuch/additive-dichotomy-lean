import AdditiveDichotomyRebuild.NativeFiniteLiftBulkDecomposition
import AdditiveDichotomyRebuild.NativeMultiplicitySliceRealization
import AdditiveDichotomyRebuild.NativeWeilSectorSubdirectGraph

/-! At a full-bulk width the allowed multiplicity evaluations span the
whole physical space. This makes the joint projective kernel of the
terminal derived action central in the original width group. -/
namespace AdditiveDichotomyRebuild.NativeWeilActualGaugeKernel

open GateSemantics ProjectiveTower TensorSquareReduction Representation
open NativeUnaryBootstrapAssembly NativeMultiplicityOccurrence CanonicalNativeBulk
open NativeFiniteLiftBulkDecomposition NativeMultiplicitySliceRealization
open NativeWeilFusionCapacity NativeWeilSectorSubdirectGraph
open CFSG.RankThreeCoreUniqueness.Helpers
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
  (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
  (κ : ℝ) (n : ℕ)

private abbrev Slice :=
  Σ i : AllowedTypeIndex G hf hm n, AllowedTypeCarrier G hf hm n i

private abbrev M (s : Slice G hf hm n) :=
  IntertwiningMap (allowedTypeRepresentation G hf hm n s.1) (bulkLift G hf hm hexact κ n)

private abbrev μ (s : Slice G hf hm n) : Representation ℂ (widthGroup G n)
    (M G hf hm hexact κ n s) :=
  multiplicity G hf hm hexact κ (allowedTypeRepresentation G hf hm n s.1) n

private abbrev evaluate (s : Slice G hf hm n) :
    IntertwiningMap (μ G hf hm hexact κ n s) (physicalRepresentation G n) :=
  physicalEvaluation G hf hm hexact κ (allowedTypeRepresentation G hf hm n s.1) n s.2

/-- The full-bulk equality puts every physical vector in the span
of literal evaluations on allowed gauge carriers. -/
theorem physicalEvaluation_span
    (hbulk : bulk G κ n = ⊤) :
    Submodule.span ℂ (⋃ s : Slice G hf hm n, Set.range (evaluate G hf hm hexact κ n s)) = ⊤ := by
  classical
  let P := Submodule.span ℂ
    (⋃ s : Slice G hf hm n, Set.range (evaluate G hf hm hexact κ n s))
  let E := allowedBulkEvaluationEquiv G hf hm hexact κ n
  have hmem (u : AllowedBulkDecompositionSource G hf hm hexact κ n) :
      (E u).val ∈ P := by
    induction u using DirectSum.induction_on with
    | zero =>
      change (E.toLinearMap (0 : AllowedBulkDecompositionSource G hf hm hexact κ n)).val ∈ P
      rw [E.toLinearMap.map_zero]
      exact P.zero_mem
    | of i t =>
      change (E (DirectSum.lof ℂ _ _ i t)).val ∈ P
      induction t using TensorProduct.inductionOn with
      | tmul v f =>
        change (allowedBulkEvaluationEquiv G hf hm hexact κ n
          (DirectSum.lof ℂ _ _ i (v ⊗ₜ[ℂ] f))).val ∈ P
        rw [allowedBulkEvaluationEquiv_lof_tmul]
        exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨⟨i,v⟩,⟨f,rfl⟩⟩)
      | add t u ht hu =>
        simpa only [map_add, Submodule.coe_add] using P.add_mem ht hu
    | add u v hu hv =>
      simpa only [map_add, Submodule.coe_add] using P.add_mem hu hv
  apply top_unique
  intro x _
  have hx : x ∈ bulk G κ n := by rw [hbulk]; exact Submodule.mem_top
  obtain ⟨u,hu⟩ := E.surjective ⟨x,hx⟩
  have hval : (E u).val=x := congrArg Subtype.val hu
  have huMem := hmem u
  rw [hval] at huMem
  exact huMem

/-- The physical action is faithful because width-group elements are
literal complex matrices. -/
theorem physicalRepresentation_injective :
    Function.Injective (physicalRepresentation G n) := by
  intro u v he
  apply Subtype.ext
  apply Units.ext
  exact Matrix.toEuclideanLin.injective he

/-- The three-charge application needs scalar action on each allowed
multiplicity; no scalar constraint across different charges is used. -/
theorem actual_width_center_of_scalar_multiplicities
    (hbulk : bulk G κ n = ⊤) (a : widthGroup G n)
    (ha : ∀ i : AllowedTypeIndex G hf hm n,
      NativeWeilFusionCapacity.projectivize
        (multiplicity G hf hm hexact κ (allowedTypeRepresentation G hf hm n i) n) a = 1) :
    a ∈ Subgroup.center (widthGroup G n) :=
  central_of_projectively_scalar_on_spanning_slices (physicalRepresentation G n)
    (physicalRepresentation_injective G n) (μ G hf hm hexact κ n)
    (evaluate G hf hm hexact κ n) (physicalEvaluation_span G hf hm hexact κ n hbulk)
    a (fun s => ha s.1)

/-- After restricting to the actual terminal derived subgroup, its
joint kernel on the allowed projective multiplicities is still central. -/
theorem terminal_center_of_scalar_multiplicities
    (hbulk : bulk G κ n = ⊤) (a : perfectResidual (widthGroup G n))
    (ha : ∀ i : AllowedTypeIndex G hf hm n,
      NativeWeilFusionCapacity.projectivize
        (multiplicity G hf hm hexact κ (allowedTypeRepresentation G hf hm n i) n) a.val = 1) :
    a ∈ Subgroup.center (perfectResidual (widthGroup G n)) := by
  have h := actual_width_center_of_scalar_multiplicities G hf hm hexact κ n hbulk a.val ha
  apply Subgroup.mem_center_iff.mpr
  intro b
  exact Subtype.ext (Subgroup.mem_center_iff.mp h b.val)

end
end AdditiveDichotomyRebuild.NativeWeilActualGaugeKernel
