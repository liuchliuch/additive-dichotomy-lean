import AdditiveDichotomyRebuild.NativeCFSGExtraspecialAutomorphisms
import AdditiveDichotomyRebuild.NormalizedMultiplicityEvaluation
import AdditiveDichotomyRebuild.NativeNormalClassTwoCliffordFrame

/-! The actual CFSG extraspecial automorphism implementers normalize to
unitaries.  The existing intertwiner Gram theorem supplies Schur scalarity;
positive definiteness fixes the positive scalar.  In a standard Pauli frame
these actual unitaries normalize the physical finite Pauli group. -/
namespace AdditiveDichotomyRebuild.NativeCFSGExtraspecialUnitary
open Representation NativeCFSGExtraspecialAutomorphisms
open NativeExtraspecialOperatorBasis NormalizedMultiplicityEvaluation
open GateSemantics NativeNormalClassTwoCliffordFrame
open NativeNormalClassTwoCliffordFrameNormalizer NativeClassTwoPauliFrame
open NativeClassTwoOperatorSystemPairing NativeCanonicalPauliFrame PauliNormalForm
open scoped commutatorElement ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance euclideanInner (κ : Type*) [Fintype κ] :
    InnerProductSpace ℂ (EuclideanSpace ℂ κ) := PiLp.innerProductSpace (fun _ : κ => ℂ)

variable {P ι : Type*} [Group P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (ρ : P →* Matrix.unitaryGroup ι ℂ)
  [IsIrreducible (MultiplicityBellForms.representation ρ)]

/-- The existing Gram theorem for genuine intertwiners makes the Gram of
an actual automorphism implementer a strictly positive real scalar. -/
theorem implementer_gram_positive {a : MulAut P} (A : (Matrix ι ι ℂ)ˣ)
    (hA : Implements ρ a A) :
    ∃ r : ℝ, 0 < r ∧ (A : Matrix ι ι ℂ).conjTranspose * (A : Matrix ι ι ℂ) =
      (r : ℂ) • (1 : Matrix ι ι ℂ) := by
  let σ := ρ.comp a.toMonoidHom
  let f : Hom σ ρ := ⟨entries.symm (A : Matrix ι ι ℂ), hA⟩
  have hc := gram_eq_inner f f
  change (A : Matrix ι ι ℂ).conjTranspose * (A : Matrix ι ι ℂ) =
    (inner ℂ f f / (Fintype.card ι : ℂ)) • (1 : Matrix ι ι ℂ) at hc
  let c : ℂ := inner ℂ f f / (Fintype.card ι : ℂ)
  have hp : ((A : Matrix ι ι ℂ).conjTranspose * (A : Matrix ι ι ℂ)).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit A.isUnit)
  have hcp : 0 < c := by
    have hd := hp.diag_pos (i := Classical.choice (inferInstance : Nonempty ι))
    simpa only [hc, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hd
  obtain ⟨hr, him⟩ := Complex.pos_iff.mp hcp
  have hre : (c.re : ℂ) = c := by apply Complex.ext <;> simp [← him]
  refine ⟨c.re, hr, ?_⟩
  rw [hre]
  exact hc

/-- Positive scalar normalization of an already constructed implementer.
No polar decomposition or additional positive-factor data is assumed. -/
theorem normalize_implementer {a : MulAut P} (A : (Matrix ι ι ℂ)ˣ)
    (hA : Implements ρ a A) :
    ∃ U : Matrix.unitaryGroup ι ℂ, Implements ρ a (Unitary.toUnits U) ∧
      project (Unitary.toUnits U) = project A := by
  obtain ⟨r, hr, hgram⟩ := implementer_gram_positive ρ A hA
  let s : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  have hs : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
  have hn : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have hscale : star s * s * (r : ℂ) = 1 := by
    dsimp only [s]
    simp only [Complex.ofReal_inv, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← hs]
    field_simp
  have hu : s • (A : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      smul_mul_smul_comm, hgram, smul_smul, hscale, one_smul]
  let U : Matrix.unitaryGroup ι ℂ := ⟨s • (A : Matrix ι ι ℂ), hu⟩
  have hU : Implements ρ a (Unitary.toUnits U) := by
    intro g
    change (s • (A : Matrix ι ι ℂ)) * (ρ g).val =
      (ρ (a g)).val * (s • (A : Matrix ι ι ℂ))
    rw [smul_mul_assoc, mul_smul_comm, hA g]
  exact ⟨U, hU, implementers_project_eq ρ hU hA⟩

variable {p : ℕ} (hP : CFSG.FeitThompson.IsExtraspecial p P) (hf : Function.Injective ρ)

/-- In a faithful irreducible unitary representation of an extraspecial
group, each center-fixing automorphism has a unitary implementer in
the same PGL class as the CFSG implementer. -/
theorem exists_unitary_implementer (a : centerFixingAut P) :
    ∃ U : Matrix.unitaryGroup ι ℂ, Implements ρ a.val (Unitary.toUnits U) ∧
      project (Unitary.toUnits U) = projectiveAction ρ hP hf a :=
  normalize_implementer ρ (implementer ρ hP hf a) (implementer_spec ρ hP hf a)

def unitaryImplementer (a : centerFixingAut P) : Matrix.unitaryGroup ι ℂ :=
  Classical.choose (exists_unitary_implementer ρ hP hf a)

theorem unitaryImplementer_spec (a : centerFixingAut P) :
    Implements ρ a.val (Unitary.toUnits (unitaryImplementer ρ hP hf a)) :=
  (Classical.choose_spec (exists_unitary_implementer ρ hP hf a)).1

theorem unitaryImplementer_project (a : centerFixingAut P) :
    project (Unitary.toUnits (unitaryImplementer ρ hP hf a)) = projectiveAction ρ hP hf a :=
  (Classical.choose_spec (exists_unitary_implementer ρ hP hf a)).2

/-- The unitary acts by the exact original automorphism, without a residual
scalar in the conjugation equation. -/
theorem unitaryImplementer_conjugation (a : centerFixingAut P) (g : P) :
    (unitaryImplementer ρ hP hf a).val * (ρ g).val *
      (unitaryImplementer ρ hP hf a).val.conjTranspose = (ρ (a.val g)).val := by
  have he := unitaryImplementer_spec ρ hP hf a g
  change (unitaryImplementer ρ hP hf a).val * (ρ g).val =
    (ρ (a.val g)).val * (unitaryImplementer ρ hP hf a).val at he
  have hu : (unitaryImplementer ρ hP hf a).val *
      (unitaryImplementer ρ hP hf a).val.conjTranspose = 1 :=
    (unitaryImplementer ρ hP hf a).property.2
  rw [he, mul_assoc, hu, mul_one]

/-- A unitary implementing an actual automorphism normalizes the full
original represented subgroup, with both inclusions supplied by the
automorphism's surjectivity. -/
theorem unitary_implementer_normalizes_range {a : MulAut P}
    (U : Matrix.unitaryGroup ι ℂ) (hU : Implements ρ a (Unitary.toUnits U)) :
    U ∈ Subgroup.normalizer (ρ.range : Set (Matrix.unitaryGroup ι ℂ)) := by
  have hconj (g : P) : MulAut.conj U (ρ g) = ρ (a g) := by
    apply Subtype.ext
    have he := hU g
    change U.val * (ρ g).val = (ρ (a g)).val * U.val at he
    change U.val * (ρ g).val * U.val.conjTranspose = _
    have hu : U.val * U.val.conjTranspose = 1 := U.property.2
    rw [he, mul_assoc, hu, mul_one]
  apply Subgroup.mem_normalizer_iff_conj_image_eq.mpr
  ext u
  constructor
  · rintro ⟨v, ⟨g, rfl⟩, rfl⟩
    exact ⟨a g, (hconj g).symm⟩
  · rintro ⟨g, rfl⟩
    refine ⟨ρ (a.symm g), ⟨a.symm g, rfl⟩, ?_⟩
    rw [hconj, a.apply_symm_apply]

theorem unitaryImplementer_normalizes_range (a : centerFixingAut P) :
    unitaryImplementer ρ hP hf a ∈
      Subgroup.normalizer (ρ.range : Set (Matrix.unitaryGroup ι ℂ)) :=
  unitary_implementer_normalizes_range ρ _ (unitaryImplementer_spec ρ hP hf a)

end

section PhysicalPauliFrame
variable {P : Type*} [Group P] [Fintype P] [DecidableEq P] {n : ℕ}
variable (ρ : P →* Matrix.unitaryGroup (Bits n) ℂ)

omit [Fintype P] [DecidableEq P] in
/-- The exact standard frame identifies the full projective image of the
original representation, including surjectivity onto every Pauli label. -/
theorem framed_projective_range_eq_standard
    (W : Matrix.unitaryGroup (Bits n) ℂ) (e : CentralQuotient P ≃* BinaryLabel n)
    (hframe : ∀ g : P, ∃ c : ℂ, ‖c‖ = 1 ∧
      (ρ g).val = c • (W.val * normalMatrix 1
        (e (QuotientGroup.mk g)).1.bits (e (QuotientGroup.mk g)).2.bits * W.val.conjTranspose)) :
    (framedProjective W ρ).range = projectivePauli (standardSystem n) := by
  have hp (g : P) : framedProjective W ρ g =
      project (standardRepresentative (e (QuotientGroup.mk g))) := by
    obtain ⟨c, hc, he⟩ := hframe g
    have hn : c ≠ 0 := by intro hz; rw [hz, norm_zero] at hc; exact zero_ne_one hc
    have h := framed_phase_equation W ρ g _ _ c he
    apply (project_eq_iff _ _).mpr
    refine ⟨Units.mk0 c hn, ?_⟩
    apply Units.ext
    change (framedRepresentation W ρ g).val =
      (c • (1 : QubitMatrix n)) * normalMatrix 1
        (e (QuotientGroup.mk g)).1.bits (e (QuotientGroup.mk g)).2.bits
    rw [smul_mul_assoc, one_mul]
    exact h
  apply le_antisymm
  · rintro u ⟨g, rfl⟩
    rw [hp]
    exact Subgroup.subset_closure ⟨e (QuotientGroup.mk g), rfl⟩
  · intro u hu
    change u ∈ (projectivePauli (standardSystem n) : Set _) at hu
    rw [projectivePauli_eq_range] at hu
    obtain ⟨q, rfl⟩ := hu
    obtain ⟨r, hr⟩ := e.surjective q
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (Subgroup.center P) r
    refine ⟨g, ?_⟩
    rw [hp]
    change (QuotientGroup.mk g : CentralQuotient P) = r at hg
    rw [hg, hr]
    rfl

variable [IsIrreducible (MultiplicityBellForms.representation ρ)]

/-- Any actual unitary automorphism implementer is Clifford in the same
standard Pauli frame.  Discrete Pauli phases follow from the existing
fourth-power normalizer theorem. -/
theorem unitary_implementer_clifford_of_standard_frame
    (W : Matrix.unitaryGroup (Bits n) ℂ) (e : CentralQuotient P ≃* BinaryLabel n)
    (hframe : ∀ g : P, ∃ c : ℂ, ‖c‖ = 1 ∧
      (ρ g).val = c • (W.val * normalMatrix 1
        (e (QuotientGroup.mk g)).1.bits (e (QuotientGroup.mk g)).2.bits * W.val.conjTranspose))
    {a : MulAut P} (U : Matrix.unitaryGroup (Bits n) ℂ)
    (hU : Implements ρ a (Unitary.toUnits U)) :
    IsCliffordUnitary (W.val.conjTranspose * U.val * W.val) := by
  let ψ : Matrix.unitaryGroup (Bits n) ℂ →* ProjectiveMatrixGroup (Bits n) :=
    project.comp (Unitary.toUnits.comp (MulAut.conj W⁻¹).toMonoidHom)
  have hn : ψ U ∈ Subgroup.normalizer ((ρ.range).map ψ : Set _) := by
    apply Subgroup.le_normalizer_map ψ
    exact ⟨U, unitary_implementer_normalizes_range ρ U hU, rfl⟩
  have himage : ρ.range.map ψ = (framedProjective W ρ).range := by
    rw [← MonoidHom.range_comp]
    rfl
  rw [himage, framed_projective_range_eq_standard ρ W e hframe] at hn
  have hψ : ψ U = project (Unitary.toUnits (W⁻¹ * U * W)) := by
    change project (Unitary.toUnits (W⁻¹ * U * (W⁻¹)⁻¹)) = _
    rw [inv_inv]
  rw [hψ] at hn
  have hC := clifford_of_projective_normalizer (W⁻¹ * U * W) hn
  exact hC

/-- Source endpoint: a faithful irreducible extraspecial 2-group action
internally supplies one physical Pauli frame, and every fixed-center
automorphism has an actual unitary Clifford implementer in that frame. -/
theorem extraspecial_two_automorphisms_clifford
    (hP : CFSG.FeitThompson.IsExtraspecial 2 P) (hf : Function.Injective ρ) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∃ e : CentralQuotient P ≃* BinaryLabel n,
      (∀ g : P, ∃ c : ℂ, ‖c‖ = 1 ∧
        (ρ g).val = c • (W.val * normalMatrix 1
          (e (QuotientGroup.mk g)).1.bits (e (QuotientGroup.mk g)).2.bits * W.val.conjTranspose)) ∧
      ∀ a : centerFixingAut P,
        Implements ρ a.val (Unitary.toUnits (unitaryImplementer ρ hP hf a)) ∧
        project (Unitary.toUnits (unitaryImplementer ρ hP hf a)) = projectiveAction ρ hP hf a ∧
        IsCliffordUnitary (W.val.conjTranspose * (unitaryImplementer ρ hP hf a).val * W.val) := by
  obtain ⟨W, e, hframe⟩ := faithful_irreducible_class_two_standard_frame ρ hf
    hP.commutatorElement_mem_center (fun g => by simpa only [pow_two] using hP.pow_mem_center g)
  refine ⟨W, e, hframe, fun a => ⟨unitaryImplementer_spec ρ hP hf a,
    unitaryImplementer_project ρ hP hf a, ?_⟩⟩
  exact unitary_implementer_clifford_of_standard_frame ρ W e hframe _
    (unitaryImplementer_spec ρ hP hf a)

end PhysicalPauliFrame
end AdditiveDichotomyRebuild.NativeCFSGExtraspecialUnitary
