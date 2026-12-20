import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleDegree
import AdditiveDichotomyRebuild.NativeResidualAlmostSimpleOuter

/-! Projective order constraints from the original fourth moment, with
the genuine simple socle and its outer automorphism group. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open FiniteMomentCommutant NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open NativeResidualMultiTensorCoordinatesLiftProduct NativeResidualAlmostSimpleOuter
open NativeResidualAlmostSimple
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

omit [Fintype G] in
private theorem unitary_hom (ρ : G →* Matrix.unitaryGroup ι ℂ) :
    ∀ g, FiniteFormExtension.IsUnitaryMatrix (matrixUnitHom ρ g : Mat ι) := fun g =>
  ⟨(ρ g).property.1, (ρ g).property.2⟩

private theorem center_le_conjugation_ker [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4) :
    Subgroup.center G ≤ (conjugationRepresentation (matrixUnitHom ρ)).ker := by
  let u := matrixUnitHom ρ
  have : IsIrreducible (matrixRepresentation u) :=
    SmallMomentIrreducibility.isIrreducible_of_fourthMoment_lt_four u
      (fun g => (unitary_hom ρ g).1) hm
  intro z hz
  obtain ⟨c, hc⟩ := irreducible_center_scalar (matrixRepresentation u) ⟨z, hz⟩
  have hmat : (u z : Mat ι) = c • (1 : Mat ι) := by
    apply Matrix.toLin'.injective
    change matrixRepresentation u z = Matrix.toLin' (c • (1 : Mat ι))
    rw [hc, map_smul, Matrix.toLin'_one, Module.End.one_eq_id]
  change conjugationRepresentation u z = 1
  apply LinearMap.ext
  intro A
  change (u z : Mat ι) * A * (↑(u z)⁻¹ : Mat ι) = A
  have hcomm : (u z : Mat ι) * A = A * (u z : Mat ι) := by
    rw [hmat, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  rw [hcomm, mul_assoc]
  simp

/-- The whole matrix conjugation action of the original center quotient. -/
def projectiveConjugation [Nonempty ι] (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4) :
    Representation ℂ (G ⧸ Subgroup.center G) (Mat ι) :=
  QuotientGroup.lift _ (conjugationRepresentation (matrixUnitHom ρ))
    (center_le_conjugation_ker ρ hm)

@[simp] theorem projectiveConjugation_mk [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4) (g : G) :
    projectiveConjugation ρ hm (QuotientGroup.mk' (Subgroup.center G) g) =
      conjugationRepresentation (matrixUnitHom ρ) g := rfl

/-- The projective trace-zero action is formed from the same matrices as
the original trace-zero action. -/
def projectiveTraceZero [Nonempty ι] (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4) :
    Representation ℂ (G ⧸ Subgroup.center G) (TraceZero ι) :=
  QuotientGroup.lift _ (traceZeroSubrepresentation (matrixUnitHom ρ)).toRepresentation
    (by
      intro z hz
      change (traceZeroSubrepresentation (matrixUnitHom ρ)).toRepresentation z = 1
      apply LinearMap.ext
      intro A
      apply Subtype.ext
      change conjugationRepresentation (matrixUnitHom ρ) z A.val = A.val
      have h : conjugationRepresentation (matrixUnitHom ρ) z = 1 :=
        center_le_conjugation_ker ρ hm hz
      rw [h]
      rfl)

private theorem eq_commutant_projectiveTraceZero [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4) :
    commutant (projectiveTraceZero ρ hm) =
      commutant (traceZeroSubrepresentation (matrixUnitHom ρ)).toRepresentation := by
  ext T
  rw [mem_commutant_iff, mem_commutant_iff]
  constructor
  · intro h g
    exact h (QuotientGroup.mk' (Subgroup.center G) g)
  · intro h q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
    exact h g

/-- CFSG's degree-divisibility theorem applied to the actual projective
irreducible trace-zero conjugation action. -/
theorem degree_sq_sub_one_dvd_projective_order
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    Fintype.card ι ^ 2 - 1 ∣ Nat.card (G ⧸ Subgroup.center G) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hm]; norm_num
  let T := (traceZeroSubrepresentation (matrixUnitHom ρ)).toRepresentation
  have : IsIrreducible T := traceZero_irreducible ρ hd hm
  have : Nontrivial (TraceZero ι) := CFSG.FeitThompson.Representation.nontrivial_of_isIrreducible T ‹_›
  have : Nontrivial (traceZeroSubrepresentation (matrixUnitHom ρ)).toSubmodule := ‹Nontrivial (TraceZero ι)›
  let : Fintype (G ⧸ Subgroup.center G) := Fintype.ofFinite _
  have : IsIrreducible (projectiveTraceZero ρ hlt) := by
    apply SmallMomentIrreducibility.isIrreducible_of_finrank_commutant_eq_one
    rw [eq_commutant_projectiveTraceZero]
    exact (SmallMomentIrreducibility.isIrreducible_iff_finrank_commutant_eq_one T).mp ‹_›
  rw [← finrank_traceZero]
  exact CFSG.FeitThompson.Representation.finrank_dvd_card (projectiveTraceZero ρ hlt)

/-- The identity element's contribution to the actual projective average.
The inequality applies to the form cases as well as to moment two. -/
theorem degree_pow_four_le_moment_mul_projective_order [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4) :
    (Fintype.card ι : ℝ) ^ 4 ≤ FiniteMoment.fourthMoment (fun g => (ρ g).val) *
      (Nat.card (G ⧸ Subgroup.center G) : ℝ) := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  let : Fintype (G ⧸ Subgroup.center G) := Fintype.ofFinite _
  let f : (G ⧸ Subgroup.center G) → ℝ := fun q =>
    ((projectiveConjugation ρ hm).character q).re ^ 2
  have hf (g : G) : f (π g) = FiniteMoment.traceFourthWeight (ρ g).val := by
    unfold f
    change ((projectiveConjugation ρ hm).character
      (QuotientGroup.mk' (Subgroup.center G) g)).re ^ 2 = _
    unfold Representation.character
    rw [projectiveConjugation_mk]
    change (LinearMap.trace ℂ (Mat ι) (conjugateLinear (matrixUnitHom ρ g))).re ^ 2 = _
    rw [NativePauliNormalizerTrace.trace_adjoint_action _ (unitary_hom ρ g), Complex.ofReal_re]
    simp only [matrixUnitHom_val, FiniteMoment.traceFourthWeight, ← pow_mul,
      show (2 : ℕ) * 2 = 4 by decide]
  have hmean : FiniteMoment.fourthMoment (fun g => (ρ g).val) = FiniteMoment.finiteMean f := by
    rw [← FiniteMoment.finiteMean_surjective_hom π (QuotientGroup.mk'_surjective _) f]
    exact FiniteMoment.finiteMean_congr (fun g => (hf g).symm)
  have h1 : f 1 = (Fintype.card ι : ℝ) ^ 4 := by
    have he := hf (1 : G)
    rw [map_one, map_one] at he
    simpa only [FiniteMoment.traceFourthWeight, OneMemClass.coe_one, Matrix.trace_one,
      Complex.norm_natCast] using he
  rw [← h1, hmean, FiniteMoment.finiteMean, ← Fintype.card_eq_nat_card,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  classical
  have hn (q : G ⧸ Subgroup.center G) : 0 ≤ f q := sq_nonneg _
  exact Finset.single_le_sum (fun q _ => hn q) (Finset.mem_univ (1 : G ⧸ Subgroup.center G))

/-- The degree condition for the actual almost-simple realization, in a
form usable with a standard CFSG family's order and outer order. -/
theorem degree_sq_sub_one_dvd_socle_outer_product
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) :
    Fintype.card ι ^ 2 - 1 ∣ Nat.card A.simpleSubgroup * Nat.card (Outer A.simpleSubgroup) := by
  apply (degree_sq_sub_one_dvd_projective_order ρ hd hm).trans
  rw [← A.simpleSubgroup.card_mul_index]
  exact Nat.mul_dvd_mul_left _ (index_dvd_card_outer A)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
