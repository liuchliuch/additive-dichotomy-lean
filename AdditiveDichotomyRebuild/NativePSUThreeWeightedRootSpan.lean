import AdditiveDichotomyRebuild.NativePSUThreeWeightedRootCharacters

/-! Opposite-root scalars make the selected weighted families
orthogonal. A single family forms a set of lines permuted by the
actual socle preimage. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag NativeResidualAlmostSimple
open NativeClassTwoOperatorSystemRepresentatives NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open Module Representation
open scoped Matrix BigOperators ComplexOrder

noncomputable section
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

variable {G K ι : Type} [Group G] [Field K] [Fintype ι] [DecidableEq ι] {p f : ℕ} [CharP K p]
variable (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (h : UnitaryFieldData p f K)
variable (e : A.simpleSubgroup ≃* hypPSU h 1 1)
variable (hc : Nat.Coprime p (Nat.card (socleLiftProjection A).ker))
variable (v : h.traceZero) [Fintype h.fixedField]
variable (ρ : G →* Matrix.unitaryGroup ι ℂ)

private theorem weighted_trace_conj (g : G) (M N : Mat ι) :
    let S := conjugationRepresentation (matrixUnitHom ρ) g
    Matrix.trace (S M * (S N)ᴴ)=Matrix.trace (M*Nᴴ) := by
  let u := matrixUnitHom ρ g
  have hu : (↑u⁻¹:Mat ι)=(u:Mat ι)ᴴ := rfl
  have hs : ((u:Mat ι)*N*(↑u⁻¹:Mat ι))ᴴ=(u:Mat ι)*Nᴴ*(↑u⁻¹:Mat ι) := by
    rw [hu]
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  change Matrix.trace (((u:Mat ι)*M*(↑u⁻¹:Mat ι))*
    ((u:Mat ι)*N*(↑u⁻¹:Mat ι))ᴴ)=_
  rw [hs]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (↑u⁻¹:Mat ι) (u:Mat ι) (Nᴴ*(↑u⁻¹:Mat ι)),Units.inv_mul,Matrix.one_mul]
  simpa only [Matrix.mul_assoc] using Matrix.trace_units_conj u (M*Nᴴ)

private theorem weighted_gram_ne_character
    (η ν : MulChar h.fixedField ℂ) (x y : UnitaryThreePoint h) (g : G)
    (c d : h.fixedFieldˣ)
    (hη : conjugationRepresentation (matrixUnitHom ρ) g (psuThreeWeightedRoot A h e hc v ρ η x) =
      (η c)⁻¹ • psuThreeWeightedRoot A h e hc v ρ η x)
    (hν : conjugationRepresentation (matrixUnitHom ρ) g (psuThreeWeightedRoot A h e hc v ρ ν y) =
      (ν d)⁻¹ • psuThreeWeightedRoot A h e hc v ρ ν y)
    (hne : η c ≠ ν d) :
    Matrix.trace (psuThreeWeightedRoot A h e hc v ρ η x*
      (psuThreeWeightedRoot A h e hc v ρ ν y)ᴴ)=0 := by
  let M := psuThreeWeightedRoot A h e hc v ρ η x
  let N := psuThreeWeightedRoot A h e hc v ρ ν y
  have h := weighted_trace_conj ρ g M N
  dsimp only at h
  change Matrix.trace (conjugationRepresentation (matrixUnitHom ρ) g M*
    (conjugationRepresentation (matrixUnitHom ρ) g N)ᴴ)=_ at h
  rw [show conjugationRepresentation (matrixUnitHom ρ) g M=(η c)⁻¹ • M from hη,
    show conjugationRepresentation (matrixUnitHom ρ) g N=(ν d)⁻¹ • N from hν,
    Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,
    smul_eq_mul] at h
  have hd : star ((ν d)⁻¹)=ν d := by
    rw [star_inv₀,MulChar.star_apply',MulChar.inv_apply_eq_inv',inv_inv]
  rw [hd] at h
  have hηnz : η c ≠ 0 := MulChar.apply_ne_zero_iff.mpr c.isUnit
  have he : (η c)⁻¹*ν d ≠ 1 := by
    intro he
    apply hne
    simpa only [mul_one] using ((inv_mul_eq_iff_eq_mul₀ hηnz).mp he).symm
  change Matrix.trace (M*Nᴴ)=0
  exact (mul_eq_zero.mp (show ((η c)⁻¹*ν d-1)*Matrix.trace (M*Nᴴ)=0 by
    linear_combination h)).resolve_left (sub_ne_zero.mpr he)

private theorem exists_different_unit_character {F : Type*} [Field F]
    {η ν : MulChar F ℂ} (hne : η ≠ ν) :
    ∃ c : Fˣ, η c ≠ ν c := by
  classical
  by_contra! he
  exact hne (MulChar.ext he)

private theorem weighted_gram_zero_distinct
    {η ν : MulChar h.fixedField ℂ} {x y : UnitaryThreePoint h}
    (hη : η ≠ ν ∨ x ≠ y) (hr : η ≠ ν⁻¹) :
    Matrix.trace (psuThreeWeightedRoot A h e hc v ρ η x*
      (psuThreeWeightedRoot A h e hc v ρ ν y)ᴴ)=0 := by
  classical
  by_cases hxy : x=y
  · subst y
    obtain ⟨c,hc'⟩ := exists_different_unit_character (hη.resolve_right (not_not.mpr rfl))
    obtain ⟨g,hg⟩ := psuThreeFixedRootRepresented_same_scale A h e hc v x c
    exact weighted_gram_ne_character A h e hc v ρ η ν x x g.val c c
      (psuThreeWeightedRoot_covariant A h e hc v ρ η g.val x x c hg)
      (psuThreeWeightedRoot_covariant A h e hc v ρ ν g.val x x c hg) hc'
  · obtain ⟨c,hc'⟩ := exists_different_unit_character hr
    have hc'' : η c ≠ ν (↑c⁻¹ : h.fixedField) := by
      rw [Units.val_inv_eq_inv_val,←MulChar.inv_apply' ν (c:h.fixedField)]
      exact hc'
    obtain ⟨T,hTx,hTy⟩ := psuThreeFixedRoot_opposite_scalars h v x y hxy c
    obtain ⟨g,hg⟩ := unitaryThreeSocleProjection_surjective A h e T
    exact weighted_gram_ne_character A h e hc v ρ η ν x y g.val c c⁻¹
      (psuThreeWeightedRoot_covariant A h e hc v ρ η g.val x x c
        (psuThreeFixedRootRepresented_conj A h e hc v g x x c (by simpa only [hg] using hTx)))
      (psuThreeWeightedRoot_covariant A h e hc v ρ ν g.val y y c⁻¹
        (psuThreeFixedRootRepresented_conj A h e hc v g y y c⁻¹ (by simpa only [hg] using hTy))) hc''

theorem psuThree_weighted_point_finrank_lower
    (hρ : Function.Injective ρ) (hv : v ≠ 0) {I : Type} [Fintype I] [Fintype (UnitaryThreePoint h)]
    (η : I → MulChar h.fixedField ℂ) (hη : ∀ i, η i ≠ 1)
    (hi : Function.Injective η) (hr : ∀ i j, η i ≠ (η j)⁻¹)
    (W : Submodule ℂ (Mat ι)) (hW : ∀ i x, psuThreeWeightedRoot A h e hc v ρ (η i) x ∈ W) :
    Fintype.card I*Fintype.card (UnitaryThreePoint h) ≤ finrank ℂ W := by
  classical
  let X := UnitaryThreePoint h
  let L (z : I×X) : W := ⟨psuThreeWeightedRoot A h e hc v ρ (η z.1) z.2,hW z.1 z.2⟩
  have hli : LinearIndependent ℂ L := by
    apply Fintype.linearIndependent_iff.mpr
    intro t ht z
    have hsum : (∑ y : I×X, t y • (L y).val)=0 := by
      simpa only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero]
        using congrArg Subtype.val ht
    let M (x y : I×X) := Matrix.trace ((L x).val*((L y).val)ᴴ)
    have he := congrArg (fun N : Mat ι => Matrix.trace (N*((L z).val)ᴴ)) hsum
    simp only [Finset.sum_mul,zero_mul,Matrix.trace_sum,Matrix.trace_zero,
      Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at he
    change (∑ y : I×X, t y*M y z)=0 at he
    have hdiag : M z z ≠ 0 := by
      intro hz
      exact psuThreeWeightedRoot_ne_zero A h e hc v ρ hρ hv (η z.1) (hη z.1) z.2
        (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hz)
    rw [Finset.sum_eq_single z] at he
    · exact (mul_eq_zero.mp he).resolve_right hdiag
    · intro y _ hy
      have hne : η y.1 ≠ η z.1 ∨ y.2 ≠ z.2 := by
        by_contra! hp
        exact hy (Prod.ext (hi hp.1) hp.2)
      rw [show M y z=0 from weighted_gram_zero_distinct A h e hc v ρ hne (hr _ _),mul_zero]
    · simp
  simpa only [Fintype.card_prod] using hli.fintype_card_le_finrank

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
