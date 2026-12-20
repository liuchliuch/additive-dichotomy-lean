import AdditiveDichotomyRebuild.NativeProductRayDihedralCharacters
import AdditiveDichotomyRebuild.NativeProductRayDeficit
import AdditiveDichotomyRebuild.NativeDihedralOriginalModels

/-! A native product ray selects an allowed odd dihedral character with
a positive discarded multiplicity on the original physical progression. -/
namespace AdditiveDichotomyRebuild.NativeProductRayDihedral

open GateSemantics ProjectiveTower HomogeneousRayReflection TensorSquareReduction
open NativeDihedralSocleExtraction NativeProductRayDeficit NativeUnaryBootstrapAssembly
open FiniteCharacterAsymptotics FiniteCharacterMultiplicity Representation Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem six_dvd_lift_card {L : Subgroup U2} [Fintype L]
    (e : projectiveImage L ≃* D3Perm) : 6 ∣ Fintype.card L := by
  have hcard : Nat.card (projectiveImage L) = 6 := by
    rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card]
    decide
  refine ⟨Nat.card (scalarKernel L),?_⟩
  rw [← Nat.card_eq_fintype_card,← scalar_card_mul_projective_card L,hcard,mul_comm]

/-- The original determinant-one lift carries a one-dimensional character
compatible with every stabilizer phase of one physical product ray. -/
theorem native_dihedral_product_ray_character
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)
    (e : UnarySymmetryGroups.K G ≃* D3Perm)
    {v : UnaryState} (hv : CommonHomogeneousEigenray G v) (hvnorm : ‖WithLp.toLp 2 v‖ = 1)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let L := characterLift G hf hm
    let es := nativeDihedralProjectiveEquiv G hf hm he e
    ∃ χ : L →* ℂˣ,
      (∀ a : L, a ∈ rotations es → (χ a : ℂ) = scalarCoefficient (a^3)) ∧
      (∀ a : L, a ∈ scalarKernel L → (χ a : ℂ) = scalarCoefficient a) ∧
      (∀ k : ℕ, (3 + Fintype.card L*k)%6 = 3 ∧
        AllowedAt (unaryCharacterRepresentation χ) (3 + Fintype.card L*k)) ∧
      ∀ᶠ k : ℕ in atTop, 0 < (sourceHypotheses G hf hm he).discardedMultiplicity κ
        (unaryCharacterRepresentation χ) (3 + Fintype.card L*k) := by
  let L := characterLift G hf hm
  let es := nativeDihedralProjectiveEquiv G hf hm he e
  have hdet (a : L) : (matrix a.val).det = 1 := a.property.1
  obtain ⟨χ,hRot,hPhase⟩ := exists_odd_dihedral_character_matching_ray es hdet hv.1
  have hScalar₃ (a : L) (ha : a ∈ scalarKernel L) : (χ a : ℂ) = scalarCoefficient a ^ 3 := by
    apply hPhase a
    rw [scalar_matrix ha,Matrix.smul_mulVec,Matrix.one_mulVec]
  have hScalar (a : L) (ha : a ∈ scalarKernel L) : (χ a : ℂ) = scalarCoefficient a := by
    rw [hScalar₃ a ha,show 3 = 2+1 by decide,pow_add,
      scalar_coefficient_even_pow hdet ha (by decide : Even 2),one_mul,pow_one]
  obtain ⟨u,hu⟩ := six_dvd_lift_card es
  have hAllowed (k : ℕ) : (3 + Fintype.card L*k)%6 = 3 ∧
      AllowedAt (unaryCharacterRepresentation χ) (3 + Fintype.card L*k) := by
    have hn : 3 + Fintype.card L*k = 3 + 6*(u*k) := by rw [hu,mul_assoc]
    constructor
    · rw [hn]
      omega
    · intro a ha
      have hEven : Even (Fintype.card L*k) := ⟨3*(u*k),by rw [hu]; ring⟩
      change (χ a : ℂ) • (1 : Module.End ℂ ℂ) =
        scalarCoefficient a ^ (3+Fintype.card L*k) • LinearMap.id
      rw [pow_add,scalar_coefficient_even_pow hdet ha hEven,mul_one,hScalar₃ a ha]
      rfl
  exact ⟨χ,hRot,hScalar,hAllowed,
    eventually_character_discardedMultiplicity_pos G hf hm he hv hvnorm κ hκ χ 3 hPhase⟩

end
end AdditiveDichotomyRebuild.NativeProductRayDihedral
