import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPrimitiveRootFourier
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormAdjoint
import AdditiveDichotomyRebuild.MultiplicityBellForms
import CFSG.FeitThompson.Representations.CoprimeAbelianWeightDecomposition
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Fourier operators of the actual unitary root subgroup with quadratic weight. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeClassTwoOperatorSystemRepresentatives NativeExtraspecialOperatorBasis
open NativePauliMomentOrbits Multiplicative
open scoped Matrix BigOperators

noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

section QuadraticCharacters

variable {K : Type*} [Field K] [Fintype K]

/-- Mathlib's quadratic character with complex coefficients. -/
def quadraticRootWeight (K : Type*) [Field K] [Fintype K] : MulChar K ℂ := by
  classical
  exact (quadraticChar K).ringHomComp (Int.castRingHom ℂ)

@[simp] theorem quadraticRootWeight_apply (x : K) :
    quadraticRootWeight K x = (by classical exact (quadraticChar K x : ℂ)) := rfl

/-- A field isomorphism preserves the square class of each nonzero parameter. -/
theorem quadraticRootWeight_apply_equiv {L : Type*} [Field L] [Fintype L]
    (e : K ≃+* L) (x : K) : quadraticRootWeight L (e x) = quadraticRootWeight K x := by
  classical
  have hs : IsSquare (e x) ↔ IsSquare x :=
    ⟨fun h => by simpa only [RingEquiv.symm_apply_apply] using IsSquare.map e.symm h,
      fun h => IsSquare.map e h⟩
  have hz : e x = 0 ↔ x = 0 := e.map_eq_zero_iff
  simp only [quadraticRootWeight_apply, quadraticChar_apply, quadraticCharFun, hz, hs]

theorem quadraticRootWeight_ne_one (hK : ringChar K ≠ 2) :
    quadraticRootWeight K ≠ 1 := by
  classical
  exact (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
    (quadraticChar_ne_one hK)

theorem quadraticRootWeight_neg_one (K : Type*) [Field K] [Fintype K] :
    quadraticRootWeight K (-1) = 1 ∨ quadraticRootWeight K (-1) = -1 := by
  classical
  rcases quadraticChar_dichotomy (F := K) (a := -1) (by simp) with h | h
  · left
    simp only [quadraticRootWeight_apply, h, Int.cast_one]
  · right
    simp only [quadraticRootWeight_apply, h, Int.cast_neg, Int.cast_one]

end QuadraticCharacters

variable {K : Type} [Field K] [Fintype K]
variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- A nontrivial matrix action contains a nontrivial additive weight.
The weighted operator is nonzero on that weight by the Gauss sum theorem. -/
theorem weightedParameter_ne_zero_of_unitary_nontrivial
    (η : MulChar K ℂ) (hη : η ≠ 1) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : Multiplicative K →* G)
    (hβ : ∃ t : K, (ρ (β (ofAdd t))).val ≠ 1) :
    weightedParameter η ((matrixUnitHom ρ).comp β) ≠ 0 := by
  classical
  let σ : Representation ℂ (Multiplicative K) (ι → ℂ) :=
    (MultiplicityBellForms.representation ρ).comp β
  let W := CFSG.FeitThompson.Representation.characterSpace σ
  have hcard : (Nat.card (Multiplicative K) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hI : DirectSum.IsInternal W :=
    CFSG.FeitThompson.Representation.directSum_characterSpace σ hcard
  obtain ⟨t, ht⟩ := hβ
  have hσ : σ (ofAdd t) ≠ 1 := by
    intro he
    apply ht
    apply Matrix.toLin'.injective
    change Matrix.toLin' (ρ (β (ofAdd t))).val = (1 : Module.End ℂ (ι → ℂ)) at he
    simpa only [Matrix.toLin'_one, Module.End.one_eq_id] using he
  obtain ⟨χ, hχ, hW⟩ : ∃ χ : Multiplicative K →* ℂˣ, χ ≠ 1 ∧ W χ ≠ ⊥ := by
    by_contra! h
    have hspan : (⨆ χ, W χ) ≤ LinearMap.ker (σ (ofAdd t) - 1) := by
      refine iSup_le fun χ v hv => ?_
      by_cases hχ : χ = 1
      · have he := (CFSG.FeitThompson.Representation.mem_characterSpace_iff (ρ := σ)).mp hv (ofAdd t)
        change σ (ofAdd t) v - v = 0
        exact sub_eq_zero.mpr (by simpa only [hχ, MonoidHom.one_apply, Units.val_one, one_smul] using he)
      · rw [h χ hχ] at hv
        have hv0 : v = 0 := hv
        simp [hv0]
    rw [hI.submodule_iSup_eq_top] at hspan
    apply hσ
    apply LinearMap.ext
    intro v
    change σ (ofAdd t) v = v
    exact sub_eq_zero.mp (hspan (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ (ι → ℂ))))
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hweight := (CFSG.FeitThompson.Representation.mem_characterSpace_iff (ρ := σ)).mp hv
  let ψ : AddChar K ℂ :=
    { toFun := fun x => (χ (ofAdd x) : ℂ)
      map_zero_eq_one' := by simp only [ofAdd_zero, map_one, Units.val_one]
      map_add_eq_mul' := fun x y => by simp only [ofAdd_add, map_mul, Units.val_mul] }
  have hψ : ψ ≠ 1 := by
    intro he
    apply hχ
    apply MonoidHom.ext
    intro x
    apply Units.ext
    change ψ x.toAdd = 1
    rw [he, AddChar.one_apply]
  have hGauss : gaussSum η ψ ≠ 0 :=
    gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      hη (AddChar.IsPrimitive.of_ne_one hψ)
  have hact :
      Matrix.toLin' (weightedParameter η ((matrixUnitHom ρ).comp β)) v = gaussSum η ψ • v := by
    unfold weightedParameter gaussSum
    rw [map_sum, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    change η x • (σ (ofAdd x) v) = (η x * ψ x) • v
    rw [hweight (ofAdd x), smul_smul] <;> rfl
  intro he
  rw [he, map_zero, LinearMap.zero_apply] at hact
  exact (smul_ne_zero hGauss hv0) hact.symm

/-- The trace vanishes when the nonidentity parameters have a common
trace, since the nontrivial multiplicative character sums to zero. -/
theorem weightedParameter_trace_eq_zero (η : MulChar K ℂ) (hη : η ≠ 1)
    (R : Multiplicative K →* MatUnit ι) (T : ℂ)
    (htr : ∀ t : K, t ≠ 0 → Matrix.trace (R (ofAdd t)).val = T) :
    Matrix.trace (weightedParameter η R) = 0 := by
  classical
  unfold weightedParameter
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  calc
    _ = ∑ t : K, η t * T := by
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t = 0
      · simp [ht, MulChar.map_zero]
      · rw [htr t ht]
    _ = 0 := by rw [← Finset.sum_mul, η.sum_eq_zero_of_ne_one hη, zero_mul]

/-- The adjoint replaces each root parameter by its negative. -/
theorem weightedParameter_formAdjoint (η : MulChar K ℂ)
    (R : Multiplicative K →* MatUnit ι) (B : MatUnit ι)
    (hB : ∀ t, (R t : Mat ι) * (B : Mat ι) * (R t : Mat ι).transpose = (B : Mat ι)) :
    formAdjoint B (weightedParameter η R) = η (-1) • weightedParameter η R := by
  classical
  have hinv (t : K) : formAdjoint B (R (ofAdd t) : Mat ι) = (R (ofAdd (-t)) : Mat ι) := by
    rw [formAdjoint_representation R B hB, ofAdd_neg]
  calc
    _ = ∑ t : K, η t • (R (ofAdd (-t)) : Mat ι) := by
      simp only [weightedParameter, map_sum, map_smul, hinv]
    _ = ∑ t : K, η (-t) • (R (ofAdd t) : Mat ι) := by
      symm
      simpa only [Equiv.neg_apply, neg_neg] using
        (Equiv.neg K).bijective.sum_comp (fun t : K => η t • (R (ofAdd (-t)) : Mat ι))
    _ = _ := by
      rw [weightedParameter, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_smul, ← map_mul, neg_one_mul]

/-- Reindexing a weighted root by a scalar and a field automorphism
that preserves the weight changes its operator by one scalar. -/
theorem weightedParameter_conjugation_semilinear (η : MulChar K ℂ)
    (u : G →* MatUnit ι) (β β' : Multiplicative K →* G) (g : G) (c : Kˣ)
    (e : K ≃+* K) (he : ∀ t : K, η (e t) = η t)
    (hβ : ∀ t : K, g * β (ofAdd t) * g⁻¹ = β' (ofAdd ((c : K) * e t))) :
    conjugationRepresentation u g (weightedParameter η (u.comp β)) =
      (η (c : K))⁻¹ • weightedParameter η (u.comp β') := by
  classical
  let M (t : K) : Mat ι := u (β' (ofAdd t))
  have h (t : K) :
      conjugationRepresentation u g (u (β (ofAdd t)) : Mat ι) = M ((c : K) * e t) := by
    change (u g : Mat ι) * (u (β (ofAdd t)) : Mat ι) * (↑(u g)⁻¹ : Mat ι) = _
    rw [← Units.val_mul, ← Units.val_mul, ← map_inv, ← map_mul, ← map_mul, hβ] <;> rfl
  change conjugationRepresentation u g (∑ t : K, η t • (u (β (ofAdd t)) : Mat ι)) =
    (η (c : K))⁻¹ • ∑ t : K, η t • M t
  simp only [map_sum, map_smul, h]
  let E := e.toEquiv.trans (Equiv.mulLeft₀ (c : K) c.ne_zero)
  have hE := E.bijective.sum_comp (fun t : K => η t • M t)
  change (∑ t : K, η ((c : K) * e t) • M ((c : K) * e t)) = ∑ t : K, η t • M t at hE
  simp_rw [map_mul, he, ← smul_smul, ← Finset.smul_sum] at hE
  have hval := congrArg (fun P : Mat ι => (η (c : K))⁻¹ • P) hE
  rwa [smul_smul, inv_mul_cancel₀ (MulChar.apply_ne_zero_iff.mpr c.isUnit), one_smul] at hval

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
