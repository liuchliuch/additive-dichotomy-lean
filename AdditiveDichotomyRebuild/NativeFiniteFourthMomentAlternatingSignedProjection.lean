import Mathlib

/-! The permutation-equivariant projection on the third exterior
power of the augmentation space has the two signed triple ranks. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Equiv
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev PointFunctions (n : ℕ) := Fin n → ℂ

def pointFunctionSum (n : ℕ) : PointFunctions n →ₗ[ℂ] ℂ :=
  ∑ i : Fin n, LinearMap.proj i

private theorem pointFunctionSum_apply (n : ℕ) (x : PointFunctions n) :
    pointFunctionSum n x = ∑ i, x i := by
  simp [pointFunctionSum]

abbrev AugmentationSpace (n : ℕ) := (pointFunctionSum n).ker

private def constantPointFunction (n : ℕ) : ℂ →ₗ[ℂ] PointFunctions n where
  toFun t := fun _ => t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem sum_constantPointFunction (n : ℕ) (t : ℂ) :
    pointFunctionSum n (constantPointFunction n t) = (n : ℂ) * t := by
  rw [pointFunctionSum_apply]
  simp [constantPointFunction, nsmul_eq_mul]

def augmentationRetraction (n : ℕ) : PointFunctions n →ₗ[ℂ] AugmentationSpace n :=
  (LinearMap.id - (constantPointFunction n).comp ((n : ℂ)⁻¹ • pointFunctionSum n)).codRestrict
    (AugmentationSpace n) (by
      intro v
      change pointFunctionSum n (v - constantPointFunction n ((n : ℂ)⁻¹ * pointFunctionSum n v)) = 0
      rw [map_sub, sum_constantPointFunction, ← mul_assoc]
      by_cases h : n = 0
      · subst n
        simp [pointFunctionSum]
      · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h), one_mul, sub_self])

private theorem augmentationRetraction_left_inverse (n : ℕ) :
    (augmentationRetraction n).comp (AugmentationSpace n).subtype = LinearMap.id := by
  ext v : 2
  change v.val - constantPointFunction n ((n : ℂ)⁻¹ * pointFunctionSum n v.val) = v.val
  rw [LinearMap.mem_ker.mp v.property, mul_zero, map_zero, sub_zero]

private theorem augmentation_finrank (n : ℕ) (hn : 0 < n) :
    finrank ℂ (AugmentationSpace n) = n - 1 := by
  have hs : Function.Surjective (pointFunctionSum n) := by
    intro t
    refine ⟨constantPointFunction n ((n : ℂ)⁻¹ * t), ?_⟩
    rw [sum_constantPointFunction, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  have he := (pointFunctionSum n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
  change 1 + finrank ℂ (AugmentationSpace n) = n at he
  omega

private theorem exterior_finrank (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (d : ℕ) : finrank ℂ (⋀[ℂ]^d V) = (finrank ℂ V).choose d := by
  rw [Module.finrank_eq_nat_card_basis ((Module.finBasis ℂ V).exteriorPower d),
    Set.powersetCard.card, Nat.card_fin]

abbrev SignedTriplesSpace (n : ℕ) := ⋀[ℂ]^3 (PointFunctions n)

def signedTripleProjection (n : ℕ) : Module.End ℂ (SignedTriplesSpace n) :=
  exteriorPower.map 3 ((AugmentationSpace n).subtype.comp (augmentationRetraction n))

theorem signedTripleProjection_idempotent (n : ℕ) :
    (signedTripleProjection n).comp (signedTripleProjection n) = signedTripleProjection n := by
  unfold signedTripleProjection
  rw [← exteriorPower.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun (augmentationRetraction_left_inverse n) (augmentationRetraction n x)
  exact congrArg Subtype.val h

/-- The two exact ranks of the signed triple projection. -/
theorem signedTripleProjection_finranks (n : ℕ) (hn : 0 < n) :
    finrank ℂ (signedTripleProjection n).range = (n - 1).choose 3 ∧
    finrank ℂ (signedTripleProjection n).ker = n.choose 3 - (n - 1).choose 3 := by
  let U := exteriorPower.map 3 (AugmentationSpace n).subtype
  let D := exteriorPower.map 3 (augmentationRetraction n)
  have hr : D.comp U = LinearMap.id := by
    dsimp [D,U]
    rw [← exteriorPower.map_comp, augmentationRetraction_left_inverse, exteriorPower.map_id]
  have hi : Function.Injective U := by
    intro x y h
    have he := LinearMap.congr_fun hr x
    have h' := LinearMap.congr_fun hr y
    exact he.symm.trans ((congrArg D h).trans h')
  have hs : Function.Surjective D := fun x => ⟨U x, LinearMap.congr_fun hr x⟩
  have hRange : (signedTripleProjection n).range = U.range := by
    unfold signedTripleProjection
    rw [exteriorPower.map_comp]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨D x, rfl⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := hs x
      exact ⟨y,rfl⟩
  have h₁ : finrank ℂ (signedTripleProjection n).range = (n - 1).choose 3 := by
    rw [hRange, LinearMap.finrank_range_of_inj hi, exterior_finrank, augmentation_finrank n hn]
  refine ⟨h₁, ?_⟩
  have h := (signedTripleProjection n).finrank_range_add_finrank_ker
  rw [h₁, exterior_finrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
