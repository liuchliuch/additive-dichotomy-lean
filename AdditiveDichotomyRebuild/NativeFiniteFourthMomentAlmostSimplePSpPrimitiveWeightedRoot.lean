import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPrimitiveRootFourier
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormAdjoint
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRoot

/-! The weighted long-root operator in the literal original matrices. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.RankThree.PartOne.KCSpFull
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} {G ι : Type*} [Field F] [Fintype F] [Group G] [Fintype ι] [DecidableEq ι]
variable {r : ℕ}

def primitiveWeightedRoot (η : MulChar F ℂ) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : StatedSp r F →* G) (v : LongRootSpace r F) : Mat ι :=
  weightedParameter η ((matrixUnitHom ρ).comp (β.comp (longRootHom v)))

private theorem primitiveWeightedRoot_eq_sum (η : MulChar F ℂ)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp r F →* G) (v : LongRootSpace r F) :
    primitiveWeightedRoot η ρ β v = ∑ t : F, η t • (ρ (β (spTransvection v t))).val := rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem weighted_sum_reindex (η : MulChar F ℂ) (c : Fˣ) (M : F → Mat ι) :
    (∑ t : F, η t • M ((c : F) * t)) = (η c)⁻¹ • ∑ t : F, η t • M t := by
  have he := (Equiv.mulLeft₀ (c : F) c.ne_zero).bijective.sum_comp (fun t : F => η t • M t)
  change (∑ t : F, η ((c : F) * t) • M ((c : F) * t)) = _ at he
  simp_rw [map_mul, ← smul_smul, ← Finset.smul_sum] at he
  rw [← he, smul_smul, inv_mul_cancel₀ (MulChar.apply_ne_zero_iff.mpr c.isUnit), one_smul]

theorem primitiveWeightedRoot_smul (η : MulChar F ℂ) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : StatedSp r F →* G) (v : LongRootSpace r F) (c : Fˣ) :
    primitiveWeightedRoot η ρ β ((c : F) • v) =
      ((squareParameterCharacter η c : ℂ))⁻¹ • primitiveWeightedRoot η ρ β v := by
  rw [primitiveWeightedRoot_eq_sum, primitiveWeightedRoot_eq_sum]
  simp_rw [CFSG.RankThree.PartOne.CTP.spTransvection_smul, ← pow_two]
  have h := weighted_sum_reindex η (c^2) (fun t => (ρ (β (spTransvection v t))).val)
  simpa only [Units.val_pow_eq_pow_val, squareParameterCharacter, MonoidHom.comp_apply,
    powMonoidHom_apply, MulChar.coe_toUnitHom] using h

/-- Pull back a root weight along a coefficient automorphism. -/
def rootParameterTwist (η : MulChar F ℂ) (τ : F ≃+* F) : MulChar F ℂ where
  toMonoidHom := η.toMonoidHom.comp τ.toMonoidHom
  map_nonunit' t ht := by
    have ht0 : t = 0 := Classical.byContradiction fun h => ht (isUnit_iff_ne_zero.mpr h)
    subst t
    change η (τ 0) = 0
    rw [map_zero, MulChar.map_zero]

omit [Fintype F] in
@[simp] theorem rootParameterTwist_apply (η : MulChar F ℂ) (τ : F ≃+* F) (t : F) :
    rootParameterTwist η τ t = η (τ t) := rfl

omit [Fintype F] in
theorem rootParameterTwist_comp (η : MulChar F ℂ) (τ σ : F ≃+* F) :
    rootParameterTwist (rootParameterTwist η τ) σ = rootParameterTwist η (τ * σ) :=
  MulChar.ext fun _ => rfl

theorem primitiveWeightedRoot_conjugates_semilinear (η : MulChar F ℂ)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp r F →* G) (g : G)
    (v w : LongRootSpace r F) (τ : F ≃+* F) (c : Fˣ)
    (h : ∀ t : F, g * β (spTransvection v t) * g⁻¹ = β (spTransvection w ((c : F)*τ t))) :
    conjugationRepresentation (matrixUnitHom ρ) g (primitiveWeightedRoot η ρ β v) =
      ((rootParameterTwist η τ.symm) c)⁻¹ •
        primitiveWeightedRoot (rootParameterTwist η τ.symm) ρ β w := by
  let u := matrixUnitHom ρ
  have ht (t : F) : conjugationRepresentation u g (ρ (β (spTransvection v t))).val =
      (ρ (β (spTransvection w ((c : F)*τ t)))).val := by
    change (u g : Mat ι) * (u (β (spTransvection v t)) : Mat ι) * (↑(u g)⁻¹ : Mat ι) = _
    rw [← Units.val_mul, ← Units.val_mul, ← map_inv, ← map_mul, ← map_mul, h]
    rfl
  rw [primitiveWeightedRoot_eq_sum, primitiveWeightedRoot_eq_sum]
  change conjugationRepresentation u g _ = _
  simp only [map_sum,map_smul,ht]
  let M (t : F) := (ρ (β (spTransvection w t))).val
  let χ := rootParameterTwist η τ.symm
  have he : (∑ x : F, η x • M ((c : F)*τ x)) = ∑ x : F, χ x • M ((c : F)*x) := by
    simpa only [Function.comp_apply, χ, rootParameterTwist_apply, RingEquiv.symm_apply_apply]
      using τ.bijective.sum_comp (fun x : F => χ x • M ((c : F)*x))
  exact he.trans (weighted_sum_reindex χ c M)

theorem primitiveWeightedRoot_conjugates (η : MulChar F ℂ)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp r F →* G) (g : G)
    (v w : LongRootSpace r F) (c : Fˣ)
    (h : ∀ t : F, g * β (spTransvection v t) * g⁻¹ = β (spTransvection w ((c : F)*t))) :
    conjugationRepresentation (matrixUnitHom ρ) g (primitiveWeightedRoot η ρ β v) =
      (η c)⁻¹ • primitiveWeightedRoot η ρ β w := by
  have ht (t : F) : g * β (spTransvection v t) * g⁻¹ =
      β (spTransvection w ((c : F)*(1 : F ≃+* F) t)) := h t
  have he : rootParameterTwist η (1 : F ≃+* F).symm = η :=
    MulChar.ext fun _ => rfl
  simpa only [he] using primitiveWeightedRoot_conjugates_semilinear η ρ β g v w 1 c ht

theorem primitiveWeightedRoot_formAdjoint_neg (η : MulChar F ℂ) (hηneg : η (-1) = -1)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp r F →* G) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (v : LongRootSpace r F) :
    formAdjoint B (primitiveWeightedRoot η ρ β v) = -primitiveWeightedRoot η ρ β v := by
  let u := matrixUnitHom ρ
  have ht (t : F) : formAdjoint B (ρ (β (spTransvection v t))).val =
      (ρ (β (spTransvection v (-t)))).val := by
    change formAdjoint B (u (β (spTransvection v t)) : Mat ι) =
      (u (β (spTransvection v (-t))) : Mat ι)
    rw [formAdjoint_representation u B hB, ← map_inv β, spTransvection_inv]
  have hn (t : F) : η (-t) = -η t := by
    rw [← neg_one_mul, map_mul, hηneg, neg_one_mul]
  have h := (Equiv.neg F).bijective.sum_comp (fun t : F => η t • (ρ (β (spTransvection v t))).val)
  change (∑ t : F, η (-t) • (ρ (β (spTransvection v (-t)))).val) =
    (∑ t : F, η t • (ρ (β (spTransvection v t))).val) at h
  simp only [hn,neg_smul,Finset.sum_neg_distrib] at h
  rw [primitiveWeightedRoot_eq_sum]
  simp only [map_sum,map_smul,ht]
  simpa only [neg_neg] using congrArg Neg.neg h

theorem primitiveWeightedRoot_not_scalar [Nonempty ι] (η : MulChar F ℂ)
    (hη : Function.Injective η.toUnitHom) (hη1 : η ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (β : StatedSp r F →* G) (v : LongRootSpace r F)
    (hv : β (spTransvection v 1) ∉ Subgroup.center G) :
    ∀ z : ℂ, primitiveWeightedRoot η ρ β v ≠ z • 1 := by
  intro z hz
  let u := matrixUnitHom ρ
  let R := u.comp (β.comp (longRootHom v))
  obtain ⟨c,hc⟩ := parameter_scalar_of_weighted_scalar η hη hη1 ψ hψ R hz 1
  change (ρ (β (spTransvection v 1))).val = c • (1 : Mat ι) at hc
  apply hv
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply hρ
  apply Subtype.ext
  rw [map_mul, map_mul]
  change (ρ g).val * (ρ (β (spTransvection v 1))).val =
    (ρ (β (spTransvection v 1))).val * (ρ g).val
  rw [hc,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
