import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalBinaryShells
import CFSG.FeitThompson.Representations.CoprimeAbelianWeightDecomposition

/-! Weight multiplicity for the actual point radical in the binary
orthogonal case. The argument uses the finite abelian character-space
decomposition and the natural tail action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open NativeFiniteFourthMomentEvenOrthogonalWeights NativeCoprimeCentralRootLift

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {K V : Type} [Field K] [Finite K] [CharP K 2] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
variable {E M : Type} [Group E] [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]

def polarUnitCharacter (Q : QuadraticForm K V) (x : V) : Multiplicative V →* ℂˣ :=
  (polarCharacter Q x).toMonoidHom.toHomUnits

theorem polarUnitCharacter_injective (hQ : (polarBilin Q).Nondegenerate) :
    Function.Injective (polarUnitCharacter Q) := by
  intro x y h
  apply polarCharacter_injective hQ
  ext z
  exact congrArg (fun f : Multiplicative V →* ℂˣ => (f (Multiplicative.ofAdd z) : ℂ)) h

theorem polarUnitCharacter_surjective (hQ : (polarBilin Q).Nondegenerate) :
    Function.Surjective (polarUnitCharacter Q) := by
  letI : Finite V := Module.finite_of_finite K
  letI : Fintype V := Fintype.ofFinite V
  let e : V ≃ AddChar V ℂ := Fintype.equivOfCardEq (AddChar.card_eq (α := V)).symm
  have h := (polarCharacter_injective hQ).surjective_of_finite e
  exact ((MonoidHom.toHomUnitsMulEquiv (G := Multiplicative V) (M := ℂ)).surjective.comp
    ((AddChar.toMonoidHomEquiv (A := V) (M := ℂ)).surjective.comp h))

abbrev polarWeightSpace (τ : Representation ℂ (Multiplicative V) M)
    (Q : QuadraticForm K V) (x : V) : Submodule ℂ M :=
  CFSG.FeitThompson.Representation.characterSpace τ (polarUnitCharacter Q x)

theorem mem_polarWeightSpace {τ : Representation ℂ (Multiplicative V) M} {x : V} {v : M} :
    v ∈ polarWeightSpace τ Q x ↔
      ∀ z : V, τ (Multiplicative.ofAdd z) v = polarCharacter Q x z • v := by
  rw [CFSG.FeitThompson.Representation.mem_characterSpace_iff]
  exact ⟨fun h z => h (Multiplicative.ofAdd z),fun h z => h z.toAdd⟩

theorem polarCharacter_zero_left (Q : QuadraticForm K V) (z : V) :
    polarCharacter Q 0 z = 1 := by
  change AddChar.FiniteField.primitiveChar_to_Complex K (polar Q 0 z) = 1
  rw [polar_zero_left,AddChar.map_zero_eq_one]

theorem polarCharacter_eq_one_of_polar_eq_zero {x z : V} (h : polar Q x z = 0) :
    polarCharacter Q x z = 1 := by
  change AddChar.FiniteField.primitiveChar_to_Complex K (polar Q x z) = 1
  rw [h,AddChar.map_zero_eq_one]

theorem iSup_polarWeightSpace_eq_top (τ : Representation ℂ (Multiplicative V) M)
    (hQ : (polarBilin Q).Nondegenerate) : ⨆ x, polarWeightSpace τ Q x = ⊤ := by
  letI : Finite V := Module.finite_of_finite K
  have h := CFSG.FeitThompson.Representation.iSup_characterSpace_eq_top τ
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← h]
  refine le_antisymm (iSup_le fun x => le_iSup _ (polarUnitCharacter Q x))
    (iSup_le fun χ => ?_)
  obtain ⟨x,rfl⟩ := polarUnitCharacter_surjective hQ χ
  exact le_iSup (fun z : V => polarWeightSpace τ Q z) x

theorem exists_nonzero_polarWeightSpace (τ : Representation ℂ (Multiplicative V) M)
    (hQ : (polarBilin Q).Nondegenerate) {v₀ : M} (hv₀ : v₀ ≠ 0) :
    ∃ x v, v ≠ 0 ∧ v ∈ polarWeightSpace τ Q x := by
  classical
  by_contra! h
  have hbot (x : V) : polarWeightSpace τ Q x = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    simpa only [Submodule.mem_bot] using (not_not.mp (fun hn => h x v hn hv) : v = 0)
  have hs := iSup_polarWeightSpace_eq_top τ hQ
  rw [show (⨆ x, polarWeightSpace τ Q x) = ⊥ from iSup_eq_bot.mpr hbot] at hs
  exact hv₀ (show v₀ ∈ (⊥ : Submodule ℂ M) from hs.symm ▸ Submodule.mem_top)

theorem polarWeightSpace_finrank_sum_le
    (τ : Representation ℂ (Multiplicative V) M) (hQ : (polarBilin Q).Nondegenerate)
    {I : Type} [Fintype I] (x : I → V) (hx : Function.Injective x) :
    (∑ i, finrank ℂ (polarWeightSpace τ Q (x i))) ≤ finrank ℂ M := by
  classical
  have hIndep : iSupIndep (fun i => polarWeightSpace τ Q (x i)) :=
    (CFSG.FeitThompson.Representation.iSupIndep_characterSpace τ).comp
      ((polarUnitCharacter_injective hQ).comp hx)
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := DirectSum.coeLinearMap (fun i => polarWeightSpace τ Q (x i)))
    hIndep.dfinsupp_lsum_injective
  rwa [Module.finrank_directSum] at h

/-- Conjugating an elementary root subgroup moves its polar weight
space by the same isometry on the parameter space. -/
theorem polarWeightSpace_finrank_le_of_conj
    (U : Multiplicative V →* E) (σ : Representation ℂ E M)
    (g : Gom Q) (t : E) (hConj : ∀ z : V,
      t * U (Multiplicative.ofAdd z) * t⁻¹ = U (Multiplicative.ofAdd (g.app z))) (x : V) :
    finrank ℂ (polarWeightSpace (σ.comp U) Q x) ≤
      finrank ℂ (polarWeightSpace (σ.comp U) Q (g.app x)) := by
  let W := polarWeightSpace (σ.comp U) Q x
  let W' := polarWeightSpace (σ.comp U) Q (g.app x)
  let F : W →ₗ[ℂ] W' := ((σ t).comp W.subtype).codRestrict W' (fun v => by
    apply mem_polarWeightSpace.mpr
    intro z
    let z' := g⁻¹.app z
    have hz' : g.app z' = z := Gom.app_app_inv g z
    have ht := hConj z'
    rw [hz'] at ht
    have hComm : U (Multiplicative.ofAdd z) * t = t * U (Multiplicative.ofAdd z') := by
      rw [← ht]
      group
    have hp : polar Q x z' = polar Q (g.app x) z := by
      rw [← hz',Gom.polar_app]
    have hWeight : σ (U (Multiplicative.ofAdd z')) v.val = polarCharacter Q x z' • v.val :=
      (mem_polarWeightSpace.mp v.property) z'
    change σ (U (Multiplicative.ofAdd z)) (σ t v.val) = _
    rw [← Module.End.mul_apply,← map_mul,hComm,map_mul,Module.End.mul_apply,
      hWeight,map_smul]
    change AddChar.FiniteField.primitiveChar_to_Complex K (polar Q x z') • σ t v.val =
      AddChar.FiniteField.primitiveChar_to_Complex K (polar Q (g.app x) z) • σ t v.val
    rw [hp])
  apply LinearMap.finrank_le_finrank_of_injective (f := F)
  intro v w h
  apply Subtype.ext
  have h' := congrArg (fun a : W' => σ t⁻¹ a.val) h
  change σ t⁻¹ (σ t v.val) = σ t⁻¹ (σ t w.val) at h'
  simpa only [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply] using h'

/-- A whole nonzero quadratic shell replicates every weight multiplicity
under the actual Levi action on the point radical. -/
theorem pointRadical_weight_card_mul_finrank_le
    (hQ : (polarBilin Q).Nondegenerate) (P : HypPair Q)
    {L L' : HypPair (Q.restrict P.perp)} (hLL' : L.Orth L')
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hCent : π.ker ≤ Subgroup.center E)
    (hC : Nat.Coprime 2 (Nat.card π.ker)) (σ : Representation ℂ E M)
    {x : P.perp} (hx : x ≠ 0) :
    Nat.card {y : P.perp // y ≠ 0 ∧ Q.restrict P.perp y = Q.restrict P.perp x} *
      finrank ℂ (polarWeightSpace (σ.comp (evenOrthogonalPointLift P π hπ hCent hC))
        (Q.restrict P.perp) x) ≤ finrank ℂ M := by
  classical
  let W := P.perp
  let R := Q.restrict W
  let U := evenOrthogonalPointLift P π hπ hCent hC
  let I := {y : W // y ≠ 0 ∧ R y = R x}
  letI : Finite V := Module.finite_of_finite K
  letI : Fintype I := Fintype.ofFinite _
  have hR : (polarBilin R).Nondegenerate :=
    nondegenerate_polarBilin_restrict (P.polarNondegOn_perp hQ)
  have hU (z : W) : π (U (Multiplicative.ofAdd z)) = pointRoot P (Multiplicative.ofAdd z) ∧
      U (Multiplicative.ofAdd z)^2 = 1 :=
    evenOrthogonalPointLift_spec P π hπ hCent hC z
  have hTransport (y : I) : finrank ℂ (polarWeightSpace (σ.comp U) R x) ≤
      finrank ℂ (polarWeightSpace (σ.comp U) R y.val) := by
    obtain ⟨g,hg,hgx⟩ := exists_mem_elementaryGroup_apply_eq hR hLL' hx y.property.1 y.property.2.symm
    let a : Gom R := ⟨g,hg⟩
    obtain ⟨k,hk,hkW,hkFix⟩ := exists_extend_of_mem_elementaryGroup_restrict hg
    obtain ⟨t,ht⟩ := hπ ⟨k,hk⟩
    have htP : (π t).app P.e = P.e := by
      rw [ht]
      exact hkFix P.e fun z hz => (HypPair.mem_perp.mp hz).1
    have htW (z : W) : (π t).app (z : V) = (a.app z : V) := by
      rw [ht]
      exact hkW z
    have hConj (z : W) : t * U (Multiplicative.ofAdd z) * t⁻¹ =
        U (Multiplicative.ofAdd (a.app z)) := by
      apply unique_pow_lift hCent hC
      · rw [map_mul,map_mul,map_inv,(hU z).1,(hU (a.app z)).1]
        apply Subtype.ext
        change (π t).val * eichler Q P.e z * (π t).val⁻¹ = eichler Q P.e (a.app z : W)
        rw [eichler_conj (elementaryGroup_le_orthogonalGroup Q (π t).property)]
        exact congrArg₂ (eichler Q) htP (htW z)
      · calc
          _ = t * U (Multiplicative.ofAdd z)^2 * t⁻¹ := conj_pow
          _ = _ := by rw [(hU z).2,mul_one,mul_inv_cancel]
      · exact (hU _).2
    have h := polarWeightSpace_finrank_le_of_conj U σ a t hConj x
    rwa [show a.app x = y.val from hgx] at h
  have hsum := polarWeightSpace_finrank_sum_le (σ.comp U) hR
    (fun i : I => i.val) Subtype.val_injective
  refine le_trans ?_ hsum
  change Nat.card I * finrank ℂ (polarWeightSpace (σ.comp U) R x) ≤
    ∑ i : I, finrank ℂ (polarWeightSpace (σ.comp U) R i.val)
  rw [@Nat.card_eq_fintype_card I inferInstance]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using
    Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hTransport i)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
