import AdditiveDichotomyRebuild.NativeTetrahedralOddBellExchange
import AdditiveDichotomyRebuild.NativeTetrahedralCubicNonrealMatching
import AdditiveDichotomyRebuild.NativeCyclicWeilIdentityChargeRecognition
import AdditiveDichotomyRebuild.NativeCyclicWeilBellChargeMatch
import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeWitnesses
import AdditiveDichotomyRebuild.NativeCyclicWeilIdentityAllRanks

/-! The two original nonreal multiplicities and the identity multiplicity
match one canonical special unitary parameterization. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower Module Matrix Representation TensorSquareReduction
open NativeMultiplicityMoments NativeBellCharacterBridge NativeCyclicWeilBellExchange
open NativeCyclicChargeNormalizer NativeCyclicWeilFusion NativeDihedralSocleExtraction
open NativeCanonicalWeilTypes NativeCanonicalWeilCenter NativeCanonicalWeilOrbits
open NativeCanonicalPauliFrame NativePauliNormalizerTrace
open SmallMomentIrreducibility
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private def exact_match_of_semilinear_partners {Γ V V' W W' : Type*}
    [Group Γ] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (σ : Representation ℂ Γ V) (σ' : Representation ℂ Γ V')
    (ρ : Representation ℂ Γ W) (ρ' : Representation ℂ Γ W')
    (J : V ≃ₛₗ[starRingEnd ℂ] V') (T : W ≃ₛₗ[starRingEnd ℂ] W')
    (hJ : ∀ g x, J (σ g x)=σ' g (J x))
    (hT : ∀ g x, T (ρ g x)=ρ' g (T x))
    (E : Representation.Equiv σ ρ) : Representation.Equiv σ' ρ' := by
  let e := E.toLinearEquiv
  let L : V' ≃ₗ[ℂ] W' :=
    { toFun := fun x => T (e (J.symm x))
      invFun := fun x => J (e.symm (T.symm x))
      left_inv := fun _ => by
        dsimp only
        rw [T.symm_apply_apply, e.symm_apply_apply, J.apply_symm_apply]
      right_inv := fun _ => by
        dsimp only
        rw [J.symm_apply_apply, e.apply_symm_apply, T.apply_symm_apply]
      map_add' := fun _ _ => by rw [map_add, map_add, map_add]
      map_smul' := fun _ _ => by
        rw [map_smulₛₗ, map_smul, map_smulₛₗ, starRingEnd_apply, starRingEnd_apply, star_star]
        rfl }
  refine Representation.Equiv.mk L (fun g => ?_)
  apply LinearMap.ext
  intro x
  have hJ' : J.symm (σ' g x) = σ g (J.symm x) := by
    apply J.injective
    rw [J.apply_symm_apply, hJ, J.apply_symm_apply]
  have he : e (σ g (J.symm x)) = ρ g (e (J.symm x)) :=
    IntertwiningMap.isIntertwining σ ρ E.toIntertwiningMap g (J.symm x)
  change T (e (J.symm (σ' g x))) = ρ' g (T (e (J.symm x)))
  rw [hJ', he, hT]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Exact simultaneous comparison with the consecutive canonical
Weil charges. The single actual parameterization is fixed by one
nonreal comparison, and the third comparison is its Bell partner. -/
theorem oddCharge_simultaneous_canonical_match
    (hF : Nat.card F=4) (G : GateLibrary) {m : ℕ} (he : Even m)
    (hn : Odd (m+1)) (hexact : HasExactUnaryCharacters G) (hG : ∀ g, Fixed (G.matrix g))
    [Fintype (widthGroup G (m+1))]
    (a : ℂ) (ha : IsPrimitiveRoot a 3)
    (W₀ : CyclicMomentThreeSocle (oddLogicalActualChargeUnitary G hn hG 1) m)
    (W₁ : CyclicMomentTwoSocle (oddLogicalActualChargeUnitary G hn hG a) m)
    (B : NativeBellForm G)
    (hI : ∀ i : Fin 3, IsIrreducible (oddChargeRepresentation G hn hG (a^i.val)))
    (hM : FiniteMoment.fourthMoment (fun g => (oddLogicalActualChargeUnitary G hn hG a g).val)=2)
    (u : StandardSU F m →* WidthResidual (widthGroup G (m+1))) (hu : Function.Surjective u)
    (w : Fˣ) (hw : w≠1) (R : GL (Fin m) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag m)
    (ρ : StandardSU F m →* AmbientGroup m)
    (hρ : ∀ g, Commute (cubicChargeUnit m) (ρ g))
    (hρU : FiniteMomentCommutant.IsUnitary ρ)
    (hAct : ∀ g, RealizesAction (standardSystem m) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hIdentity : ∀ α : MulAut (StandardSU F m),
      Nonempty (Representation.Equiv (actualCubicChargeAction ρ hρ 1)
        (actualCubicChargeAction (ρ.comp α.toMonoidHom) (fun g => hρ (α g)) 1))) :
    ∃ β : MulAut (StandardSU F m), ∀ i : Fin 3,
      Nonempty (Representation.Equiv
        ((oddChargeRepresentation G hn hG (a^i.val)).comp
          ((WidthResidual (widthGroup G (m+1))).subtype.comp u))
        (actualCubicChargeAction (ρ.comp β.toMonoidHom) (fun g => hρ (β g)) (a^i.val))) := by
  let T := conjEquiv R hR
  obtain ⟨β₀,⟨E₀⟩⟩ := moment_three_given_charge_equiv hF he _ W₀ u hu w hw T ρ hρ hAct
  obtain ⟨β₁,⟨E₁⟩⟩ := moment_two_given_charge_equiv hF he _ W₁ u hu a ha.pow_eq_one
    (ha.ne_one (by decide)) w hw T ρ hρ hρU hAct
  let α := β₀.symm.trans β₁
  obtain ⟨Eα⟩ := hIdentity α
  let U := (WidthResidual (widthGroup G (m+1))).subtype.comp u
  have hm : 8 ≤ m := W₁.rank_ge
  letI : Group.IsPerfect (StandardSU F m) :=
    NativeWeilFusionCapacity.standardSU_perfect (r := m) hF ((by decide : 5 ≤ 8).trans hm)
  have hd : 3 ≤ oddLogicalChargeDegree hn a :=
    (by decide : 3 ≤ 5).trans W₁.degree_ge
  obtain ⟨J,hJ⟩ := oddBell_exchanges_nonreal_charges_on_perfect G hn hexact hG B a ha
    hd hI hM U
  let C := ρ.comp β₁.toMonoidHom
  let hC (g : StandardSU F m) := hρ (β₁ g)
  let S := spinEigenspaceEquiv he canonicalCubicUnary canonicalCubicUnary_unitary canonicalCubicUnary_det a
  have hS (g : StandardSU F m) (x : cubicChargeEigenspace m a) :
      S (actualCubicChargeAction C hC a g x) = actualCubicChargeAction C hC (star a) g (S x) := by
    apply Subtype.ext
    exact spinAction_commutes_of_fixed (ρ (β₁ g))
      (DFunLike.congr_fun (canonical_cubic_spin_fixes hF (by omega) w hw T ρ hρ hAct) (β₁ g)) x.val
  let E₂ := exact_match_of_semilinear_partners
    ((oddChargeRepresentation G hn hG a).comp U) ((oddChargeRepresentation G hn hG (star a)).comp U)
    (actualCubicChargeAction C hC a) (actualCubicChargeAction C hC (star a)) J S hJ hS E₁
  have E₀' : Representation.Equiv ((oddChargeRepresentation G hn hG 1).comp U)
      (actualCubicChargeAction C hC 1) := by
    refine Representation.Equiv.mk (E₀.toLinearEquiv.trans Eα.toLinearEquiv) (fun g => ?_)
    apply LinearMap.ext
    intro x
    have h₁ := LinearMap.congr_fun (E₀.toIntertwiningMap.isIntertwining' g) x
    have h₂ := LinearMap.congr_fun (Eα.toIntertwiningMap.isIntertwining' (β₀ g)) (E₀ x)
    change Eα (E₀ ((oddChargeRepresentation G hn hG 1) (U g) x)) =
      actualCubicChargeAction ρ hρ 1 (β₁ g) (Eα (E₀ x))
    change E₀ ((oddChargeRepresentation G hn hG 1) (U g) x) =
      actualCubicChargeAction ρ hρ 1 (β₀ g) (E₀ x) at h₁
    change Eα (actualCubicChargeAction ρ hρ 1 (β₀ g) (E₀ x)) =
      actualCubicChargeAction ρ hρ 1 (α (β₀ g)) (Eα (E₀ x)) at h₂
    have hβα : α (β₀ g) = β₁ g := congrArg β₁ (β₀.symm_apply_apply g)
    rw [hβα] at h₂
    rw [h₁]
    exact h₂
  let Match (z : ℂ) := Representation.Equiv ((oddChargeRepresentation G hn hG z).comp U)
    (actualCubicChargeAction C hC z)
  have transport {z z' : ℂ} (hz : z = z') (E : Match z') : Nonempty (Match z) :=
    ⟨(congrArg Match hz).mpr E⟩
  refine ⟨β₁,fun i => ?_⟩
  change Nonempty (Match (a^i.val))
  fin_cases i
  · change Nonempty (Match (a^(0:ℕ)))
    exact transport (pow_zero a) E₀'
  · change Nonempty (Match (a^(1:ℕ)))
    exact transport (pow_one a) E₁
  · change Nonempty (Match (a^(2:ℕ)))
    exact transport (cubic_conj_eq_square ha.pow_eq_one).symm E₂

/-- Select the actual two faithful socles and the native Bell tensor
from the three good-width witnesses. -/
theorem oddCharge_simultaneous_canonical_match_of_witnesses
    (hF : Nat.card F=4) (G : GateLibrary) {m : ℕ} (he : Even m)
    (hn : Odd (m+1)) (hexact : HasExactUnaryCharacters G) (hG : ∀ g, Fixed (G.matrix g))
    [Fintype (widthGroup G (m+1))]
    (a : ℂ) (ha : IsPrimitiveRoot a 3)
    (M : ∀ i : Fin 3, OddChargeWeilWitness F G m hn hG (a^i.val))
    (u : StandardSU F m →* WidthResidual (widthGroup G (m+1))) (hu : Function.Surjective u)
    (w : Fˣ) (hw : w≠1) (R : GL (Fin m) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag m)
    (ρ : StandardSU F m →* AmbientGroup m)
    (hρ : ∀ g, Commute (cubicChargeUnit m) (ρ g))
    (hρU : FiniteMomentCommutant.IsUnitary ρ)
    (hAct : ∀ g, RealizesAction (standardSystem m) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hIdentity : ∀ α : MulAut (StandardSU F m),
      Nonempty (Representation.Equiv (actualCubicChargeAction ρ hρ 1)
        (actualCubicChargeAction (ρ.comp α.toMonoidHom) (fun g => hρ (α g)) 1))) :
    ∃ β : MulAut (StandardSU F m), ∀ i : Fin 3,
      Nonempty (Representation.Equiv
        ((oddChargeRepresentation G hn hG (a^i.val)).comp
          ((WidthResidual (widthGroup G (m+1))).subtype.comp u))
        (actualCubicChargeAction (ρ.comp β.toMonoidHom) (fun g => hρ (β g)) (a^i.val))) := by
  have witnessAt (i : Fin 3) (ζ : ℂ) (hζ : a^i.val = ζ) :
      OddChargeWeilWitness F G m hn hG ζ := by
    subst ζ
    exact M i
  let M₀ := witnessAt 0 1 (pow_zero a)
  let M₁ := witnessAt 1 a (pow_one a)
  obtain ⟨W₀⟩ := M₀.identity rfl
  obtain ⟨hM₁,⟨W₁⟩⟩ := M₁.nonidentity (ha.ne_one (by decide : 1 < 3))
  obtain ⟨bell⟩ := M₀.bell rfl
  have hI (i : Fin 3) : IsIrreducible (oddChargeRepresentation G hn hG (a^i.val)) := by
    let ζ := a^i.val
    let A := oddLogicalActualChargeUnitary G hn hG ζ
    have hD : 0 < oddLogicalChargeDegree hn ζ := by
      by_cases h : ζ=1
      · obtain ⟨E⟩ := (M i).identity h
        exact (show 0 < (5 : ℕ) by decide).trans_le E.degree_ge
      · obtain ⟨_,⟨E⟩⟩ := (M i).nonidentity h
        exact (show 0 < (5 : ℕ) by decide).trans_le E.degree_ge
    letI : Nonempty (Fin (oddLogicalChargeDegree hn ζ)) := ⟨⟨0,hD⟩⟩
    have hM : FiniteMoment.fourthMoment (fun g => (A g).val) < 4 := by
      by_cases h : ζ=1
      · obtain ⟨E⟩ := (M i).identity h
        have heq := (SourceFormNormalization.image_fourthMoment E.source).symm.trans E.moment
        rw [E.source_eq] at heq
        change FiniteMoment.fourthMoment (fun g => (A g).val)=3 at heq
        rw [heq]
        norm_num
      · rw [((M i).nonidentity h).1]
        norm_num
    exact isIrreducible_of_fourthMoment_lt_four (matrixUnits A) (fun g => (A g).property.1) hM
  exact oddCharge_simultaneous_canonical_match hF G he hn hexact hG a ha
    W₀ W₁ bell hI hM₁
    u hu w hw R hR ρ hρ hρU hAct hIdentity

/-- Simultaneous matching includes the centerless ambient rank. -/
theorem oddCharge_simultaneous_canonical_match_all_ranks
    (hF : Nat.card F=4) (G : GateLibrary) {m : ℕ} (he : Even m)
    (hn : Odd (m+1)) (hexact : HasExactUnaryCharacters G) (hG : ∀ g, Fixed (G.matrix g))
    [Fintype (widthGroup G (m+1))]
    (a : ℂ) (ha : IsPrimitiveRoot a 3)
    (M : ∀ i : Fin 3, OddChargeWeilWitness F G m hn hG (a^i.val))
    (u : StandardSU F m →* WidthResidual (widthGroup G (m+1))) (hu : Function.Surjective u)
    (w : Fˣ) (hw : w≠1) (R : GL (Fin m) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag m)
    (ρ : StandardSU F m →* AmbientGroup m)
    (hρ : ∀ g, Commute (cubicChargeUnit m) (ρ g))
    (hρU : FiniteMomentCommutant.IsUnitary ρ)
    (hAct : ∀ g, RealizesAction (standardSystem m) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g)) :
    ∃ β : MulAut (StandardSU F m), ∀ i : Fin 3,
      Nonempty (Representation.Equiv
        ((oddChargeRepresentation G hn hG (a^i.val)).comp
          ((WidthResidual (widthGroup G (m+1))).subtype.comp u))
        (actualCubicChargeAction (ρ.comp β.toMonoidHom) (fun g => hρ (β g)) (a^i.val)))  := by
  obtain ⟨D⟩ := (M 0).identity (by simp)
  have hm : 4 ≤ m := by have := D.rank_ge; omega
  exact oddCharge_simultaneous_canonical_match_of_witnesses hF G he hn hexact hG a ha M u hu
    w hw R hR ρ hρ hρU hAct
    (canonical_identity_charge_equiv_of_automorphism_all_ranks hF hm w hw R hR ρ hAct hρ)


end
end AdditiveDichotomyRebuild.NativeTetrahedral
