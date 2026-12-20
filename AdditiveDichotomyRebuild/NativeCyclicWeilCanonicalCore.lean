import AdditiveDichotomyRebuild.NativeCyclicWeilCanonicalCubic
import AdditiveDichotomyRebuild.NativeCyclicWeilCoreDescent
import AdditiveDichotomyRebuild.NativeCyclicBlockCenterCanonical

/-! The literal binary canonical lift provides the ordinary Weil core
and its three-dimensional commutant in antidiagonal natural coordinates. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix ProjectiveTower NativeCanonicalPauliFrame
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes NativeCanonicalWeilTrace
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace NativeCanonicalWeilCentralizer
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private def reindexPauliSystem {P R J : Type*} [CommGroup P] [CommGroup R] [Fintype P]
    [DecidableEq P] [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (s : System P J) (e : R ≃* P) : System R J where
  representative p := s.representative (e p)
  unitary p := s.unitary (e p)
  pairing :=
    { toFun := fun x => (s.pairing (e x)).comp e.toMonoidHom
      map_one' := by ext p; simp
      map_mul' := fun x y => by ext p; simp }
  pairing_injective := by
    intro p q h
    apply e.injective
    apply s.pairing_injective
    apply MonoidHom.ext
    intro r
    obtain ⟨u,rfl⟩ := e.surjective r
    exact congrArg (fun f : R →* ℂˣ => f u) h
  conjugation g p := s.conjugation (e g) (e p)
  cardinality := (Fintype.card_congr e.toEquiv).trans s.cardinality

private theorem realizes_reindexed_pauli {P R J : Type*} [CommGroup P] [CommGroup R] [Fintype P]
    [DecidableEq P] [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] [Nonempty J]
    (s : System P J) (e : R ≃* P) (A : MatUnit J) (α : MulAut P) (β : MulAut R)
    (hA : RealizesAction s A α) (he : ∀ p, e (β p) = α (e p)) :
    RealizesAction (reindexPauliSystem s e) A β := by
  apply (realizesAction_iff _ _ _).mpr
  intro p
  change MulAut.conj (project A) (labelProjective s (e p)) = labelProjective s (e (β p))
  rw [he]
  exact (realizesAction_iff _ _ _).mp hA (e p)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

private def naturalLabelToBinary (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) (R : GL (Fin n) F) :
    Labels F n ≃* BinaryLabel n :=
  (linearLabelAction (Matrix.GeneralLinearGroup.toLin R).toLinearEquiv).trans
    (binaryFieldLabelEquiv hF w hw n).symm

private theorem naturalLabelToBinary_SUnaturality
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) (R : GL (Fin n) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
    (g : StandardSU F n) (p : Labels F n) :
    naturalLabelToBinary hF w hw R (linearLabelAction (naturalSUAction (unitaryInvolution F 2 1) g) p) =
    canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g (naturalLabelToBinary hF w hw R p) := by
  let e := binaryFieldLabelEquiv hF w hw n
  let B := (Matrix.GeneralLinearGroup.toLin R).toLinearEquiv
  let q := naturalLabelToBinary hF w hw R p
  have hq : (e q).toAdd = R.val *ᵥ p.toAdd := by
    change (e (e.symm (linearLabelAction B p))).toAdd = _
    rw [e.apply_symm_apply,linearLabelAction_toAdd]
    rfl
  apply e.injective
  apply Multiplicative.toAdd.injective
  rw [canonicalWeilBinaryAction_field_apply,hq]
  change (e (e.symm (linearLabelAction B (linearLabelAction (naturalSUAction (unitaryInvolution F 2 1) g) p)))).toAdd =
    (conjEquiv R hR g).val.val *ᵥ (R.val *ᵥ p.toAdd)
  rw [e.apply_symm_apply,linearLabelAction_toAdd,linearLabelAction_toAdd]
  change R.val *ᵥ (g.val.val *ᵥ p.toAdd) = (R*g.val*R⁻¹).val *ᵥ (R.val *ᵥ p.toAdd)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  have he : R*g.val = (R*g.val*R⁻¹)*R := by group
  exact congrArg (fun A : GL (Fin n) F => A.val *ᵥ p.toAdd) he

omit [DecidableEq F] in
private theorem naturalLabelToBinary_scalar_naturality
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) (R : GL (Fin n) F) (p : Labels F n) :
    naturalLabelToBinary hF w hw R (linearLabelAction (scalarLinearAction w) p) =
      canonicalCubicBinaryAction hF w hw n (naturalLabelToBinary hF w hw R p) := by
  let e := binaryFieldLabelEquiv hF w hw n
  let B := (Matrix.GeneralLinearGroup.toLin R).toLinearEquiv
  apply e.injective
  apply Multiplicative.toAdd.injective
  change (e (e.symm (linearLabelAction B (linearLabelAction (scalarLinearAction w) p)))).toAdd =
    (e (e.symm (linearLabelAction (scalarLinearAction w) (e (e.symm (linearLabelAction B p)))))).toAdd
  rw [e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply]
  exact congrArg Multiplicative.toAdd (linearLabel_commute_scalar B w p)

/-- The ordinary canonical Weil properties at every rank, including
when the standard special unitary group has trivial scalar center. -/
theorem canonical_WeilCore_without_center (hF : Nat.card F = 4) (hn : 3 ≤ n)
    (w : Fˣ) (hw : w ≠ 1) (R : GL (Fin n) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
    (ρ : StandardSU F n →* AmbientGroup n) (hUρ : FiniteMomentCommutant.IsUnitary ρ)
    (hρ : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hρQ : ∀ g, Commute (project (ρ g))
      (project (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary))) :
    ∃ core : CyclicWeilCore F n canonicalCubicUnary, core.action = ρ := by
  let e := naturalLabelToBinary hF w hw R
  let s := reindexPauliSystem (standardSystem n) e
  have hAct (g : StandardSU F n) : RealizesAction s (ρ g)
      (linearLabelAction (naturalSUAction (unitaryInvolution F 2 1) g)) :=
    realizes_reindexed_pauli (standardSystem n) e _ _ _ (hρ g)
      (naturalLabelToBinary_SUnaturality hF w hw R hR g)
  have hD : RealizesAction s (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)
      (linearLabelAction (scalarLinearAction w)) :=
    realizes_reindexed_pauli (standardSystem n) e _ _ _ (canonicalCubicBinaryAction_realized hF w hw)
      (naturalLabelToBinary_scalar_naturality hF w hw R)
  exact ⟨CyclicWeilCore.ofPauli hF hn canonicalCubicUnary canonicalCubicUnary_unitary
    canonicalCubicUnary_trace ρ hUρ s w hw hAct hD hρQ,rfl⟩

/-- The binary canonical lift, obtained at a pinned orthonormal change of
coordinates, has the ordinary cyclic-core properties for the actual SU. -/
theorem canonical_WeilCore_and_projective_center (hF : Nat.card F = 4) (hn : 3 ≤ n) (h₃ : 3 ∣ n)
    (w : Fˣ) (hw : w ≠ 1) (R : GL (Fin n) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
    (ρ : StandardSU F n →* AmbientGroup n) (hUρ : FiniteMomentCommutant.IsUnitary ρ)
    (hρ : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hρQ : ∀ g, Commute (project (ρ g))
      (project (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary))) :
    ∃ core : CyclicWeilCore F n canonicalCubicUnary, core.action = ρ ∧
      project (ρ (cubicScalarSU hF h₃ w)) =
        project (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) := by
  let e := naturalLabelToBinary hF w hw R
  let s := reindexPauliSystem (standardSystem n) e
  have hAct (g : StandardSU F n) : RealizesAction s (ρ g)
      (linearLabelAction (naturalSUAction (unitaryInvolution F 2 1) g)) :=
    realizes_reindexed_pauli (standardSystem n) e _ _ _ (hρ g)
      (naturalLabelToBinary_SUnaturality hF w hw R hR g)
  have hD : RealizesAction s (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)
      (linearLabelAction (scalarLinearAction w)) :=
    realizes_reindexed_pauli (standardSystem n) e _ _ _ (canonicalCubicBinaryAction_realized hF w hw)
      (naturalLabelToBinary_scalar_naturality hF w hw R)
  refine ⟨CyclicWeilCore.ofPauli hF hn canonicalCubicUnary canonicalCubicUnary_unitary
    canonicalCubicUnary_trace ρ hUρ s w hw hAct hD hρQ,rfl,?_⟩
  exact canonical_projective_cubic_center hF h₃ w hw ρ canonicalCubicUnary
    canonicalCubicUnary_unitary s hAct hD hρQ

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
