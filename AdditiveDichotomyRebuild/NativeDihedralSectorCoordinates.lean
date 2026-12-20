import AdditiveDichotomyRebuild.NativeDihedralOriginalModels
import AdditiveDichotomyRebuild.NativeMultiplicitySliceRealization

/-! Concrete coordinate changes for the physical and paired dihedral
multiplicity actions. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics Representation FiniteCharacterMultiplicity
open ProjectiveTower NativeUnaryBootstrapAssembly
open NativeFusionVisibility TensorSquareReduction NativeMultiplicityOccurrence
open NativeMultiplicitySliceRealization UnaryBootstrapSpectralGap
open DesignCommutantGenerators TensorMonomialReflection ActualUnaryBootstrap
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false

section Equivalence

variable {P L V H H' : Type} [Group P] [Group L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup H'] [Module ℂ H']
  {σ : Representation ℂ L H} {σ' : Representation ℂ L H'}
  {η : Representation ℂ P H} {η' : Representation ℂ P H'}
  {hcomm : ∀ g a, Commute (η g) (σ a)} {hcomm' : ∀ g a, Commute (η' g) (σ' a)}

/-- A change of physical coordinates intertwining both actions induces
the actual equivalence on the Hom-space actions. -/
def multiplicityEquivOfPhysicalEquiv (τ : Representation ℂ L V)
    (c : Representation.Equiv σ σ') (h : ∀ g x, c (η g x) = η' g (c x)) :
    Representation.Equiv (multiplicityAction (commutingAction η hcomm) τ)
      (multiplicityAction (commutingAction η' hcomm') τ) where
  toLinearEquiv := intertwiningCongrRight τ c
  isIntertwining' g := by
    ext f x
    exact h g (f x)

end Equivalence

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)
variable (he : HasExactUnaryCharacters G)

private def pairedCoordinates (k : ℕ) :
    State k ⊗[ℂ] State k ≃ₗ[ℂ] State (k + k) :=
  tensorCoordinates.trans (LinearEquiv.funCongrLeft ℂ ℂ (bitsBlockEquiv k k))

private theorem pairedCoordinates_apply (k : ℕ) (A : QubitMatrix (k + k))
    (x : State k ⊗[ℂ] State k) :
    pairedCoordinates k (physicalBlockOperator k A x) =
      Matrix.toLin' A (pairedCoordinates k x) := by
  change (LinearEquiv.funCongrLeft ℂ ℂ (bitsBlockEquiv k k))
      (tensorCoordinates (matrixToTensorEnd (Matrix.reindexAlgEquiv ℂ ℂ (bitsBlockEquiv k k) A) x)) = _
  rw [matrixToTensorEnd_coordinates, Matrix.coe_reindexAlgEquiv, Matrix.toLin'_reindex]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pairedCoordinates, LinearEquiv.trans_apply]
  rw [← LinearEquiv.funCongrLeft_symm]
  exact LinearEquiv.apply_symm_apply _ _

private def pairedGaugeEquiv
    (L : Subgroup FiniteCharacterAsymptotics.U2) (k : ℕ) :
    Representation.Equiv ((physicalRepresentation L k).tprod (physicalRepresentation L k))
      (physicalRepresentation L (k + k)) where
  toLinearEquiv := pairedCoordinates k
  isIntertwining' a := by
    apply LinearMap.ext
    intro x
    let U := tensorPower (FiniteCharacterAsymptotics.matrix a.val) k
    have h : physicalBlockOperator k (tensorPower (FiniteCharacterAsymptotics.matrix a.val) (k + k)) =
        TensorProduct.map (Matrix.toLin' U) (Matrix.toLin' U) :=
      physicalBlockOperator_of_entries _ U U (TensorFrameReflection.tensorPower_add_apply _ k k)
    change pairedCoordinates k (TensorProduct.map (Matrix.toLin' U) (Matrix.toLin' U) x) = _
    rw [← h]
    exact pairedCoordinates_apply k _ x

/-- The doubled-width multiplicity from the two blocks has the exact
ordinary action at width k+k under physical tensor coordinates. -/
def pairedMultiplicityEquiv {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (characterLift G hf hm) V) (k : ℕ) :
    Representation.Equiv
      (multiplicityAction (commutingAction (physicalWidthActionTensor G k)
        (physicalWidthActionTensor_commutes G hf hm he k)) τ)
      (multiplicityAction (commutingAction (physicalWidthAction G (k + k))
        (physicalWidthAction_commutes G hf hm he (k + k))) τ) :=
  multiplicityEquivOfPhysicalEquiv τ (pairedGaugeEquiv _ k)
    (fun g x => pairedCoordinates_apply k (g.val : QubitMatrix (k + k)) x)

private def physicalGaugeBulkEquiv (κ : ℝ) (n : ℕ)
    (hB : CanonicalNativeBulk.bulk G κ n = ⊤) :
    Representation.Equiv (physicalRepresentation (characterLift G hf hm) n)
      (bulkLift G hf hm he κ n) where
  toLinearEquiv := (physicalLiftEquiv (characterLift G hf hm) n).toLinearEquiv.trans
    (LinearEquiv.ofTop (CanonicalNativeBulk.bulk G κ n) hB).symm
  isIntertwining' a := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

/-- Once the canonical bulk is full, its known physical slice represents
the same multiplicity action as the literal computational matrices. -/
def fullBulkMultiplicityEquiv {V : Type} [AddCommGroup V] [Module ℂ V]
    (κ : ℝ) (τ : Representation ℂ (characterLift G hf hm) V) (n : ℕ)
    (hB : CanonicalNativeBulk.bulk G κ n = ⊤) :
    Representation.Equiv
      (multiplicityAction (commutingAction (physicalWidthAction G n)
        (physicalWidthAction_commutes G hf hm he n)) τ)
      (multiplicity G hf hm he κ τ n) :=
  multiplicityEquivOfPhysicalEquiv (η' := bulkGamma G hf hm he κ n)
    (hcomm' := (sourceHypotheses G hf hm he).bulk_actions_commute κ n) τ
    (physicalGaugeBulkEquiv G hf hm he κ n hB) (fun _ _ => Subtype.ext rfl)

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
