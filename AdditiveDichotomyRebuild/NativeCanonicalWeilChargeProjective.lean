import AdditiveDichotomyRebuild.NativeCanonicalWeilChargeRootFamily

/-! Projective Pauli lifts commuting with the charge operator induce a
well-defined projective action on its literal eigenspace. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Matrix Module GateSemantics ProjectiveTower NativeCanonicalWeilCenter
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeClassTwoOperatorSystemRepresentatives
open NativeCanonicalWeilTypes FormConventionBridge
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

abbrev cubicChargeEigenspace (n : ℕ) (ζ : ℂ) :=
  (collectiveOperator canonicalCubicUnary n).eigenspace ζ

abbrev cubicChargeIndex (n : ℕ) (ζ : ℂ) := Fin (finrank ℂ (cubicChargeEigenspace n ζ))

abbrev cubicChargeUnit (n : ℕ) : MatUnit (Bits n) :=
  collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary

abbrev cubicChargeCentralizer (n : ℕ) : Subgroup (MatUnit (Bits n)) :=
  Subgroup.centralizer ({cubicChargeUnit n}:Set (MatUnit (Bits n)))

private def matrixToOperator (n : ℕ) : MatUnit (Bits n)→*Module.End ℂ (Bits n→ℂ) :=
  (Matrix.toLinAlgEquiv' (R:=ℂ) (n:=Bits n)).toMonoidHom.comp (Units.coeHom _)

def cubicChargeCentralizingUnit (A : MatUnit (Bits n)) (hA : Commute (cubicChargeUnit n) A) :
    cubicChargeCentralizer n :=
  ⟨A,by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hA.eq⟩

private def cubicChargeRestriction (n : ℕ) (ζ : ℂ) :
    cubicChargeCentralizer n→*Module.End ℂ (cubicChargeEigenspace n ζ) where
  toFun A := commutingEigenspaceRestriction (collectiveOperator canonicalCubicUnary n)
    (matrixToOperator n A.val) ζ
    ((show Commute (cubicChargeUnit n) A.val from A.property _ (Set.mem_singleton _)).map
      (matrixToOperator n))
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change matrixToOperator n 1 x.val=x.val
    rw [map_one]
    rfl
  map_mul' A B := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change matrixToOperator n (A.val*B.val) x.val=
      matrixToOperator n A.val (matrixToOperator n B.val x.val)
    rw [map_mul]
    rfl

/-- The literal restriction, in the fixed basis of the actual eigenspace. -/
def cubicChargeRestrictionUnit (n : ℕ) (ζ : ℂ) :
    cubicChargeCentralizer n→*MatUnit (cubicChargeIndex n ζ) :=
  ((LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ (cubicChargeEigenspace n ζ))).toMonoidHom.comp
    (cubicChargeRestriction n ζ)).toHomUnits

theorem cubicChargeRestrictionUnit_val (ζ : ℂ) (A : MatUnit (Bits n))
    (hA : Commute (cubicChargeUnit n) A) :
    (cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit A hA) : Mat (cubicChargeIndex n ζ)) =
      LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ (cubicChargeEigenspace n ζ))
        (commutingEigenspaceRestriction (collectiveOperator canonicalCubicUnary n)
          (Matrix.toLinAlgEquiv' (A:QubitMatrix n)) ζ (hA.map (matrixToOperator n))) := rfl

private theorem cubicChargeRestriction_scalar (ζ : ℂ) (c : ℂˣ) :
    cubicChargeRestrictionUnit n ζ
      (cubicChargeCentralizingUnit (scalarHom c) (scalarMatrixUnit_commute c (cubicChargeUnit n)).symm)=
      scalarHom c := by
  apply Units.ext
  rw [cubicChargeRestrictionUnit_val]
  conv_rhs => change (c : ℂ) • (1 : Mat (cubicChargeIndex n ζ))
  have he : matrixToOperator n (scalarHom c)=(c:ℂ)•(1:Module.End ℂ (Bits n→ℂ)) := by
    change Matrix.toLinAlgEquiv' ((c:ℂ)•(1:QubitMatrix n))=_
    rw [map_smul,map_one]
  have hR : commutingEigenspaceRestriction (collectiveOperator canonicalCubicUnary n)
      (matrixToOperator n (scalarHom c)) ζ
      ((show Commute (cubicChargeUnit n) (scalarHom c) from
        (scalarMatrixUnit_commute c (cubicChargeUnit n)).symm).map (matrixToOperator n))=
      (c:ℂ)•(1:Module.End ℂ (cubicChargeEigenspace n ζ)) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change matrixToOperator n (scalarHom c) x.val=(c:ℂ)•x.val
    rw [he]
    rfl
  change (LinearMap.toMatrixAlgEquiv _) (commutingEigenspaceRestriction _
    (matrixToOperator n (scalarHom c)) ζ _) = _
  rw [hR,map_smul,map_one]

/-- Restrictions of two commuting representatives on the same ray
again lie on the same ray. -/
theorem cubicChargeRestriction_project_eq (ζ : ℂ) (A B : MatUnit (Bits n))
    (hA : Commute (cubicChargeUnit n) A) (hB : Commute (cubicChargeUnit n) B)
    (he : project A=project B) :
    project (cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit A hA))=
      project (cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit B hB)) := by
  rcases isEmpty_or_nonempty (cubicChargeIndex n ζ) with hι | hι
  · letI := hι
    apply congrArg project
    apply Units.ext
    funext i
    exact isEmptyElim i
  · letI := hι
    obtain ⟨c,hc⟩ := (project_eq_iff A B).mp he
    have hS : Commute (cubicChargeUnit n) (scalarHom c) :=
      (scalarMatrixUnit_commute c (cubicChargeUnit n)).symm
    have h : cubicChargeCentralizingUnit A hA=
        cubicChargeCentralizingUnit (scalarHom c) hS*cubicChargeCentralizingUnit B hB := Subtype.ext hc
    rw [h,map_mul,map_mul,cubicChargeRestriction_scalar,project_scalar,one_mul]

variable {H : Type*} [Group H]

/-- Restrict a projective action through any family of commuting Pauli
lifts. Multiplication uses the projective action on the full tensor space. -/
def cubicChargeProjectiveAction (ζ : ℂ) («Π» : H→*ProjectiveMatrixGroup (Bits n))
    (U : H→MatUnit (Bits n)) (hU : ∀ g, project (U g)=«Π» g)
    (hC : ∀ g, Commute (cubicChargeUnit n) (U g)) :
    H→*ProjectiveMatrixGroup (cubicChargeIndex n ζ) where
  toFun g := project (cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (U g) (hC g)))
  map_one' := by
    have he : project (U 1)=project (1:MatUnit (Bits n)) := by rw [hU,map_one,map_one]
    rw [cubicChargeRestriction_project_eq ζ _ 1 (hC 1) (Commute.one_right _) he]
    change project (cubicChargeRestrictionUnit n ζ 1)=1
    rw [map_one,map_one]
  map_mul' g k := by
    have he : project (U (g*k))=project (U g*U k) := by rw [hU,map_mul,map_mul,hU,hU]
    rw [cubicChargeRestriction_project_eq ζ _ (U g*U k) (hC _) ((hC g).mul_right (hC k)) he]
    change project (cubicChargeRestrictionUnit n ζ
      (cubicChargeCentralizingUnit (U g) (hC g)*cubicChargeCentralizingUnit (U k) (hC k))) = _
    rw [map_mul,map_mul]

theorem cubicChargeProjectiveAction_eq (ζ : ℂ) («Π» : H→*ProjectiveMatrixGroup (Bits n))
    (U : H→MatUnit (Bits n)) (hU : ∀ g, project (U g)=«Π» g)
    (hC : ∀ g, Commute (cubicChargeUnit n) (U g)) (g : H)
    (A : MatUnit (Bits n)) (hA : Commute (cubicChargeUnit n) A) (hproj : project A=«Π» g) :
    cubicChargeProjectiveAction ζ «Π» U hU hC g=
      project (cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit A hA)) :=
  cubicChargeRestriction_project_eq ζ _ _ (hC g) hA ((hU g).trans hproj.symm)

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
