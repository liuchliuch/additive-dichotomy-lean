import AdditiveDichotomyRebuild.NativeTetrahedralOddNaturalRebase
import AdditiveDichotomyRebuild.NativeTetrahedralActualPermutationAnchor
import AdditiveDichotomyRebuild.NativeCanonicalWeilProjectiveAction

/-! Identify the actual canonical core element corresponding to an
anchored transposition with the projective physical permutation. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower Matrix Module Representation
open NativeCanonicalWeilOrbits NativeCanonicalWeilTrace NativeCanonicalWeilCenter
open NativeCanonicalWeilTypes NativeCanonicalPauliFrame NativeCanonicalWeilCentralizer
open NativeCyclicChargeNormalizer NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeTetrahedral NativePauliRankThreeCore NativeWeilFusionCapacity NativeFrameTowerTransport
open NativeDihedralSocleExtraction
open NativeFlowPlacementFamily (placementUnitHom)
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
variable {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1} {m : ℕ}

/-- The orthonormal prefix action of the actual canonical Weil source. -/
def CanonicalTetrahedralOddCore.prefixAction (D : CanonicalTetrahedralOddCore hF w hw m) :
    StandardSU F m →* ((Fin m→F) ≃ₗ[F] (Fin m→F)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin m→F)).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp
      ((SUid (unitaryInvolution F 2 1) m).subtype.comp (conjEquiv D.gramMatrix D.gram).toMonoidHom))

theorem CanonicalTetrahedralOddCore.prefixAction_injective
    (D : CanonicalTetrahedralOddCore hF w hw m) : Function.Injective D.prefixAction :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin m→F)).injective.comp
    (Matrix.GeneralLinearGroup.toLin.injective.comp
      (Subtype.val_injective.comp (conjEquiv D.gramMatrix D.gram).injective))

/-- The literal Hermitian form on the orthonormal prefix natural module. -/
def prefixHermitian (m : ℕ) :
    (Fin m→F) →ₛₗ[(sigmaFour F).toRingHom] (Fin m→F) →ₗ[F] F where
  toFun x :=
    { toFun := fun y => hermitianDot (sigmaFour F) x y
      map_add' y z := by simp [hermitianDot,mul_add,Finset.sum_add_distrib]
      map_smul' c y := by
        simp only [hermitianDot,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp [hermitianDot,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change hermitianDot _ (c • x) z = sigmaFour F c * hermitianDot _ x z
    simp [hermitianDot,Finset.mul_sum,mul_assoc,smul_eq_mul]

theorem prefixHermitian_isSymm (hF : Nat.card F=4) :
    (prefixHermitian (F:=F) m).IsSymm := by
  constructor
  intro x y
  have hinv : Function.Involutive (sigmaFour F) := unitaryInvolution_involutive hF
  change sigmaFour F (∑ i, sigmaFour F (x i)*y i)=∑ i, sigmaFour F (y i)*x i
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,hinv,mul_comm]

theorem prefixHermitian_separatingLeft : (prefixHermitian (F:=F) m).SeparatingLeft := by
  intro x hx
  funext i
  have h := hx (Pi.single i 1)
  change (∑ j, sigmaFour F (x j) * (Pi.single i 1 : Fin m→F) j)=0 at h
  have he : sigmaFour F (x i)=0 := by
    simpa [Pi.single_apply,mul_ite,Finset.sum_ite_eq'] using h
  exact (sigmaFour F).injective (he.trans (map_zero _).symm)

theorem CanonicalTetrahedralOddCore.prefixAction_preserves_hermitian
    (D : CanonicalTetrahedralOddCore hF w hw m) (g : StandardSU F m) (x y : Fin m→F) :
    prefixHermitian m (D.prefixAction g x) (D.prefixAction g y)=prefixHermitian m x y := by
  let M := (conjEquiv D.gramMatrix D.gram g).val
  have hForm (a b : Fin m→F) :
      gramForm (fourField hF) (1 : Matrix (Fin m) (Fin m) F) a b = prefixHermitian m a b := by
    rw [gramForm_apply,Matrix.one_mulVec]
    unfold dotProduct
    change (∑ i, (fourField hF).bar (a i)*b i) = ∑ i, sigmaFour F (a i)*b i
    apply Finset.sum_congr rfl
    intro i _
    rw [show (fourField hF).bar (a i)=sigmaFour F (a i) from
      ((fourField hF).bar_apply (a i)).trans (unitaryInvolution_apply F 2 1 (a i)).symm]
  rw [←hForm,←hForm]
  change gramForm (fourField hF) (1 : Matrix (Fin m) (Fin m) F) (M.val *ᵥ x) (M.val *ᵥ y) =
    gramForm (fourField hF) 1 x y
  apply (gramForm_isometry_iff (fourField hF) (1 : Matrix (Fin m) (Fin m) F) M.val).mpr ?_ x y
  have hbar : M.val.map (fourField hF).bar=M.val.map (unitaryInvolution F 2 1) := by
    ext i j
    exact ((fourField hF).bar_apply (M.val i j)).trans
      (unitaryInvolution_apply F 2 1 (M.val i j)).symm
  rw [hbar,Matrix.mul_one]
  exact (conjEquiv D.gramMatrix D.gram g).property.2

theorem CanonicalTetrahedralOddCore.action_commutes_cubic
    (D : CanonicalTetrahedralOddCore hF w hw m) (g : StandardSU F m) :
    Commute (D.action g) (cubicChargeUnit (m+1)) := by
  let p : Placement m (m+1) := NativeTetrahedral.leadingPlacement m 1
  have hC : Commute (tensorPower canonicalCubicUnary m) (D.evenAction g).val :=
    congrArg Units.val (D.evenCubic g).eq
  have hPlaced : Commute (cubicChargeUnit (m+1)) (placementUnitHom p (D.evenAction g)) := by
    apply Units.ext
    change tensorPower canonicalCubicUnary (m+1) * place p (D.evenAction g).val =
      place p (D.evenAction g).val * tensorPower canonicalCubicUnary (m+1)
    exact (tensorPower_commute_place p canonicalCubicUnary hC).eq
  exact (D.physicalCubic.mul_left hPlaced.symm).mul_left D.physicalCubic.inv_left

/-- The exact ordinary cover gives the faithful natural action needed
for the original spectator and permutation argument. -/
theorem CanonicalTetrahedralOddCore.exists_actual_permutation_coordinates
    {s : ℕ} (D : CanonicalTetrahedralOddCore hF w hw (s+2))
    (G : GateLibrary) (hs : 5 ≤ s) (h₃ : 3 ∣ s) (hn : Odd ((s+2)+1))
    (f : StandardSU F s →* widthGroup G (s+1)) (hf : Function.Injective f)
    (e : StandardSU F (s+2) ≃* WidthResidual (widthGroup G ((s+2)+1)))
    (π : widthGroup G ((s+2)+1) →* WidthResidual (widthGroup G ((s+2)+1)))
    (hπ : ∀ u : WidthResidual (widthGroup G ((s+2)+1)), π u.val = u)
    (hπi : Function.Injective (π.comp (physicalWidthPermutation G ((s+2)+1)))) :
    ∃ E : supportedSumZero (F:=F) (I:=Fin ((s+2)+1)) Finset.univ ≃ₗ[F] (Fin (s+2)→F),
      (∀ x y, hermitianDot (unitaryInvolution F 2 1) (E x) (E y) =
        wireSumZeroHermitian (s+2) x y) ∧
      ∀ p x, D.prefixAction (e.symm (π (physicalWidthPermutation G ((s+2)+1) p))) (E x) =
        E (wirePermutationNatural (s+2) p x) := by
  let ν := D.prefixAction.comp e.symm.toMonoidHom
  have hν : Function.Injective ν := D.prefixAction_injective.comp e.symm.injective
  have hD (g) (x y : Fin (s+2)→F) :
      prefixHermitian (s+2) (ν g x) (ν g y)=prefixHermitian (s+2) x y :=
    D.prefixAction_preserves_hermitian (e.symm g) x y
  have hdim : finrank F (Fin (s+2)→F) = s+2 := by simp
  exact actual_projected_permutation_wire_anchor G hF hs h₃ hn w hw f hf π hπ hπi ν hν hdim
    (prefixHermitian (s+2)) (prefixHermitian_isSymm hF) prefixHermitian_separatingLeft hD

/-- The physical projective Weil representative of the anchored
canonical permutation is the literal physical wire permutation. -/
theorem CanonicalTetrahedralOddCore.project_eq_permutation_of_anchor
    (hn : Odd (m+1)) (D : CanonicalTetrahedralOddCore hF w hw m)
    (E : supportedSumZero (F:=F) (I:=Fin (m+1)) Finset.univ ≃ₗ[F] (Fin m→F))
    (hFrame : ∀ x, D.naturalFrame (Fin.snoc (E x) 0)=x.val)
    (g : StandardSU F m) (π : Equiv.Perm (Fin (m+1)))
    (hπ : ∀ x, D.prefixAction g (E x)=E (wirePermutationNatural m π x)) :
    project (D.action g)=project (physicalPermutationHom (m+1) π) := by
  let n := m+1
  let A := oddNaturalAction D.naturalFrame (D.prefixAction g)
  let e := (Matrix.GeneralLinearGroup.toLin (n:=Fin n) (R:=F)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin n→F))
  let M := e.symm A
  have hM : M.val=(π⁻¹).permMatrix F := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    have hm := DFunLike.congr_fun (congrArg LinearEquiv.toLinearMap (e.apply_symm_apply A)) x
    change M.val *ᵥ x = A x at hm
    change M.val *ᵥ x = (π⁻¹).permMatrix F *ᵥ x
    rw [hm,Matrix.permMatrix_mulVec]
    funext i
    exact anchored_oddNaturalAction_apply hn E D.naturalFrame D.ones hFrame π (D.prefixAction g) hπ x i
  let β := generalLinearWeilBinaryAction hF w hw n M
  have hβ : β = MulAut.congr (binaryFieldLabelEquiv hF w hw n).symm (linearLabelAction A) := by
    change MulAut.congr _ (linearLabelAction (e M)) =
      MulAut.congr _ (linearLabelAction A)
    rw [e.apply_symm_apply]
  let τ := canonicalCubicBinaryAction hF w hw n
  have hτfree (p : BinaryLabel n) (hτ : τ p=p) : p=1 := by
    let f := binaryFieldLabelEquiv hF w hw n
    apply f.injective
    rw [map_one]
    apply scalarLabel_fixedFree w hw
    change linearLabelAction (scalarLinearAction w) (f p)=f p
    exact (f.apply_symm_apply _).symm.trans (congrArg f hτ)
  apply commuting_lift_unique (standardSystem n) _ _ (cubicChargeUnit n) β τ
    (hβ.symm ▸ D.actionPauli g) (physicalPermutation_realizes_fourField hF w hw π M hM)
    (canonicalCubicBinaryAction_realized hF w hw) ((D.action_commutes_cubic g).map project) ?_ hτfree
  apply Commute.map
  change Commute (physicalPermutationHom n π) (cubicChargeUnit n)
  apply Units.ext
  exact (tensorPower_commutes_physicalPermutation canonicalCubicUnary π).symm

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
