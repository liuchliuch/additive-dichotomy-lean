import AdditiveDichotomyRebuild.NativeCyclicWeilCanonicalPlacement
import AdditiveDichotomyRebuild.NativeCyclicWeilCoordinateClifford
import AdditiveDichotomyRebuild.NativeCyclicWeilCoordinateAlignmentTower

/-! One physical Clifford makes the torus-selected natural basis into
the fixed canonical Pauli coordinates before comparing every block. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix ProjectiveTower MonomialCircuitEstimator
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes NativeCanonicalWeilTrace
open NativeCanonicalPauliFrame NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace NativeCanonicalWeilCentralizer NativeFlowPlacementFamily
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

theorem projective_canonical_cubic_core_injective (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1)
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hρ : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw T g)) :
    Function.Injective (fun g => project (ρ g)) := by
  intro g h he
  change project (ρ g) = project (ρ h) at he
  let s := standardSystem n
  let e := binaryFieldLabelEquiv hF w hw n
  let α := canonicalWeilBinaryAction hF w hw T
  have hA (p : BinaryLabel n) : α g p = α h p := by
    have hg' := (realizesAction_iff s _ _).mp (hρ g) p
    have hh' := (realizesAction_iff s _ _).mp (hρ h) p
    rw [he] at hg'
    exact projective_representatives_injective s (hg'.symm.trans hh')
  apply T.injective
  apply Subtype.ext
  apply Units.ext
  apply (Matrix.toLinAlgEquiv' (R := F) (n := Fin n)).injective
  apply LinearMap.ext
  intro x
  obtain ⟨p,hp⟩ := e.surjective (Multiplicative.ofAdd x)
  have hq := congrArg (fun p : BinaryLabel n => (e p).toAdd) (hA p)
  change (e (canonicalWeilBinaryAction hF w hw T g p)).toAdd =
    (e (canonicalWeilBinaryAction hF w hw T h p)).toAdd at hq
  rw [canonicalWeilBinaryAction_field_apply,canonicalWeilBinaryAction_field_apply,hp] at hq
  exact hq

private theorem conjugationHom_mul_apply (A B u : AmbientGroup n) :
    conjugationHom (A*B) u = conjugationHom A (conjugationHom B u) := by
  change (A*B)*u*(A*B)⁻¹ = A*(B*u*B⁻¹)*A⁻¹
  group

private theorem project_conjugationHom (A u : AmbientGroup n) :
    project (conjugationHom A u) = MulAut.conj (project A) (project u) := by
  change project (A*u*A⁻¹) = project A * project u * (project A)⁻¹
  simp only [map_mul,map_inv]

/-- If the represented physical torus has its coordinate weights, a
single charge-preserving Clifford aligns every actual placed perfect
block with the corresponding canonical ordinary Weil block. -/
theorem canonical_blockAlignment_of_rebased_torus_with_normalizer
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 5 ≤ k) (h₃ : 3 ∣ k)
    (w : Fˣ) (hw : w ≠ 1) (C : AmbientGroup (k+k))
    (P R : GL (Fin (k+k)) F)
    (hP : conjTr (unitaryInvolution F 2 1) P.val * P.val = antidiag (k+k))
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag (k+k))
    (ρ : StandardSU F (k+k) →* AmbientGroup (k+k))
    (hρ : ∀ g, RealizesAction (standardSystem (k+k)) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hρQ : ∀ g, Commute (project (ρ g))
      (project (collectiveUnit canonicalCubicUnary (k+k) canonicalCubicUnary_unitary)))
    (m : ℕ)
    (hCore : ((derivedSeries (widthGroup G (k+k)) m).map
      ((conjugationHom C).comp (widthGroup G (k+k)).subtype)) ≤ ρ.range)
    (a : F) (ha : a ≠ 1)
    (hTorus : ∀ t : Exponents (k+k), t ∈ sumZero (k+k) → ∃ g : StandardSU F (k+k),
      project (conjugationHom C (cubicTorus canonicalCubicUnary canonicalCubicUnary_unitary
        canonicalCubicUnary_cube (Multiplicative.ofAdd t))) = project (ρ g) ∧
      (conjEquiv P hP g).val.val = Matrix.diagonal (fun i => a ^ (t i).val))
    (U : ∀ J : Finset (Fin (k+k)), StandardSU F J.card ≃* SUid (unitaryInvolution F 2 1) J.card)
    (u v : ∀ J : Finset (Fin (k+k)), StandardSU F J.card →* AmbientGroup J.card)
    (huWidth : ∀ J : Finset (Fin (k+k)), J.card = k → ∀ g, u J g ∈ widthGroup G J.card)
    (ω : Fˣ) (hω : ω ≠ 1)
    (huZ : ∀ (J : Finset (Fin (k+k))) (hJ : J.card = k),
      project (u J (cubicScalarSU hF (hJ.symm ▸ h₃) ω)) =
        project (collectiveUnit canonicalCubicUnary J.card canonicalCubicUnary_unitary))
    (hV : ∀ J : Finset (Fin (k+k)), J.card = k → FiniteMomentCommutant.IsUnitary (v J))
    (hv : ∀ (J : Finset (Fin (k+k))), J.card = k → ∀ g, RealizesAction (standardSystem J.card) (v J g)
      (canonicalWeilBinaryAction hF w hw (U J) g))
    (hvQ : ∀ (J : Finset (Fin (k+k))), J.card = k → ∀ g, Commute (project (v J g))
      (project (collectiveUnit canonicalCubicUnary J.card canonicalCubicUnary_unitary))) :
    ∃ W : Matrix.unitaryGroup (Bits (k+k)) ℂ, IsCliffordUnitary W.val ∧
      Commute W.val (tensorPower canonicalCubicUnary (k+k)) ∧
      (∃ β : MulAut (StandardSU F (k+k)),
        ∀ g, conjugationHom (Unitary.toUnits W) (ρ g) = ρ (β g)) ∧
      ∀ J : Finset (Fin (k+k)), J.card = k → ∀ g : StandardSU F J.card,
        ∃ h : StandardSU F J.card,
          project (conjugationHom (Unitary.toUnits W * C)
            (placementUnitHom (supportPlacement J) (u J g))) =
          project (placementUnitHom (supportPlacement J) (v J h)) := by
  let T := conjEquiv R hR
  let T' := conjEquiv P hP
  let β := T'.trans T.symm
  obtain ⟨W,hW,hWQ,hWconj⟩ := exists_cubic_clifford_rebase hF (by omega) w hw P R hP hR ρ hρ hρQ
  let C' := Unitary.toUnits W * C
  have hρinj := projective_canonical_cubic_core_injective hF w hw T ρ hρ
  have hCore' : ((derivedSeries (widthGroup G (k+k)) m).map
      ((conjugationHom C').comp (widthGroup G (k+k)).subtype)) ≤ ρ.range := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨g,hg⟩ := hCore ⟨x,hx,rfl⟩
    refine ⟨β g,?_⟩
    change ρ (β g) = conjugationHom C' x.val
    change ρ g = conjugationHom C x.val at hg
    rw [show ρ (β g) = conjugationHom (Unitary.toUnits W) (ρ g) from (hWconj g).symm,
      conjugationHom_mul_apply,hg]
  have hTorus' (t : Exponents (k+k)) (ht : t ∈ sumZero (k+k)) :
      ∃ g : StandardSU F (k+k),
      project (conjugationHom C' (cubicTorus canonicalCubicUnary canonicalCubicUnary_unitary
        canonicalCubicUnary_cube (Multiplicative.ofAdd t))) = project (ρ g) ∧
      (T g).val.val = Matrix.diagonal (fun i => a ^ (t i).val) := by
    obtain ⟨g,hg,hmat⟩ := hTorus t ht
    refine ⟨β g,?_,?_⟩
    · rw [conjugationHom_mul_apply,project_conjugationHom,hg,← project_conjugationHom,hWconj]
      rfl
    · change (T (T.symm (T' g))).val.val = _
      rw [T.apply_symm_apply]
      exact hmat
  refine ⟨W,hW,hWQ,⟨β,hWconj⟩,fun J hJ => ?_⟩
  have hu : u J (cubicScalarSU hF (hJ.symm ▸ h₃) ω) =
      collectiveUnit canonicalCubicUnary J.card canonicalCubicUnary_unitary :=
    lift_cubic_central_eq_collective hF (by omega) (u J) _
      (cubicScalarSU_cube hF (hJ.symm ▸ h₃) ω) canonicalCubicUnary canonicalCubicUnary_unitary
      canonicalCubicUnary_cube canonicalCubicUnary_det (huZ J hJ)
  exact blockAlignment_of_doubled_derived_core hF G hk h₃ canonicalCubicUnary
    canonicalCubicUnary_unitary canonicalCubicUnary_cube ω hω a ha C' ρ hρinj T m hCore' J hJ
    (u J) (v J) (huWidth J hJ) hu (coordinateBlockCore J T (U J))
    (canonical_coordinateBlock_projective_eq_placement hF w hw J T (U J) ρ hρ hρQ
      (v J) (hV J hJ) (hv J hJ) (hvQ J hJ))
    (coordinateBlockCore_supported J T (U J)) (coordinateBlockCore_injective J T (U J)) hTorus'

/-- The original alignment interface, retaining only the placed-block comparison. -/
theorem canonical_blockAlignment_of_rebased_torus
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 5 ≤ k) (h₃ : 3 ∣ k)
    (w : Fˣ) (hw : w ≠ 1) (C : AmbientGroup (k+k))
    (P R : GL (Fin (k+k)) F)
    (hP : conjTr (unitaryInvolution F 2 1) P.val * P.val = antidiag (k+k))
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag (k+k))
    (ρ : StandardSU F (k+k) →* AmbientGroup (k+k))
    (hρ : ∀ g, RealizesAction (standardSystem (k+k)) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hρQ : ∀ g, Commute (project (ρ g))
      (project (collectiveUnit canonicalCubicUnary (k+k) canonicalCubicUnary_unitary)))
    (m : ℕ)
    (hCore : ((derivedSeries (widthGroup G (k+k)) m).map
      ((conjugationHom C).comp (widthGroup G (k+k)).subtype)) ≤ ρ.range)
    (a : F) (ha : a ≠ 1)
    (hTorus : ∀ t : Exponents (k+k), t ∈ sumZero (k+k) → ∃ g : StandardSU F (k+k),
      project (conjugationHom C (cubicTorus canonicalCubicUnary canonicalCubicUnary_unitary
        canonicalCubicUnary_cube (Multiplicative.ofAdd t))) = project (ρ g) ∧
      (conjEquiv P hP g).val.val = Matrix.diagonal (fun i => a ^ (t i).val))
    (U : ∀ J : Finset (Fin (k+k)), StandardSU F J.card ≃* SUid (unitaryInvolution F 2 1) J.card)
    (u v : ∀ J : Finset (Fin (k+k)), StandardSU F J.card →* AmbientGroup J.card)
    (huWidth : ∀ J : Finset (Fin (k+k)), J.card = k → ∀ g, u J g ∈ widthGroup G J.card)
    (ω : Fˣ) (hω : ω ≠ 1)
    (huZ : ∀ (J : Finset (Fin (k+k))) (hJ : J.card = k),
      project (u J (cubicScalarSU hF (hJ.symm ▸ h₃) ω)) =
        project (collectiveUnit canonicalCubicUnary J.card canonicalCubicUnary_unitary))
    (hV : ∀ J : Finset (Fin (k+k)), J.card = k → FiniteMomentCommutant.IsUnitary (v J))
    (hv : ∀ (J : Finset (Fin (k+k))), J.card = k → ∀ g, RealizesAction (standardSystem J.card) (v J g)
      (canonicalWeilBinaryAction hF w hw (U J) g))
    (hvQ : ∀ (J : Finset (Fin (k+k))), J.card = k → ∀ g, Commute (project (v J g))
      (project (collectiveUnit canonicalCubicUnary J.card canonicalCubicUnary_unitary))) :
    ∃ W : Matrix.unitaryGroup (Bits (k+k)) ℂ, IsCliffordUnitary W.val ∧
      Commute W.val (tensorPower canonicalCubicUnary (k+k)) ∧
      ∀ J : Finset (Fin (k+k)), J.card = k → ∀ g : StandardSU F J.card,
        ∃ h : StandardSU F J.card,
          project (conjugationHom (Unitary.toUnits W * C)
            (placementUnitHom (supportPlacement J) (u J g))) =
          project (placementUnitHom (supportPlacement J) (v J h)) := by
  obtain ⟨W,hW,hWQ,_,hAlign⟩ :=
    canonical_blockAlignment_of_rebased_torus_with_normalizer hF G hk h₃ w hw C
      P R hP hR ρ hρ hρQ m hCore a ha hTorus U u v huWidth ω hω huZ hV hv hvQ
  exact ⟨W,hW,hWQ,hAlign⟩

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
