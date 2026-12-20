import AdditiveDichotomyRebuild.NativeCyclicWeilActualBlockAlignment
import AdditiveDichotomyRebuild.NativeTetrahedralPlacement
import AdditiveDichotomyRebuild.NativeFrameTowerTransport

/-! The original width-group generators commute with the actual cyclic
collective. A matched perfect core gives a charge-preserving Clifford
representative for each actual width-group automorphism. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix ProjectiveTower NativeFlowPlacementFamily
open NativeCanonicalPauliFrame NativeCanonicalWeilOrbits NativeCanonicalWeilTypes
open NativePauliNormalizerTrace NativeExtraspecialOperatorBasis
open NativeTetrahedral NativeFrameTowerTransport
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

theorem native_collective_symmetry_commutes_widthGroup (G : GateLibrary)
    (D : UnaryMatrix) (hD : GateSemantics.IsUnitary D)
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower D (G.arity g))) :
    ∀ u : widthGroup G n, Commute u.val (collectiveUnit D n hD) := by
  let Q := collectiveUnit D n hD
  let H := Subgroup.centralizer ({Q} : Set (AmbientGroup n))
  have h : widthGroup G n ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro u (⟨q,rfl⟩ | ⟨π,rfl⟩)
    · apply Subgroup.mem_centralizer_iff.mpr
      intro x hx
      have he : x = Q := Set.mem_singleton_iff.mp hx
      subst x
      apply Units.ext
      change tensorPower D n * place q.placement (G.matrix q.gate) =
        place q.placement (G.matrix q.gate) * tensorPower D n
      exact (tensorPower_commute_place q.placement D (symmetry q.gate).symm).eq
    · apply Subgroup.mem_centralizer_iff.mpr
      intro x hx
      have he : x = Q := Set.mem_singleton_iff.mp hx
      subst x
      apply Units.ext
      exact tensorPower_commutes_physicalPermutation D π
  intro u
  have hu := Subgroup.mem_centralizer_iff.mp (h u.property) Q (Set.mem_singleton Q)
  exact hu.symm

theorem coordinate_unitary_of_antidiag (R A : GL (Fin n) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
    (hA : conjTr (unitaryInvolution F 2 1) A.val * antidiag n * A.val = antidiag n) :
    conjTr (unitaryInvolution F 2 1) (R*A*R⁻¹).val * (R*A*R⁻¹).val = 1 := by
  let σ := unitaryInvolution F 2 1
  have hRi : R.val * (R⁻¹ : GL (Fin n) F).val = 1 := by
    rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
  change conjTr σ (R*A*R⁻¹).val * (R*A*R⁻¹).val = 1
  simp only [Units.val_mul]
  calc
    _ = conjTr σ (R⁻¹ : GL (Fin n) F).val *
        (conjTr σ A.val * (conjTr σ R.val * R.val) * A.val) * (R⁻¹ : GL (Fin n) F).val := by
      simp only [conjTr_mul,Matrix.mul_assoc]
    _ = conjTr σ (R⁻¹ : GL (Fin n) F).val *
        (conjTr σ R.val * R.val) * (R⁻¹ : GL (Fin n) F).val := by rw [hR,hA]
    _ = conjTr σ (R.val * (R⁻¹ : GL (Fin n) F).val) * (R.val * (R⁻¹ : GL (Fin n) F).val) := by
      simp only [conjTr_mul,Matrix.mul_assoc]
    _ = _ := by rw [hRi,conjTr_one,Matrix.one_mul]

/-- The matched ordinary ambient core and native collective symmetry
suffice to construct the Clifford representatives required by the
cyclic descent theorem. -/
theorem actual_cubic_core_width_clifford_twists
    (hF : Nat.card F = 4) (G : GateLibrary) (hn : 4 ≤ n) (h₃ : 3 ∣ n)
    (w : Fˣ) (hw : w ≠ 1) (R : GL (Fin n) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hU : FiniteMomentCommutant.IsUnitary ρ)
    (hρ : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hρQ : ∀ g, Commute (project (ρ g))
      (project (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)))
    (C : AmbientGroup n)
    (hC : Commute C (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary))
    (m : ℕ)
    (hCore : ρ.range = ((derivedSeries (widthGroup G n) m).map
      ((conjugationHom C).comp (widthGroup G n).subtype)))
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g))) :
    ∀ u : widthGroup G n, ∃ W : Matrix.unitaryGroup (Bits n) ℂ, IsCliffordUnitary W.val ∧
      Commute W.val (tensorPower canonicalCubicUnary n) ∧
      ∀ g, conjugationHom (conjugationHom C u.val) (ρ g) =
        conjugationHom (Unitary.toUnits W) (ρ g) := by
  let T := conjEquiv R hR
  let Q := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
  have hinj := projective_canonical_cubic_core_injective hF w hw T ρ hρ
  obtain ⟨_,_,hZ⟩ := canonical_WeilCore_and_projective_center hF (by omega) h₃
    w hw R hR ρ hU hρ hρQ
  have hZ' : project (ρ (cubicScalarSU hF h₃ w)) = project (conjugationHom C Q) := by
    rw [hZ]
    apply congrArg project
    change Q = C*Q*C⁻¹
    rw [hC.eq,mul_assoc,mul_inv_cancel,mul_one]
  intro u
  have hu := native_collective_symmetry_commutes_widthGroup G canonicalCubicUnary
    canonicalCubicUnary_unitary symmetry u
  obtain ⟨α,A,hα,hA,hAct⟩ := actualDerivedCore_widthAction_is_unitary hF hn h₃ G m C ρ hinj hCore
    canonicalCubicUnary canonicalCubicUnary_unitary w hw hZ' u hu
  let B := R*A*R⁻¹
  have hB := coordinate_unitary_of_antidiag R A hR hA
  have hCoord (g : StandardSU F n) : (T (α g)).val = B * (T g).val * B⁻¹ := by
    change R*(α g).val*R⁻¹ = (R*A*R⁻¹)*(R*g.val*R⁻¹)*(R*A*R⁻¹)⁻¹
    rw [hAct]
    group
  obtain ⟨W,hW,hWQ,hWAct⟩ := exists_cubic_clifford_of_coordinate_automorphism
    hF hn w hw T ρ hρ hρQ α B hB hCoord
  exact ⟨W,hW,hWQ,fun g => (hα g).symm.trans (hWAct g).symm⟩

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
