import AdditiveDichotomyRebuild.NativeCyclicWeilClassifiedCubicDescent
import AdditiveDichotomyRebuild.NativeCyclicWeilUnitarize

/-! Match a classified ordinary action to the actual derived core using
an invertible charge-preserving intertwiner. Only one local ordinary
core at the smaller width is needed for all cardinality-`k` supports. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix ProjectiveTower CommonUnaryFrame
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes NativeCanonicalPauliFrame
open NativePauliNormalizerTrace NativeExtraspecialOperatorBasis NativeFlowPlacementFamily
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-- Upgrade an ordinary core intertwiner to a unitary charge-preserving
core match. The native width group supplies unitarity on the physical
side and proves collective commutation of the matched canonical core. -/
theorem exists_unitary_derived_core_match (G : GateLibrary) (m : ℕ)
    (D : UnaryMatrix) (hD : GateSemantics.IsUnitary D)
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower D (G.arity g)))
    (σ ρ : StandardSU F n →* AmbientGroup n)
    (hσ : σ.range = (derivedSeries (widthGroup G n) m).map (widthGroup G n).subtype)
    (hUρ : FiniteMomentCommutant.IsUnitary ρ)
    (A : AmbientGroup n) (hAQ : Commute A (collectiveUnit D n hD))
    (hA : ∀ g, A * σ g = ρ g * A) :
    ∃ C : AmbientGroup n, GateSemantics.IsUnitary C.val ∧
      Commute C (collectiveUnit D n hD) ∧
      ρ.range = (derivedSeries (widthGroup G n) m).map
        ((conjugationHom C).comp (widthGroup G n).subtype) ∧
      ∀ g, Commute (ρ g) (collectiveUnit D n hD) := by
  let Q := collectiveUnit D n hD
  let U : Option (StandardSU F n) → AmbientGroup n
    | none => Q
    | some g => σ g
  let V : Option (StandardSU F n) → AmbientGroup n
    | none => Q
    | some g => ρ g
  have hQ : GateSemantics.IsUnitary Q.val := TensorFrameReflection.tensorPower_isUnitary hD n
  have hσmem (g : StandardSU F n) : σ g ∈ widthGroup G n := by
    have hg : σ g ∈ σ.range := ⟨g,rfl⟩
    rw [hσ] at hg
    obtain ⟨u,_,hu⟩ := hg
    rw [←hu]
    exact u.property
  have hU (i : Option (StandardSU F n)) : GateSemantics.IsUnitary (U i).val := by
    cases i with
    | none => exact hQ
    | some g => exact widthGroup_isUnitary (hσmem g)
  have hV (i : Option (StandardSU F n)) : GateSemantics.IsUnitary (V i).val := by
    cases i with
    | none => exact hQ
    | some g =>
      refine ⟨hUρ g,?_⟩
      change FiniteMomentCommutant.matrixValue ρ g *
        (FiniteMomentCommutant.matrixValue ρ g).conjTranspose = 1
      rw [← FiniteMomentCommutant.matrixValue_inv_eq_conjTranspose ρ hUρ g]
      exact FiniteMomentCommutant.matrixValue_mul_inv ρ g
  have hIntertwine (i : Option (StandardSU F n)) : A * U i = V i * A := by
    cases i with
    | none => exact hAQ.eq
    | some g => exact hA g
  obtain ⟨C,hUC,hC⟩ := exists_unitary_intertwiner U V hU hV A hIntertwine
  have hCQ : Commute C Q := hC none
  have hAct (g : StandardSU F n) : conjugationHom C (σ g) = ρ g := by
    change C * σ g * C⁻¹ = ρ g
    rw [show C * σ g = ρ g * C from hC (some g),mul_inv_cancel_right]
  have hRange : ρ.range = (derivedSeries (widthGroup G n) m).map
      ((conjugationHom C).comp (widthGroup G n).subtype) := by
    have hHom : ρ = (conjugationHom C).comp σ := MonoidHom.ext (fun g => (hAct g).symm)
    calc
      ρ.range = σ.range.map (conjugationHom C) := by
        ext x
        rw [hHom]
        constructor
        · rintro ⟨g,rfl⟩
          exact ⟨σ g,⟨g,rfl⟩,rfl⟩
        · rintro ⟨u,⟨g,rfl⟩,rfl⟩
          exact ⟨g,rfl⟩
      _ = _ := by rw [hσ,Subgroup.map_map]
  refine ⟨C,hUC,hCQ,hRange,fun g => ?_⟩
  have hg := native_collective_symmetry_commutes_widthGroup G D hD symmetry ⟨σ g,hσmem g⟩
  rw [← hAct g]
  change Commute (C * σ g * C⁻¹) Q
  exact (hCQ.mul_left hg).mul_left hCQ.inv_left

/-- A single physical width-`k` core supplies every support of cardinality
`k` and the smaller-width center witness. On the doubled width, an
ordinary complex intertwiner suffices in place of a chosen global
unitary matching matrix. -/
theorem cyclicClifford_of_ordinary_cubic_intertwiner
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 8 ≤ k) (he : Even k) (h₃ : 3 ∣ k)
    (hwidth : ∀ g, G.arity g < k+k)
    (V : UnaryFrame) (a r : ℂ) (ha : a ≠ 0) (hr : IsPrimitiveRoot r 3)
    (hV : unaryConj V canonicalCubicUnary = unaryCharge a r)
    (w : Fˣ) (hw : w ≠ 1)
    (R : GL (Fin (k+k)) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag (k+k))
    (σ ρ : StandardSU F (k+k) →* AmbientGroup (k+k))
    (hUρ : FiniteMomentCommutant.IsUnitary ρ)
    (hρ : ∀ g, RealizesAction (standardSystem (k+k)) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (m : ℕ)
    (hσ : σ.range = (derivedSeries (widthGroup G (k+k)) m).map
      (widthGroup G (k+k)).subtype)
    (A : AmbientGroup (k+k))
    (hAQ : Commute A (collectiveUnit canonicalCubicUnary (k+k) canonicalCubicUnary_unitary))
    (hA : ∀ g, A * σ g = ρ g * A)
    (ω : Fˣ) (hω : ω ≠ 1) (base : CyclicWeilCore F k canonicalCubicUnary)
    (hu : ∀ g, base.action g ∈ widthGroup G k)
    (hz : project (base.action (cubicScalarSU hF h₃ ω)) =
      project (collectiveUnit canonicalCubicUnary k canonicalCubicUnary_unitary))
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g))) :
    SatisfiesCliffordCondition G := by
  obtain ⟨C,hUC,hCQ,hCore,hρQ⟩ := exists_unitary_derived_core_match G m canonicalCubicUnary
    canonicalCubicUnary_unitary symmetry σ ρ hσ hUρ A hAQ hA
  have hLocal (l : ℕ) (hl : l = k) (h₃l : 3 ∣ l) :
      ∃ u : CyclicWeilCore F l canonicalCubicUnary,
        (∀ g, u.action g ∈ widthGroup G l) ∧
        project (u.action (cubicScalarSU hF h₃l ω)) =
          project (collectiveUnit canonicalCubicUnary l canonicalCubicUnary_unitary) := by
    subst l
    exact ⟨base,hu,hz⟩
  let physical (J : Finset (Fin (k+k))) (hJ : J.card = k) :=
    (hLocal J.card hJ (hJ.symm ▸ h₃)).choose
  exact cyclicClifford_of_classified_ordinary_cubic_cores hF G hk he h₃ hwidth
    V a r ha hr hV w hw C hUC hCQ R hR ρ hUρ hρ
    (fun g => (hρQ g).map project) m hCore ω hω base.action hu hz physical
    (fun J hJ => (hLocal J.card hJ (hJ.symm ▸ h₃)).choose_spec.1)
    (fun J hJ => (hLocal J.card hJ (hJ.symm ▸ h₃)).choose_spec.2) symmetry

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
