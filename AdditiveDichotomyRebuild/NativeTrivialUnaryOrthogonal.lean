import AdditiveDichotomyRebuild.NativeTrivialUnaryRigidity
import AdditiveDichotomyRebuild.NativePhysicalV4OrthogonalActualCore
import AdditiveDichotomyRebuild.NativeDyadicPauliFromRemainingSocles
import AdditiveDichotomyRebuild.NativeDyadicPhysicalWireAlternating

/-! The original symmetric Bell tensor gives the split quadratic
structure on the full physical width's Pauli labels. -/
namespace AdditiveDichotomyRebuild.NativeTrivialUnaryRigidity

open GateSemantics ProjectiveTower NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeBellCharacterBridge NativeMultiplicityMoments FormConventionBridge
open NativeFullWidthProjectivePauli NativeFullWidthPauliCore
open NativeFiniteFourthMomentAlmostSimple NativePhysicalV4Sector NativePauliRankThreeCore
open NativeFiniteLocalMomentDegreesWithPairing
open NativeParitySymplecticRefinements CFSG.ClassicalGroups.Orthogonal QuadraticMap
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem physical_orthogonal_design_literal_pauli_of_remaining {C n : ℕ}
    (remaining : DyadicRemainingSoclesExcluded C) (hn : dyadicSocleCutoff C ≤ n)
    (G : GateLibrary) [Fintype (widthGroup G n)] (h : PhysicalOrthogonalDesign G n) :
    HasLiteralPauliSystem n (physicalUnits G n) := by
  have hCard : Fintype.card (Bits n) = 2^n := by simp [Bits,Bit]
  have hn₀ : 3 ≤ n := by unfold dyadicSocleCutoff at hn; omega
  have hd : 5 ≤ Fintype.card (Bits n) := hCard ▸
    ((by decide : 5 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) hn₀))
  exact dyadic_literal_pauli_of_form_of_remaining remaining hn (widthUnitaryRepresentation G n)
    (Equiv.refl _) hd
    (fullWidthUnitary_bigWireAlternating G (wireAlternatingCutoff_le_of_dyadicSocleCutoff hn)
      (by unfold dyadicSocleCutoff at hn; omega))
    h.1 h.2.1

private theorem physical_orthogonal_design_quadratic (G : GateLibrary) {n : ℕ}
    [Fintype (widthGroup G n)] (D : PhysicalOrthogonalDesign G n)
    (S : System (Label n) (Bits n))
    (hs : ∀ p, labelProjective S p ∈ sectorImage (physicalUnits G n))
    (hn : ∀ g : widthGroup G n, project (physicalUnits G n g) ∈
      Subgroup.normalizer ((labelProjective S).range : Set _)) :
    ∃ A : QuadraticForm (ZMod 2) (HyperbolicSpace n), IsStdSpace true A n ∧
      PhysicalLabelQuotient G S hn ≤ TauCeti.QuadraticMap.orthogonalGroup A := by
  let σ := widthUnitaryRepresentation G n
  obtain ⟨_,_,T,ξ,hSym,hMem⟩ := D
  let F := tensorSourceData σ T ξ hMem
  have hnd : FiniteMoment.IsNondegenerateForm F.form :=
    ((Matrix.isUnit_iff_isUnit_det _).mp T⁻¹.isUnit).ne_zero
  have hSym' : F.form.transpose = (if true then (1 : ℂ) else -1) • F.form := by
    change (T⁻¹ : MatUnit (Bits n)).val.transpose = 1 • (T⁻¹ : MatUnit (Bits n)).val
    simpa only [one_smul, FiniteMoment.IsSymmetricForm] using symmetric_inverse T hSym
  have hCard : Fintype.card (Bits n) = 2^n := by simp [Bits,Bit]
  obtain ⟨A,hA,hO,_⟩ := canonical_classical_quadratic S (physicalUnits G n) hn hs F
    rfl hnd hCard true hSym'
  exact ⟨A,hA,hO⟩

/-- The remaining binary classification on the actual split full-width
quotient. The symmetric form and Pauli system have already been extracted
from the original physical matrices before this input is applied. -/
def FullWidthRankThreeModels (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (cutoff : ℕ) : Prop :=
  ∀ (G : GateLibrary) {n : ℕ} [Fintype (widthGroup G n)], cutoff ≤ n →
    (∃ a : ℕ, n = 2^a) → PhysicalOrthogonalDesign G n →
    ∀ (S : System (Label n) (Bits n)),
      (∀ p, labelProjective S p ∈ sectorImage (physicalUnits G n)) →
      ∀ (hn : ∀ g : widthGroup G n, project (physicalUnits G n g) ∈
        Subgroup.normalizer ((labelProjective S).range : Set _))
        (A : QuadraticForm (ZMod 2) (HyperbolicSpace n)),
      IsStdSpace true A n → PhysicalLabelQuotient G S hn ≤ TauCeti.QuadraticMap.orthogonalGroup A →
      RankThreeAlternatives F A n (PhysicalLabelQuotient G S hn)

/-- The recognized full-width Omega or SU model supplies the exact same
binary degree bounds used in the original two-axis proof. -/
theorem physicalDesignCore_of_orthogonal_design_of_remaining
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (hF : Fintype.card F = 4)
    {C₀ C₁ n : ℕ} (remaining : DyadicRemainingSoclesExcluded C₀)
    (models : FullWidthRankThreeModels F C₁) (hC₀ : dyadicSocleCutoff C₀ ≤ n) (hC₁ : C₁ ≤ n)
    (G : GateLibrary) [Fintype (widthGroup G n)] (hpow : ∃ a : ℕ, n = 2^a)
    (D : PhysicalOrthogonalDesign G n) : PhysicalDesignCore G n := by
  have hd : 16 ≤ n := by unfold dyadicSocleCutoff at hC₀; omega
  obtain ⟨S,hS,hn,_⟩ := physical_orthogonal_design_literal_pauli_of_remaining remaining hC₀ G D
  obtain ⟨A,hA,hO⟩ := physical_orthogonal_design_quadratic G D S hS hn
  let σ := widthUnitaryRepresentation G n
  have hU (g : widthGroup G n) : FiniteFormExtension.IsUnitaryMatrix (physicalUnits G n g : Mat (Bits n)) :=
    ⟨Matrix.mem_unitaryGroup_iff'.mp (σ g).property,Matrix.mem_unitaryGroup_iff.mp (σ g).property⟩
  have htrans : ∀ x y : HyperbolicSpace n, x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ q : PhysicalLabelQuotient G S hn, q.val x = y := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact canonical_rank_three_transitive_of_moment_three (by omega) hA S (physicalUnits G (k+1))
      hn hO hU D.1
  obtain ⟨N,hN,hSimple,hCenter,hDegree⟩ := actual_split_rank_three_core_degrees hF hd hpow A hA
    (PhysicalLabelQuotient G S hn) hO htrans (models G hC₁ hpow D S hS hn A hA hO)
  exact ⟨S,hS,hn,N,hN,hSimple,hCenter,hDegree⟩

end
end AdditiveDichotomyRebuild.NativeTrivialUnaryRigidity
