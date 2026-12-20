import AdditiveDichotomyRebuild.NativeCyclicWeilPairedClassifications
import AdditiveDichotomyRebuild.NativeCyclicActualGauge
import AdditiveDichotomyRebuild.NativeFiniteTowerActualC3Reduction

/-! The two-width fusion construction supplies the original graph and
its ordinary core. Only comparison of the three Weil charge actions
on that graph remains as an input to the cyclic descent. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilFusion

open GateSemantics ProjectiveTower TensorSquareReduction Representation
open NativeFusionVisibility NativeDihedralSocleExtraction NativeCyclicActualGauge
open NativeCyclicChargeNormalizer NativeFiniteTowerActualC3Reduction
open NativeCanonicalWeilCenter NativeCanonicalWeilOrbits NativeCanonicalPauliFrame NativePauliNormalizerTrace
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeUnaryBootstrapAssembly FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open Filter SparseWidthSeparation SparseDensityLimits
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-- A single parameterization of the actual ordinary SU core matches
all three literal charge representations in their fixed coordinates. -/
def CubicChargeMatrixComparison {n : ℕ} (a : ℂ)
    (σ ρ : StandardSU K n →* AmbientGroup n)
    (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g)) : Prop :=
  ∃ β : MulAut (StandardSU K n),
    ∀ (hσ : ∀ g, Commute (cubicChargeUnit n) ((σ.comp β.toMonoidHom) g)) (i : Fin 3),
      let ζ := a^(i:ℕ)
      ∃ C : MatUnit (cubicChargeIndex n ζ), ∀ g,
        project (C * cubicChargeRestrictionUnit n ζ
          (cubicChargeCentralizingUnit ((σ.comp β.toMonoidHom) g) (hσ g)) * C⁻¹) =
        project (cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (ρ g) (hρ g)))

/-- The exact ambient range from fusion and the matrix charge comparison
are sufficient for the physical block descent. -/
theorem cubicGraphWeilMatch_of_matrix_comparison {G : GateLibrary} {n m : ℕ} {a : ℂ}
    (σ ρ : StandardSU K n →* AmbientGroup n)
    (hRange : σ.range = (derivedSeries (widthGroup G n) m).map (widthGroup G n).subtype)
    (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g)) (h : CubicChargeMatrixComparison a σ ρ hρ) :
    Nonempty (CubicGraphWeilMatch G n a ρ hρ) := by
  obtain ⟨β,hβ⟩ := h
  let σ' := σ.comp β.toMonoidHom
  have hRange' : σ'.range = σ.range := by
    change (σ.comp β.toMonoidHom).range = σ.range
    rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr β.surjective,← σ.range_eq_map]
  refine ⟨⟨m,σ',hRange'.trans hRange,fun hσ i => ?_⟩⟩
  obtain ⟨C,hC⟩ := hβ hσ i
  exact projective_charge_match_of_coordinate_conjugacy σ' ρ hσ hρ (a^(i:ℕ)) C hC

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)
variable (hH : FramedCyclic G) (a : ℂ) (ha : IsPrimitiveRoot a 3)

/-- Classification on the exact complex Hom carriers of the three
actual characters, with no doubled tensor coordinates in the inputs. -/
abbrev CubicPhysicalSectorModels (K : Type) [Field K] (n : ℕ) :=
  ∀ i : Fin 3, ClassifiedSector K
    (sectorProjection (physicalWidthAction G n) (physicalWidthAction_commutes G hf hm he n)
      (cubicGaugeTypes G hf hm hH a ha i)) n

/-- On the fused common graph, the remaining assertion compares the
actual Weil identities with the same given canonical representation. -/
def CubicGraphChargeRecognition (hK : Nat.card K = 4)
    (hOrd : ∀ n, Finite (widthGroup G n)) (B : Set ℕ) (cutoff : ℕ) : Prop :=
  ∀ (n : ℕ), cutoff ≤ n → 8 ≤ n → Even n → 3 ∣ n → n ∉ B →
    letI : Finite (widthGroup G n) := hOrd n
    ∀ (C : CubicPhysicalSectorModels G hf hm he hH a ha K n)
      (u : StandardSU K n →* WidthResidual (widthGroup G n)), Function.Surjective u →
      ∀ (E : Fin 3 → MulAut (BinaryProjectiveSU K n)),
        (∀ i g, (C i).residualMap (u g) = E i (binaryUnitaryCover hK n g)) →
        ∀ (w : Kˣ) (hw : w ≠ 1) (R : GL (Fin n) K)
          (hR : conjTr (unitaryInvolution K 2 1) R.val * R.val = antidiag n)
          (ρ : StandardSU K n →* AmbientGroup n),
          FiniteMomentCommutant.IsUnitary ρ →
          (∀ g, RealizesAction (standardSystem n) (ρ g)
            (canonicalWeilBinaryAction hK w hw (conjEquiv R hR) g)) →
          ∀ (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g)),
            CubicChargeMatrixComparison a (nativeAmbientResidualCover u) ρ hρ

/-- Combine the same graph with a canonical match, for example one
obtained by the actual Bell exchange of the nonreal charges. -/
def CubicGraphMatchOnResiduals (hK : Nat.card K = 4)
    (hOrd : ∀ n, Finite (widthGroup G n)) (B : Set ℕ) (cutoff : ℕ) : Prop :=
  ∀ (n : ℕ), cutoff ≤ n → 8 ≤ n → Even n → 3 ∣ n → n ∉ B →
    letI : Finite (widthGroup G n) := hOrd n
    ∀ (C : CubicPhysicalSectorModels G hf hm he hH a ha K n) (m : ℕ)
      (u : StandardSU K n →* WidthResidual (widthGroup G n)),
      WidthResidual (widthGroup G n) = derivedSeries (widthGroup G n) m → Function.Surjective u →
      ∀ (E : Fin 3 → MulAut (BinaryProjectiveSU K n)),
        (∀ i g, (C i).residualMap (u g) = E i (binaryUnitaryCover hK n g)) →
        ∀ (w : Kˣ) (hw : w ≠ 1) (R : GL (Fin n) K)
          (hR : conjTr (unitaryInvolution K 2 1) R.val * R.val = antidiag n)
          (ρ : StandardSU K n →* AmbientGroup n),
          FiniteMomentCommutant.IsUnitary ρ →
          (∀ g, RealizesAction (standardSystem n) (ρ g)
            (canonicalWeilBinaryAction hK w hw (conjEquiv R hR) g)) →
          ∀ (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g)),
            Nonempty (CubicGraphWeilMatch G n a ρ hρ)

/-- Derive the ordinary graph at good widths and their doubles, then
apply the comparison on the constructed original residual. -/
theorem native_cubic_graphWeilRecognition_of_residual_matcher
    (hK : Nat.card K = 4) (hOrd : ∀ n, Finite (widthGroup G n))
    (B : Set ℕ) (hB : HasNaturalDensityZero B) (cutoff : ℕ)
    (classify : ∀ n ≥ cutoff, Even n → 3 ∣ n → n ∉ B →
      Nonempty (CubicPhysicalSectorModels G hf hm he hH a ha K n))
    (matchCharges : CubicGraphMatchOnResiduals G hf hm he hH a ha hK hOrd B cutoff) :
    CubicGraphWeilRecognition G hK a := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (eventually_nativeDihedral_gauge G hf hm)
  let B₂ := B ∪ (fun n : ℕ => 2*n + 0) ⁻¹' B
  have hB₂ : HasNaturalDensityZero B₂ := hasNaturalDensityZero_union hB
    (hasNaturalDensityZero_affine_preimage hB (by decide : 0 < (2:ℕ)) 0)
  refine ⟨B₂,max cutoff (max 8 N),hB₂,fun n hn heven h₃ hGood w hw R hR ρ hU hAct hρ => ?_⟩
  have hnCut : cutoff ≤ n := (le_max_left _ _).trans hn
  have hn8 : 8 ≤ n := ((le_max_left _ _).trans (le_max_right cutoff (max 8 N))).trans hn
  have hnN : N ≤ n := ((le_max_right _ _).trans (le_max_right cutoff (max 8 N))).trans hn
  have hnB : n ∉ B := fun h => hGood (Or.inl h)
  have h2nB : (n+n) ∉ B := by
    intro h
    apply hGood
    right
    change 2*n+0 ∈ B
    simpa only [two_mul,add_zero] using h
  obtain ⟨C⟩ := classify n hnCut heven h₃ hnB
  obtain ⟨C₂⟩ := classify (n+n) (by omega) ⟨n,rfl⟩ (dvd_add h₃ h₃) h2nB
  letI : Finite (widthGroup G n) := hOrd n
  let τ (i : Fin 3) := Rep.of (cubicGaugeTypes G hf hm hH a ha i)
  let targ := τ 0
  letI : targ.ρ.IsIrreducible := by dsimp [targ,τ,cubicGaugeTypes]; infer_instance
  have hTarget : HasCharacter (scalarKernel (characterLift G hf hm)) 1 targ.ρ := by
    intro z
    have h := chargeType_allowed_even G hf hm hH (chargeRoot a ha 0) (chargeRoot_cube a ha 0)
      heven z.val z.property
    simpa only [scalar_coefficient_even_pow (fun b : characterLift G hf hm => b.property.1)
      z.property heven,one_smul,MonoidHom.one_apply,Units.val_one,Module.End.one_eq_id,
      targ,τ,cubicGaugeTypes,Rep.of_ρ] using h
  obtain ⟨m,u,E,hm₀,hu,hE⟩ := native_cubic_residual_cover_of_width_classifications hK G hf hm he hn8 heven
    τ (lists_cubic_gauge_types G hf hm hH a ha heven) C (hN n hnN heven).2 targ hTarget (C₂ 0)
  exact matchCharges n hnCut hn8 heven h₃ hnB C m u hm₀ hu E hE w hw R hR ρ hU hAct hρ

/-- Matrix-coordinate charge identities on the original graph suffice
for the cubic width theorem. -/
theorem native_cubic_graphWeilRecognition_of_width_classifications
    (hK : Nat.card K = 4) (hOrd : ∀ n, Finite (widthGroup G n))
    (B : Set ℕ) (hB : HasNaturalDensityZero B) (cutoff : ℕ)
    (classify : ∀ n ≥ cutoff, Even n → 3 ∣ n → n ∉ B →
      Nonempty (CubicPhysicalSectorModels G hf hm he hH a ha K n))
    (matchCharges : CubicGraphChargeRecognition G hf hm he hH a ha hK hOrd B cutoff) :
    CubicGraphWeilRecognition G hK a := by
  apply native_cubic_graphWeilRecognition_of_residual_matcher G hf hm he hH a ha hK hOrd B hB cutoff classify
  dsimp only [CubicGraphMatchOnResiduals]
  intro n hnCut hn8 heven h₃ hnB C m u hm₀ hu E hE w hw R hR ρ hU hAct hρ
  letI : Finite (widthGroup G n) := hOrd n
  exact cubicGraphWeilMatch_of_matrix_comparison (nativeAmbientResidualCover u) ρ
    (nativeAmbientResidualCover_range u hu hm₀) hρ
    (matchCharges n hnCut hn8 heven h₃ hnB C u hu E hE w hw R hR ρ hU hAct hρ)

end
end AdditiveDichotomyRebuild.NativeCyclicWeilFusion
