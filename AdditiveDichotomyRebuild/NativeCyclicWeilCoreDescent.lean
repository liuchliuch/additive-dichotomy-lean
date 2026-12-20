import AdditiveDichotomyRebuild.NativeCyclicWeilTwists

/-! End-to-end cyclic Clifford descent from the ordinary Weil core at the
ambient width and the two actual block representations at each support. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics ProjectiveTower CommonUnaryFrame
open FiniteMomentCommutant NativeCanonicalWeilOrbits NativeCanonicalWeilTypes
open NativeCanonicalWeilTrace NativePauliNormalizerTrace
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeFiniteTowerCliffordAssemblyLocalAlgebras NativeFlowPlacementFamily
open CFSG.LieType.BorelTits NativeLocalFrameDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- The literal ordinary representation and its two relevant commutant
facts. These facts are constructed directly from a canonical Pauli lift. -/
structure CyclicWeilCore (K : Type) [Field K] [Finite K] [CharP K 2]
    (n : ℕ) (D : UnaryMatrix) where
  action : StandardSU K n →* AmbientGroup n
  commutes : ∀ g, Commute (tensorPower D n) (matrixValue action g)
  commutantDim : Module.finrank ℂ (commutant (matrixRepresentation action)) = 3

def CyclicWeilCore.ofPauli {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {n : ℕ} (hK : Nat.card K = 4) (hn : 3 ≤ n) (D : UnaryMatrix)
    (hU : GateSemantics.IsUnitary D) (htr : Matrix.trace D = -1)
    (ρ : StandardSU K n →* AmbientGroup n) (hρ : FiniteMomentCommutant.IsUnitary ρ)
    (s : System (Labels K n) (Bits n)) (ω : Kˣ) (hω : ω ≠ 1)
    (hact : ∀ g, RealizesAction s (ρ g)
      (linearLabelAction (naturalSUAction (unitaryInvolution K 2 1) g)))
    (hscale : RealizesAction s (collectiveUnit D n hU)
      (linearLabelAction (scalarLinearAction (n := n) ω)))
    (hcomm : ∀ g, Commute (project (ρ g)) (project (collectiveUnit D n hU))) :
    CyclicWeilCore K n D where
  action := ρ
  commutes g := by
    have he := collective_commutes_with_lift D hU htr ρ hcomm g
    apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Bits n)).injective
    rw [map_mul,map_mul]
    exact he.eq
  commutantDim := finrank_commutant_eq_three_of_pauli hK hn ρ hρ s
    (collectiveUnit D n hU) ω hω
    (NativeCanonicalWeilCenter.collectiveMatrix_trace_ne_zero D n htr) hact hscale hcomm

/-- The remaining group-theoretic witnesses are stated on the actual
representations. All consequences for literal local algebras, chargewise
Clifford twists and the original gate library are derived. -/
theorem cyclicClifford_of_matchedWeilCores
    {K : Type} [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 4)
    (G : GateLibrary) {n k : ℕ} (hk₃ : 3 ≤ k) (hk : k < n)
    (hkeven : Even k) (hneven : Even n) (hwidth : ∀ g, G.arity g < n)
    (a ω : ℂ) (ha : a ≠ 0) (hω : IsPrimitiveRoot ω 3)
    (V : UnaryFrame) (D : UnaryMatrix) (hD : unaryConj V D = unaryCharge a ω)
    (hU : GateSemantics.IsUnitary D) (hD₃ : D^3 = 1) (hDtr : Matrix.trace D = -1)
    (C : QubitMatrix n) (hC : GateSemantics.IsUnitary C)
    (ρ : CyclicWeilCore K n D)
    (physical canonical : (J : Finset (Fin n)) → CyclicWeilCore K J.card D)
    (alignment : ∀ J : Finset (Fin n), J.card = k → ∀ g : StandardSU K J.card,
      ∃ h : StandardSU K J.card,
        project (conjugationHom (toMatrixUnit C hC)
          (placementUnitHom (supportPlacement J) ((physical J).action g))) =
        project (placementUnitHom (supportPlacement J) ((canonical J).action h)))
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower D (G.arity g)))
    (matched : ∀ u : widthGroup G n, ∃ W : QubitMatrix n, ∃ hW : IsCliffordUnitary W,
      Commute W (tensorPower D n) ∧ ∀ g,
        project (conjugationHom (conjugationHom (toMatrixUnit C hC) u.val) (ρ.action g)) =
        project (conjugationHom (toMatrixUnit W hW.choose) (ρ.action g))) :
    SatisfiesCliffordCondition G := by
  have htwist (u : widthGroup G n) :
      PermInvariantCliffordTwist (C * u.val.val * C.conjTranspose) := by
    obtain ⟨W,hW,hWQ,he⟩ := matched u
    let A := C * u.val.val * C.conjTranspose
    have hA : GateSemantics.IsUnitary A :=
      (hC.mul (widthGroup_isUnitary u.property)).mul (TensorFrameReflection.conjTranspose_isUnitary hC)
    apply cliffordTwist_of_projective_SU_core_conjugacy hK (by omega) hneven
      ρ.action D hU hD₃ hDtr ω hω ρ.commutes ρ.commutantDim hA hW hWQ
    have hunit : toMatrixUnit A hA = conjugationHom (toMatrixUnit C hC) u.val := Units.ext rfl
    rw [hunit]
    exact he
  refine cyclicClifford_of_blockNormalizer_inPhysicalFrame G hk₃ hk hwidth a ω ha hω
    V D hD C hC ?_ symmetry ?_ ?_
  · intro J hJ A hA
    exact literalBlock_normalized_of_projective_cores J hJ D hk₃ hkeven hU hD₃ hDtr ω hω
      (physical J).action (canonical J).action (physical J).commutes (physical J).commutantDim
      (canonical J).commutes (canonical J).commutantDim C hC (alignment J hJ) A hA
  · intro q
    exact htwist ⟨nativeGateUnit q, nativeGateUnit_mem_widthGroup q⟩
  · intro i j _
    exact htwist ⟨physicalPermutationHom n (Equiv.swap i j),
      physicalPermutation_mem_widthGroup G (Equiv.swap i j)⟩

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
