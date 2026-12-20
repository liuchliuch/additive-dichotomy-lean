import AdditiveDichotomyRebuild.NativeFiniteUnaryAlgebraicTetrahedralFrame
import AdditiveDichotomyRebuild.NativeFrameSymmetryReflection
import AdditiveDichotomyRebuild.NativeTetrahedralMatchedCoreDescent

/-! The actual tetrahedral residual frame and the matched odd-width
Weil cores give the original gate library's Clifford structure. -/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerActualA4Reduction

open GateSemantics ProjectiveTower UnarySymmetryGroups UnaryCharacterExactification
open HomogeneousRayReflection TensorSquareReduction CommonUnaryFrame FiniteTowerPreparation
open NativeBulkMultiplicityRigidity NativeFrameTowerTransport NativeFrameSymmetryReflection
open NativeFiniteUnaryAlgebraicPhysicalAxes NativeUnaryBootstrapAssembly
open NativeFiniteUnaryAlgebraicTetrahedralFrame NativeTetrahedral NativeTetrahedral.BlockAlignment
open NativeExtraspecialOperatorBasis NativeFlowPlacementFamily NativeLocalFrameDescent
open NativeFiniteTowerCliffordAssemblyLocalAlgebras FiniteMomentCommutant

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The matched actual and canonical odd-width cores in their original
physical placements. Commutant dimensions refer to the literal core
actions on the block and ambient Hilbert spaces. -/
structure TetrahedralWeilAlignment (G : GateLibrary) (k : ℕ)
    (L K J : Type) [Group L] [Group K] [Group J] where
  blockLarge : 4 ≤ k
  nativeArity : ∀ g, G.arity g < 3*k
  anchor : Placement 3 (3*k)
  changeOfCoordinates : QubitMatrix (3*k)
  isUnitary : GateSemantics.IsUnitary changeOfCoordinates
  ambient : J →* AmbientGroup (3*k)
  ambientFixed : ∀ h, Fixed (matrixValue ambient h)
  ambientDim : Module.finrank ℂ (commutant (matrixRepresentation ambient)) = 12
  ambientClifford : ∀ h, IsCliffordUnitary (matrixValue ambient h)
  physicalBlock : L →* AmbientGroup k
  canonicalBlock : K →* AmbientGroup k
  physicalBlockInWidth : ∀ g, physicalBlock g ∈ widthGroup G k
  canonicalBlockUnitary : FiniteMomentCommutant.IsUnitary canonicalBlock
  canonicalBlockFixed : ∀ g, Fixed (matrixValue canonicalBlock g)
  physicalBlockDim : Module.finrank ℂ (commutant (matrixRepresentation physicalBlock)) = 12
  canonicalBlockDim : Module.finrank ℂ (commutant (matrixRepresentation canonicalBlock)) = 12
  align : ∀ (S : Finset (Fin (3*k))) (hS : S.card = k) (g : L), ∃ h : K,
    project (conjugationHom (toMatrixUnit changeOfCoordinates isUnitary)
      (placementUnitHom (supportPlacement S) ((hS.symm ▸ physicalBlock) g))) =
    project (placementUnitHom (supportPlacement S) ((hS.symm ▸ canonicalBlock) h))
  matchNative : ∀ a : GateApplication G (3*k), ∃ w : J, ∀ g : J,
    project (conjugationHom (conjugationHom (toMatrixUnit changeOfCoordinates isUnitary)
      (nativeGateUnit a)) (ambient g)) = project (conjugationHom (ambient w) (ambient g))

theorem clifford_of_tetrahedral_weil_alignment {G : GateLibrary} {k : ℕ}
    {L K J : Type} [Group L] [Group K] [Group J] [Group.IsPerfect J]
    (hFixed : ∀ g, Fixed (G.matrix g)) (D : TetrahedralWeilAlignment G k L K J) :
    SatisfiesCliffordCondition G := by
  classical
  let ρ (S : Finset (Fin (3*k))) : L →* AmbientGroup S.card :=
    if hS : S.card = k then hS.symm ▸ D.physicalBlock else 1
  let τ (S : Finset (Fin (3*k))) : K →* AmbientGroup S.card :=
    if hS : S.card = k then hS.symm ▸ D.canonicalBlock else 1
  have hρ (S : Finset (Fin (3*k))) (hS : S.card = k) :
      ρ S = hS.symm ▸ D.physicalBlock := by
    dsimp only [ρ]
    exact dite_eq_left hS
  have hτ (S : Finset (Fin (3*k))) (hS : S.card = k) :
      τ S = hS.symm ▸ D.canonicalBlock := by
    dsimp only [τ]
    exact dite_eq_left hS
  have transport {T : Type} [Group T]
      (R : (n : ℕ) → (T →* AmbientGroup n) → Prop)
      (r : T →* AmbientGroup k) (hr : R k r) (n : ℕ) (hn : n = k) :
      R n (hn.symm ▸ r) := by
    subst n
    exact hr
  exact native_cliffordCondition_of_matched_tetrahedral_cores G D.nativeArity
    (by have := D.blockLarge; omega) D.blockLarge D.anchor D.changeOfCoordinates D.isUnitary
    hFixed D.ambient D.ambientFixed D.ambientDim D.ambientClifford (fun _ => L) (fun _ => K) ρ τ
    (fun S hS g => by
      rw [hρ S hS]
      exact transport (fun n r => r g ∈ widthGroup G n) D.physicalBlock
        (D.physicalBlockInWidth g) S.card hS)
    (fun S hS => by
      rw [hτ S hS]
      exact transport (fun _ r => FiniteMomentCommutant.IsUnitary r) D.canonicalBlock
        D.canonicalBlockUnitary S.card hS)
    (fun S hS h => by
      rw [hτ S hS]
      exact transport (fun _ r => Fixed (matrixValue r h)) D.canonicalBlock
        (D.canonicalBlockFixed h) S.card hS)
    (fun S hS => by
      rw [hρ S hS]
      exact transport (fun _ r => Module.finrank ℂ (commutant (matrixRepresentation r)) = 12)
        D.physicalBlock D.physicalBlockDim S.card hS)
    (fun S hS => by
      rw [hτ S hS]
      exact transport (fun _ r => Module.finrank ℂ (commutant (matrixRepresentation r)) = 12)
        D.canonicalBlock D.canonicalBlockDim S.card hS)
    (fun S hS g => by
      rw [hρ S hS,hτ S hS]
      exact D.align S hS g) D.matchNative

/-- The remaining identification on the actual tetrahedral physical
tower is an alignment of its Weil cores and the native normalizer. -/
def TetrahedralNativeWeilSupplier : Prop :=
  ∀ (G : GateLibrary), AllWidthsProjectivelyFinite G → (∀ n, Finite (widthGroup G n)) →
    ¬ SatisfiesProductCondition G → ¬ SatisfiesMonomialCondition G →
    HasExactUnaryCharacters G → homogeneousRaySet G = ∅ → (∀ g, Fixed (G.matrix g)) →
    (K G ≃* alternatingGroup (Fin 4)) →
    ∃ k : ℕ, ∃ (L K J : Type) (_ : Group L) (_ : Group K) (_ : Group J) (_ : Group.IsPerfect J),
      Nonempty (TetrahedralWeilAlignment G k L K J)

/-- Construct the actual algebraic frame and reflect the odd-width
Weil descent back through the prepared tower. -/
theorem prepared_clifford_of_actual_residual_a4 (remaining : TetrahedralNativeWeilSupplier)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hno : homogeneousRaySet G = ∅)
    (e : K (preparedLibrary G) ≃* alternatingGroup (Fin 4)) : SatisfiesCliffordCondition (preparedLibrary G) := by
  let J := preparedLibrary G
  let hfJ := preparedFinite G hf
  let hmJ := preparedNonmonomial G hm
  let heJ := preparedLibrary_hasExactUnaryCharacters G
  have hpJ : ¬ SatisfiesProductCondition J := fun h => hp
    ((TensorProductReflection.satisfiesProductCondition_tensorSquareLibrary_iff G).mp
      ((NativePhaseReflection.satisfiesProductCondition_normalizedLibrary_iff _).mp h))
  have hnoJ : homogeneousRaySet J = ∅ := (homogeneousRaySet_preparedLibrary G).trans hno
  obtain ⟨V,hV,hFixed⟩ := exists_algebraic_tetrahedral_frame_of_residual J hfJ hmJ heJ e
  let U := frameLibrary J V hV
  have hfU : AllWidthsProjectivelyFinite U := frameLibrary_allWidthsProjectivelyFinite hV hfJ
  have hFinU (n : ℕ) : Finite (widthGroup U n) := by
    change Finite (widthGroup (frameLibrary J V hV) n)
    rw [frameLibrary_widthGroup]
    letI : Finite (widthGroup J n) := prepared_widthGroup_finite G hf n
    let f := frameConjugation V n
    let q : widthGroup J n → (widthGroup J n).map f := fun g => ⟨f g,⟨g,g.property,rfl⟩⟩
    apply Finite.of_surjective q
    rintro ⟨y,g,hg,he⟩
    exact ⟨⟨g,hg⟩,Subtype.ext he⟩
  have hpU : ¬ SatisfiesProductCondition U := fun h => hpJ (product_of_frameLibrary J V hV h)
  have hmU : ¬ SatisfiesMonomialCondition U := fun h => hmJ (monomial_of_frameLibrary J V hV h)
  have heU := hasExactUnaryCharacters_frameLibrary J V hV heJ
  have hnU := homogeneousRaySet_frameLibrary_eq_empty J V hV hnoJ
  have hK : K U = (K J).map (inUnaryFrameProjective V).toMonoidHom := by
    change K (frameLibrary J V hV) = _
    rw [← H_eq_K_of_exact heU,H_frameLibrary,H_eq_K_of_exact heJ] <;> rfl
  let eK := ((inUnaryFrameProjective V).subgroupMap (K J)).trans (MulEquiv.subgroupCongr hK.symm)
  let eU := eK.symm.trans e
  obtain ⟨k,L,K₀,J₀,hL,hK₀,hJ₀,hPerfect,⟨D⟩⟩ :=
    remaining U hfU hFinU hpU hmU heU hnU hFixed eU
  letI := hL
  letI := hK₀
  letI := hJ₀
  letI := hPerfect
  exact clifford_of_frameLibrary J V hV (clifford_of_tetrahedral_weil_alignment hFixed D)

end
end AdditiveDichotomyRebuild.NativeFiniteTowerActualA4Reduction
