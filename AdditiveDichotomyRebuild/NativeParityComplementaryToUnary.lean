import AdditiveDichotomyRebuild.NativeParityNativeZConjugates
import AdditiveDichotomyRebuild.NativeParityIndependentBlockProduct

/-! A single complementary pair and the original wire permutations
put all the physical block parities into the ambient Pauli subgroup. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeParitySymplecticRefinements NativeExtraspecialPauliFrameBilinear
open NativeParityIndependentBlockProduct NativePauliTwoBlockPhysicalPlacement
open CFSG.FeitThompson QuadraticMap OneSitePauliAlgebra
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000

private theorem blockZ_preserves_parity {n : ℕ} (S : Finset (Fin n)) :
    PreservesPhysicalParity (blockZ S) := by
  intro y x h
  exact Matrix.diagonal_apply_ne _ (fun he => h (by rw [he]))

private theorem conjugate_blockZ {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    physicalPermutation σ * blockZ S * physicalPermutation σ⁻¹ =
      blockZ (S.map σ.toEmbedding) := by
  classical
  ext y x
  change (permutationMatrix (wireAction σ) * blockZ S * permutationMatrix (wireAction σ⁻¹)) y x = _
  rw [show wireAction σ⁻¹ = (wireAction σ)⁻¹ from map_inv (wireActionHom n) σ]
  rw [permutationMatrix_conjugate_apply]
  simp only [blockZ,Matrix.diagonal_apply]
  change (if (wireAction σ).symm y = (wireAction σ).symm x then
      ∏ i ∈ S, (if (wireAction σ).symm y i = 0 then (1 : ℂ) else -1) else 0) =
    if y = x then ∏ i ∈ S.map σ.toEmbedding, (if y i = 0 then (1 : ℂ) else -1) else 0
  simp only [(wireAction σ).symm.injective.eq_iff,wireAction_symm_apply,Finset.prod_map,Equiv.toEmbedding_apply]

variable (G : GateLibrary) {n : ℕ} {e : Bit}
variable (hParity : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n))

private def physicalWire (σ : Equiv.Perm (Fin n)) : widthGroup G n :=
  ⟨physicalPermutationHom n σ,physicalPermutation_mem_widthGroup G σ⟩

private theorem physicalWire_inv (σ : Equiv.Perm (Fin n)) :
    (physicalWire G σ)⁻¹ = physicalWire G σ⁻¹ :=
  Subtype.ext (map_inv (physicalPermutationHom n) σ).symm

private theorem sectorBlockZ_conj (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    let v := parityWidthRepresentation G n e hParity (physicalWire G σ)
    v * sectorBlockZUnit e S * v⁻¹ = sectorBlockZUnit e (S.map σ.toEmbedding) := by
  let g := physicalWire G σ
  let v := parityWidthRepresentation G n e hParity g
  change v * sectorBlockZUnit e S * v⁻¹ = _
  apply Units.ext
  change tensorZParityRestriction e g.val.val * (sectorBlockZUnit e S).val *
    tensorZParityRestriction e (g⁻¹).val.val = (sectorBlockZUnit e (S.map σ.toEmbedding)).val
  rw [sectorBlockZUnit_val,sectorBlockZUnit_val,← parityRestriction_mul (hParity g),
    ← parityRestriction_mul ((hParity g).mul (blockZ_preserves_parity S))]
  rw [show g⁻¹ = physicalWire G σ⁻¹ from physicalWire_inv G σ]
  exact congrArg (tensorZParityRestriction e) (conjugate_blockZ σ S)

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Nonempty (parityLabels n e)]

/-- Once one physical block parity is present, ordinary wire permutations
give the parity ray of every same-cardinality block. -/
theorem block_mem_of_one_block_parity (s : System P (parityLabels n e))
    (hA : representedPauli s ≤ parityProjectiveWidthGroup G n e hParity)
    (hC : ((representedPauli s).subgroupOf (parityProjectiveWidthGroup G n e hParity)).Characteristic)
    {S T : Finset (Fin n)} (hST : S.card = T.card)
    (hs : project (sectorBlockZUnit e S) ∈ representedPauli s) :
    project (sectorBlockZUnit e T) ∈ representedPauli s := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq S T hST
  let v := parityWidthRepresentation G n e hParity (physicalWire G σ)
  have hv : project v ∈ parityProjectiveWidthGroup G n e hParity := ⟨physicalWire G σ,rfl⟩
  have hn := normalizer_le_of_characteristic hA hC ((parityProjectiveWidthGroup G n e hParity).le_normalizer hv)
  have he := congrArg project (sectorBlockZ_conj G hParity σ S (e := e))
  simp only [hσ,map_mul,map_inv] at he
  rw [← he]
  exact (Subgroup.mem_normalizer_iff.mp hn _).mp hs

section NativeBlocks

open NativePauliEvenToUnary

local instance {d : ℕ} : Fact (∀ p : Label d, p*p=1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd
    (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

/-- The original central tensor-Z ray of one local extraspecial block
supplies all the physical unary Z rays at doubled width. -/
theorem unary_mem_of_one_original_extraspecial_block {k : ℕ} (hk : 0 < k)
    (hTotal : ∀ g : widthGroup G ((k+1)+(k+1)),
      PreservesPhysicalParity (g.val.val : QubitMatrix ((k+1)+(k+1))))
    (t : System (Label ((k+1)+k)) (parityLabels ((k+1)+(k+1)) 0))
    (htA : representedPauli t ≤ parityProjectiveWidthGroup G ((k+1)+(k+1)) 0 hTotal)
    (htC : ((representedPauli t).subgroupOf (parityProjectiveWidthGroup G ((k+1)+(k+1)) 0 hTotal)).Characteristic)
    (hirr : LabelIrreducible t (parityProjectiveWidthGroup G ((k+1)+(k+1)) 0 hTotal) htA htC)
    (harity : ∀ a : Fin G.size, G.arity a + 1 < (k+1)+(k+1))
    (E : Subgroup (projectiveWidthGroup G (k+1)))
    (hE : IsExtraspecial 2 E) (hcard : Nat.card E = 2^(2*(2*k)+1))
    {z : E} (hz : Subgroup.zpowers z = Subgroup.center (↥E)) (ho : orderOf z = 2)
    (U : widthGroup G (k+1)) (hUray : widthRay G (k+1) U = z.val) (c : ℂˣ)
    (hU : (U.val : QubitMatrix (k+1)) = (c : ℂ) • tensorPower pauliZ (k+1)) :
    ∀ i : Fin ((k+1)+(k+1)), project (sectorZUnit 0 i) ∈ representedPauli t := by
  obtain ⟨M,w,hM,hMcard,hw,how,he⟩ := exists_original_complementary_extraspecial G hTotal
    (by omega : 0 < k+1) E hE hcard hz ho U hUray c hU
  let u := parityWidthRepresentation G ((k+1)+(k+1)) 0 hTotal
  have hn (g : widthGroup G ((k+1)+(k+1))) : project (u g) ∈
      Subgroup.normalizer ((labelProjective t).range : Set _) :=
    normalizer_le_of_characteristic htA htC
      ((sectorImage u).le_normalizer (show project (u g) ∈ sectorImage u from ⟨g,rfl⟩))
  have ht (p : Label ((k+1)+k)) : labelProjective t p ∈ sectorImage u := htA ⟨p,rfl⟩
  have hc := extraspecial_center_mem_canonicalPaulis t u hn ht hM
    (show 0 < 2*(2*k) by omega) hMcard hw how M.subtype (by omega)
  have hLeft : project (sectorBlockZUnit 0 (Finset.univ.map (leftPlacement (k+1)))) ∈ representedPauli t := by
    obtain ⟨p,hp⟩ := hc
    exact ⟨p,(congrArg Subtype.val hp).trans he⟩
  have hLarge : 3 < (k+1)+(k+1) := by omega
  have hProper : k+1 < (k+1)+(k+1) := by omega
  apply unary_mem_of_block_parities G t hTotal htA htC hirr hLarge harity
    (show 0 < k+1 by omega) hProper
  intro S hS
  exact block_mem_of_one_block_parity G hTotal t htA htC (by simp [hS]) hLeft

/-- A single local extraspecial block with the original central tensor-Z
ray is enough for one reconstructed physical frame at doubled width. -/
theorem common_frame_of_one_original_extraspecial_block {k : ℕ} (hk : 0 < k)
    (hTotal : ∀ g : widthGroup G ((k+1)+(k+1)),
      PreservesPhysicalParity (g.val.val : QubitMatrix ((k+1)+(k+1))))
    (t : System (Label ((k+1)+k)) (parityLabels ((k+1)+(k+1)) 0))
    (htA : representedPauli t ≤ parityProjectiveWidthGroup G ((k+1)+(k+1)) 0 hTotal)
    (htC : ((representedPauli t).subgroupOf (parityProjectiveWidthGroup G ((k+1)+(k+1)) 0 hTotal)).Characteristic)
    (hirr : LabelIrreducible t (parityProjectiveWidthGroup G ((k+1)+(k+1)) 0 hTotal) htA htC)
    (harity : ∀ a : Fin G.size, G.arity a + 1 < (k+1)+(k+1))
    (E : Subgroup (projectiveWidthGroup G (k+1)))
    (hE : IsExtraspecial 2 E) (hcard : Nat.card E = 2^(2*(2*k)+1))
    {z : E} (hz : Subgroup.zpowers z = Subgroup.center (↥E)) (ho : orderOf z = 2)
    (U : widthGroup G (k+1)) (hUray : widthRay G (k+1) U = z.val) (c : ℂˣ)
    (hU : (U.val : QubitMatrix (k+1)) = (c : ℂ) • tensorPower pauliZ (k+1))
    (hwidth : ∀ a b : NativeZIndex G,
      nativeZWidth G a + nativeZWidth G b < (k+1)+(k+1)) :
    OneSiteOverlapRigidity.HasCommonDiagonalFrame (nativeZWidth G) (nativeZMatrix G) ∨
      OneSiteOverlapRigidity.HasCommonSignedPauliTensorFrame (nativeZWidth G) (nativeZMatrix G) := by
  exact common_frame_of_nativeZ_sectorPaulis G t hTotal htA htC
    (unary_mem_of_one_original_extraspecial_block G hk hTotal t htA htC hirr harity
      E hE hcard hz ho U hUray c hU) hwidth

end NativeBlocks

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
