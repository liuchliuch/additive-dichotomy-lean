import AdditiveDichotomyRebuild.NativeParityPrimeCoreActual
import AdditiveDichotomyRebuild.NativeParityActualRankThree
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOrbitDivisor
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddSocle
import CFSG.LocalAnalysis.ComponentInitial.BinaryNonsingularStabilizer

/-! Odd-characteristic catalogue exclusions for the literal rank-three
Pauli action of the original parity-sector width group. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace NativeParityPrimeCore NativePauliTransitiveCore
open NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativePauliEvenToUnary CFSG.Blueprint CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
open QuadraticMap

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {d : ℕ} {e : Bit}

local instance rankThreeWireBinaryLabel : Fact (∀ p : Label d, p*p=1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd
    (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

/-- The original width group's wire permutations, acting on the actual
canonical Pauli quotient of the parity sector. -/
def canonicalRankThreeWireAction
    (G : GateLibrary)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _)) :
    Equiv.Perm (Fin (d+1)) →* canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn :=
  (canonicalLabelProjection s (parityWidthRepresentation G (d+1) e hP) hn).comp
    ((physicalPermutationHom (d+1)).codRestrict _ (physicalPermutation_mem_widthGroup G))

/-- The canonical wire action inherits the faithfulness of the same
physical permutations on the ordinary Pauli image. -/
theorem canonicalRankThreeWireAction_injective
    (G : GateLibrary) (hd : 4 ≤ d)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _)) :
    Function.Injective (canonicalRankThreeWireAction G hP s hn) := by
  let u := parityWidthRepresentation G (d+1) e hP
  let σ := paritySectorUnitary G (d+1) e hP
  let L := σ.range
  let hN := paritySectorUnitary_range_normalizes G hP s hn
  let hperm := parityWirePermutation_mem_sectorUnitary_range (e := e) G hP
  let w := (parityWirePermutation e).codRestrict L hperm
  let v := (physicalPermutationHom (d+1)).codRestrict (widthGroup G (d+1))
    (physicalPermutation_mem_widthGroup G)
  have hA (τ : Equiv.Perm (Fin (d+1))) : pauliAction s L hN (w τ) =
      labelAut (canonicalRankThreeWireAction G hP s hn τ).val := by
    have hσ : σ (v τ) = (w τ).val := Subtype.ext (parityWirePermutation_val e τ).symm
    have hU : Unitary.toUnits (w τ).val = u (v τ) := by
      rw [← hσ]
      exact paritySectorUnitary_toUnits G hP (v τ)
    have hR : RealizesAction s (Unitary.toUnits (w τ).val) (pauliAction s L hN (w τ)) := by
      rw [pauliAction_apply]
      exact labelActionOfNormalizer_realizes s _ _
    rw [hU] at hR
    apply MulEquiv.ext
    intro p
    exact projective_representatives_injective s ((hR p).symm.trans
      (canonicalLabelProjection_realizes s u hn (v τ) p))
  intro x y hxy
  apply wirePauliAction_injective s L hN hperm hd
  apply Subtype.ext
  apply Units.ext
  apply LinearMap.ext
  intro z
  change (labelLinearAction (pauliAction s L hN (w x))).val z =
    (labelLinearAction (pauliAction s L hN (w y))).val z
  simp only [labelLinearAction_apply,hA,hxy]

/-- The two nonsingular-orbit signs supply the actual large binary
primitive period in the normal subgroup's ambient automorphism group. -/
theorem canonical_rank_three_socle_orbit_prime {k : ℕ} (hk : 4 ≤ k) (h6 : k+1 ≠ 6) {ε : Bool}
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal : canonicalLabelQuotient s u hn →* MulAut N)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧
      (orderOf (2 : ZMod q) = k+1 ∨ orderOf (2 : ZMod q) = 2*(k+1)) ∧
      q ∣ Nat.card (MulAut N) := by
  classical
  let Q := canonicalLabelQuotient s u hn
  let : Fintype Q := Fintype.ofSurjective (canonicalLabelProjection s u hn)
    (canonicalLabelProjection_surjective s u hn)
  have hpres (g : Q) (v : HyperbolicSpace (k+1)) : A (g.val v) = A v :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) v
  have hT := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k) hA s u hn hO hU hm
  have htrans (x y : HyperbolicSpace (k+1)) (hx : A x ≠ 0) (hy : A y ≠ 0) :
      ∃ g : Q, g.val x = y :=
    hT x y (fun h => hx (h ▸ map_zero A)) (fun h => hy (h ▸ map_zero A))
      (((zero_or_one_zmod (A x)).resolve_left hx).trans
        ((zero_or_one_zmod (A y)).resolve_left hy).symm)
  obtain ⟨q,hq,hq2,⟨j,hj⟩,hqQ⟩ := exists_prime_binary_order_dvd_of_nonsingular_transitive
    hk h6 hA Q.subtype hpres htrans (MonoidHom.id Q) Function.injective_id
  let : Fact q.Prime := ⟨hq⟩
  have hdim : finrank (ZMod 2) (HyperbolicSpace (k+1)) = 2*(k+1) := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  have hbound := orderOf_two_le_finrank_of_dvd_card Q hq2 hqQ
  rw [hdim,hj,mul_comm 2 (k+1)] at hbound
  have hjle := Nat.le_of_mul_le_mul_left hbound (by omega : 0 < k+1)
  have hdiv := ZMod.orderOf_dvd_card_sub_one (CFSG.Timmesfeld.Bang.two_ne_zero_zmod hq2)
  have hjpos : j ≠ 0 := by
    intro hzero
    rw [hj,hzero,mul_zero,zero_dvd_iff] at hdiv
    have := hq.two_le
    omega
  refine ⟨q,hq,hq2,?_,hqQ.trans (Subgroup.card_dvd_of_injective _ hfaith)⟩
  have : j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl
  · left
    rwa [mul_one] at hj
  · right
    rwa [mul_comm] at hj

/-- The odd-characteristic catalogue contradictions use the original
wire alternating subgroup and the sixteen-divisibility in the actual
conjugation image. -/
theorem no_rank_three_odd_model_of_sufficient_wire_order {N : Type} [Group N] {d wires : ℕ}
    (hd : 518 < d) (hWire : 4*((d+1)/4) ≤ wires) (hWires : 248 < wires/4) (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (altIn : Group.IsSolvable (Outer N) →
      ∃ φ : alternatingGroup (Fin wires) →* N, Function.Injective φ)
    (h16Aut : 16 ∣ Nat.card (MulAut N))
    {t : StatedLieTag} {n p f : ℕ} (hp2 : p ≠ 2) :
    ¬ LieModel N t n p f := by
  intro h
  by_cases ht : t ∈ classicalTags
  · have hM := h.statedClassicalModel ht
    obtain ⟨φ,hφ⟩ := altIn
      (CFSG.ComponentClassification.CatalogueSchreierAssembly.classical_model_outer_solvable hM)
    exact no_odd_classical_of_sufficient_alternating_degree (by omega) hWire hSp φ hφ hp2 hM
  rcases h with ⟨ht',_⟩ | ⟨rfl,ht',h⟩ | ⟨rfl,ht',h⟩ | ⟨rfl,rfl,h⟩
  · exact ht ht'
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : wires ≠ 0)
    have ordinary {tag : StatedLieTag}
        (ho : tag = .G2 ∨ tag = .F4 ∨ tag = .E6 ∨ tag = .E7 ∨ tag = .E8)
        (hm : ChevalleyExceptionalModel N tag p f) : False := by
      obtain ⟨φ,hφ⟩ := altIn
        (CFSG.LieType.Chevalley.exceptional_ordinary_model_Schreier N tag p f ho hm).1
      exact no_odd_ordinary_exceptional_of_alternating_embedding (by omega) φ hφ ho hp2 hm
    simp only [chevalleyExceptionalTags,Finset.mem_insert,Finset.mem_singleton] at ht'
    cases t with
    | G2 | F4 | E6 | E7 | E8 =>
      exact ordinary (by simp) h
    | twistedE6 =>
      obtain ⟨φ,hφ⟩ := altIn
        ((CFSG.LieType.Chevalley.exceptional_diagram_fixed_model_Schreier N p f).2.2 (Or.inl h))
      exact no_odd_diagram_exceptional_of_alternating_embedding (by omega) φ hφ hp2 (Or.inl h)
    | trialityD4 =>
      obtain ⟨φ,hφ⟩ := altIn
        ((CFSG.LieType.Chevalley.exceptional_diagram_fixed_model_Schreier N p f).2.2 (Or.inr h))
      exact no_odd_diagram_exceptional_of_alternating_embedding (by omega) φ hφ hp2 (Or.inr h)
    | _ => simp at ht'
  · simp only [reeTitsTags,Finset.mem_insert,Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    · exact not_sixteen_dvd_card_aut_smallRee h h16Aut
    · exact hp2 h.1.2.2.2.1
    · exact hp2 h.1.2.2.2.1
  · exact hp2 h.1


theorem no_rank_three_odd_model_of_wire_order {N : Type} [Group N] {d : ℕ}
    (hd : 994 < d) (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (altIn : Group.IsSolvable (Outer N) →
      ∃ φ : alternatingGroup (Fin (d+1)) →* N, Function.Injective φ)
    (h16Aut : 16 ∣ Nat.card (MulAut N))
    {t : StatedLieTag} {n p f : ℕ} (hp2 : p ≠ 2) :
    ¬ LieModel N t n p f :=
  no_rank_three_odd_model_of_sufficient_wire_order (by omega) (by omega) (by omega)
    hSp altIn h16Aut hp2

/-- At large width, no odd-characteristic Lie catalogue model fits a
faithfully acted-on normal subgroup of the original rank-three Pauli quotient. -/
theorem canonical_rank_three_no_odd_socle
    (G : GateLibrary) {k : ℕ} (hlarge : 994 < k+1) {ε : Bool}
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) (parityLabels (k+2) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+2) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn ≤
      TauCeti.QuadraticMap.orthogonalGroup A)
    (N : Subgroup (canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn)) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N)))
    {t : StatedLieTag} {n p f : ℕ} (hp2 : p ≠ 2) : ¬ LieModel N t n p f := by
  intro h
  classical
  let d := k+1
  let u := parityWidthRepresentation G (k+2) e hP
  let Q := canonicalLabelQuotient s u hn
  let W := canonicalRankThreeWireAction G hP s hn
  have hW : Function.Injective W := canonicalRankThreeWireAction_injective G (by omega) hP s hn
  let Alt := alternatingGroup (Fin (d+1))
  let : Group.IsPerfect Alt := ⟨commutator_alternatingGroup_eq_top (by rw [Nat.card_fin]; omega)⟩
  have altIn (hSolv : Group.IsSolvable (Outer N)) :
      ∃ φ : Alt →* N, Function.Injective φ := by
    let : Group.IsSolvable (Outer N) := hSolv
    let f := W.comp Alt.subtype
    have hf := perfect_image_le_faithful_normal hfaith f
    exact ⟨f.codRestrict N (fun x => hf ⟨x,rfl⟩),
      fun x y he => Alt.subtype_injective (hW (congrArg Subtype.val he))⟩
  let B := polarBilin A
  have hAlt : B.IsAlt := by
    intro v
    change polarBilin A v v = 0
    rw [polarBilin_apply_apply,polar_self]
    exact (show ∀ t : ZMod 2, 2 • t = 0 by decide) (A v)
  let J := TauCeti.BilinForm.isometryGroup B
  have hle : Q ≤ J := by
    intro g hg
    apply TauCeti.BilinForm.mem_isometryGroup_iff.mpr
    intro v w
    have he := TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO hg)
    simp only [B,polarBilin_apply_apply,polar,← map_add g,he]
  have hdim : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  obtain ⟨EJ⟩ := BinaryStabilizer.nonempty_isometryGroup_mulEquiv_statedSp hAlt
    (standard_quadratic_nondegenerate (by omega : 1 ≤ k) hA) hdim
  let j := (Subgroup.inclusion hle).comp N.subtype
  have hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)) := by
    rw [← Nat.card_congr EJ.toEquiv]
    exact Subgroup.card_dvd_of_injective j ((Subgroup.inclusion_injective hle).comp N.subtype_injective)
  have hWire := Subgroup.card_dvd_of_injective W hW
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α := Fin (d+1)),Fintype.card_fin] at hWire
  have h16 := (by decide : 16 ∣ (6 : ℕ).factorial).trans
    ((Nat.factorial_dvd_factorial (by omega : 6 ≤ d+1)).trans hWire)
  exact no_rank_three_odd_model_of_wire_order hlarge hSp altIn
    (h16.trans (Subgroup.card_dvd_of_injective _ hfaith)) hp2 h

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
