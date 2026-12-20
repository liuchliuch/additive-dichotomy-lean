import AdditiveDichotomyRebuild.NativePhysicalV4PairedWireRank
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSocle
import AdditiveDichotomyRebuild.NativeParityLabelMomentTwo
import AdditiveDichotomyRebuild.NativeParitySymplecticPairing
import AdditiveDichotomyRebuild.NativeCentralFittingResidualProjective

/-! The actual rank-two transpositions and unitary moment exclude a
nontrivial solvable radical of the original V4 binary block quotient. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativePauliEvenToUnary NativeParityTranspositionTrace
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeParitySymplecticRefinements
open NativePauliTransitiveCore NativeCentralFittingResidualProjective QuadraticMap Module CFSG.LocalAnalysis.ComponentInitial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The radical computation on the symplectic units applies directly
to the binary linear equivalences used by the canonical label action. -/
theorem label_solvableRadical_eq_bot_of_rank_two {d : ℕ}
    (Q : Subgroup (HyperbolicLinear d)) (hQ : Q ≤ hyperbolicSymplectic d) (hd : 2 < d)
    (hTrans : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ q : Q, q.val x = y)
    (q : Q) (hq : q^2 = 1)
    (hr : finrank (ZMod 2) (q.val.toLinearMap - LinearMap.id).range = 2) :
    CFSG.solvableRadical Q = ⊥ := by
  let E := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (HyperbolicSpace d)).symm
  let U := Q.map E.toMonoidHom
  let f := Q.equivMapOfInjective E.toMonoidHom E.injective
  let B := polarBilin (hyperbolicForm d)
  have hU : U ≤ bilinIsometryGroup B := by
    rintro _ ⟨g,hg,rfl⟩
    apply mem_bilinIsometryGroup.mpr
    intro x y
    change B (g x) (g y) = B x y
    simpa only [B,polarBilin_apply_apply] using hQ hg x y
  have huTrans (x y : HyperbolicSpace d) (hx : x ≠ 0) (hy : y ≠ 0) :
      ∃ g ∈ U, (g : Module.End (ZMod 2) (HyperbolicSpace d)) x = y := by
    obtain ⟨g,hg⟩ := hTrans x y hx hy
    exact ⟨E g.val,⟨g.val,g.property,rfl⟩,hg⟩
  have hDim : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  have huSq : (E q.val)^2 = 1 := by
    rw [← map_pow]
    exact (congrArg (fun g : Q => E g.val) hq).trans (map_one E)
  have hRad := solvableRadical_eq_bot_of_rank_two
    (polar_hyperbolicForm_alternating d) (polar_hyperbolicForm_nondegenerate d)
    hd hDim U hU huTrans (E q.val) ⟨q.val,q.property,rfl⟩ huSq hr
  apply eq_bot_iff.mpr
  apply sSup_le
  rintro A ⟨hA,hS⟩
  let : Group.IsSolvable A := hS
  have hN : (A.map f.toMonoidHom).Normal := hA.map _ f.surjective
  have hSol : Group.IsSolvable (A.map f.toMonoidHom) :=
    Group.isSolvable_of_surjective (f.toMonoidHom.subgroupMap_surjective A)
  have hle : A.map f.toMonoidHom ≤ CFSG.solvableRadical U := le_sSup ⟨hN,hSol⟩
  have he : A.map f.toMonoidHom = ⊥ := le_bot_iff.mp (hRad ▸ hle)
  exact ((Subgroup.map_eq_bot_iff_of_injective _ f.injective).mp he).le

/-- A transitive symplectic binary group with a rank-two involution has
an actual perfect minimal normal subgroup and trivial solvable radical. -/
theorem label_perfect_minimal_normal_of_rank_two {d : ℕ}
    (Q : Subgroup (HyperbolicLinear d)) (hQ : Q ≤ hyperbolicSymplectic d) (hd : 2 < d)
    (hTrans : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ q : Q, q.val x = y)
    (q : Q) (hq : q^2 = 1)
    (hr : finrank (ZMod 2) (q.val.toLinearMap - LinearMap.id).range = 2) :
    CFSG.solvableRadical Q = ⊥ ∧
      ∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ Group.IsPerfect N ∧
        ∀ A : Subgroup Q, A.Normal → A ≤ N → A = ⊥ ∨ A = N := by
  have hRad := label_solvableRadical_eq_bot_of_rank_two Q hQ hd hTrans q hq hr
  refine ⟨hRad,?_⟩
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  let : Nontrivial Q := nontrivial_of_ne q 1 (fun h => by
    have he : q.val.toLinearMap = LinearMap.id :=
      congrArg (fun g : Q => g.val.toLinearMap) h
    rw [he,sub_self,LinearMap.range_zero,finrank_bot] at hr
    omega)
  obtain ⟨N,hN,hne,hMin⟩ := exists_minimal_normal (Q := Q)
  let : N.Normal := hN
  refine ⟨N,hN,hne,minimal_normal_perfect (fun A hA hS => ?_) N hne hMin,hMin⟩
  have hle : A ≤ CFSG.solvableRadical Q := le_sSup ⟨hA,hS⟩
  exact le_bot_iff.mp (hRad ▸ hle)


/-- Under the actual odd V4 block's unitary moment and literal Pauli
alternative, the quotient has trivial solvable radical and an actual
perfect minimal normal subgroup, ready for finite-group catalogue use. -/
theorem oddLogical_unitary_pauli_perfect_minimal_normal {d : ℕ} (hd : 2 < d)
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    [Fintype (widthGroup G (d+1))]
    (s : System (Label d) (parityLabels (d+1) 0))
    (i j c : Fin (d+1)) (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) :
    let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
    ∀ (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)),
      (∀ p q : Label d, binaryValue s p q = polar (hyperbolicForm d) p.toAdd q.toAdd) →
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (d+1) g).val) = 2 →
      let Q := canonicalLabelQuotient s u hn
      CFSG.solvableRadical Q = ⊥ ∧
        ∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ Group.IsPerfect N ∧
          ∀ A : Subgroup Q, A.Normal → A ≤ N → A = ⊥ ∨ A = N := by
  dsimp only
  intro hn hPair hM
  let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
  let w : widthGroup G (d+1) :=
    ⟨physicalPermutationHom (d+1) (Equiv.swap i j),physicalPermutation_mem_widthGroup G _⟩
  have hW : w^2 = 1 := by
    apply Subtype.ext
    change (physicalPermutationHom (d+1) (Equiv.swap i j))^2 = 1
    rw [← map_pow,pow_two,Equiv.swap_mul_self,map_one]
  let Q := canonicalLabelQuotient s u hn
  let q := canonicalLabelProjection s u hn w
  let : Fact (∀ p : Label d, p*p = 1) :=
    ⟨fun p => congrArg Multiplicative.ofAdd
      (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩
  have hQ : Q ≤ hyperbolicSymplectic d :=
    canonicalLabelAction_symplectic s u hn (fun x y => by
      have hp := hPair (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
      change binaryValue s (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) =
        polar (hyperbolicForm d) x y at hp
      rw [← hp,sign_binaryValue])
  have hu : NativeMultiplicityMoments.matrixUnits (oddLogicalUnitary G hG (d+1)) = u :=
    oddLogicalUnitary_matrixUnits G hG (d+1)
  have hU (g : widthGroup G (d+1)) : FiniteFormExtension.IsUnitaryMatrix
      (u g : Mat (parityLabels (d+1) 0)) := by
    rw [← hu]
    exact (oddLogicalUnitary G hG (d+1) g).property
  have hM' : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 2 := by
    rw [← hu]
    exact hM
  have hqSq : q^2 = 1 := by
    dsimp only [q]
    rw [← map_pow,hW,map_one]
  have hr : finrank (ZMod 2) (q.val.toLinearMap - LinearMap.id).range = 2 :=
    oddLogical_wire_swap_label_rank G hG s hn i j c hij hic hjc (by omega)
  exact label_perfect_minimal_normal_of_rank_two Q hQ hd
    (canonical_nonzero_transitive_of_moment_two s u hn hU hM') q hqSq hr

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
