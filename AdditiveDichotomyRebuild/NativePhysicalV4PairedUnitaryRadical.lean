import AdditiveDichotomyRebuild.NativePhysicalV4PairedJointWireRank
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryLabelRadical

/-! The literal doubled joint action also has a binary quotient with
trivial solvable radical and a perfect minimal normal subgroup. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeParitySymplecticRefinements
open NativeBinaryGLCocycle NativeParityOrthogonalGraph QuadraticMap Module

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

local instance v4PairedEuclideanInner (i : Type*) [Fintype i] :
    InnerProductSpace ℂ (EuclideanSpace ℂ i) := PiLp.innerProductSpace (fun _ : i => ℂ)

/-- The original doubled width has label rank `2*d` and satisfies
this theorem with `n = (d+1)+(d+1)`. -/
theorem jointSector_unitary_pauli_perfect_minimal_normal {n d : ℕ} {a b : Bit}
    (hd : 2 < d) (he : Even n) (hwidth : n = d+2)
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G) [Fintype (widthGroup G n)]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : OrthonormalBasis ι ℂ (jointSector n a b)) (s : System (Label d) ι)
    (i j c : Fin n) (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) :
    let u := jointWidthRepresentation G hG B.toBasis
    ∀ (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)),
      (∀ p q : Label d, binaryValue s p q = polar (hyperbolicForm d) p.toAdd q.toAdd) →
      FiniteMoment.fourthMoment (fun g => (jointSectorUnitary G hG B g).val) = 2 →
      let Q := canonicalLabelQuotient s u hn
      CFSG.solvableRadical Q = ⊥ ∧
        ∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ Group.IsPerfect N ∧
          ∀ A : Subgroup Q, A.Normal → A ≤ N → A = ⊥ ∨ A = N := by
  intro u hn hPair hM Q
  let w : widthGroup G n :=
    ⟨physicalPermutationHom n (Equiv.swap i j),physicalPermutation_mem_widthGroup G _⟩
  let q := canonicalLabelProjection s u hn w
  have hW : w^2 = 1 := by
    apply Subtype.ext
    change (physicalPermutationHom n (Equiv.swap i j))^2 = 1
    rw [← map_pow,pow_two,Equiv.swap_mul_self,map_one]
  let : Fact (∀ p : Label d, p*p = 1) :=
    ⟨fun p => congrArg Multiplicative.ofAdd
      (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩
  have hQ : Q ≤ hyperbolicSymplectic d :=
    canonicalLabelAction_symplectic s u hn (fun x y => by
      have hp := hPair (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
      change binaryValue s (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) =
        polar (hyperbolicForm d) x y at hp
      rw [← hp,sign_binaryValue])
  have hu : NativeMultiplicityMoments.matrixUnits (jointSectorUnitary G hG B) = u :=
    jointSectorUnitary_matrixUnits G hG B
  have hU (g : widthGroup G n) : FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι) := by
    rw [← hu]
    exact (jointSectorUnitary G hG B g).property
  have hM' : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 2 := by
    rw [← hu]
    exact hM
  have hqSq : q^2 = 1 := by
    dsimp only [q]
    rw [← map_pow,hW,map_one]
  have hr : finrank (ZMod 2) (q.val.toLinearMap - LinearMap.id).range = 2 :=
    joint_wire_swap_label_rank B.toBasis G hG s i j c hij hic hjc he hwidth (by omega) hn (hU w)
  exact label_perfect_minimal_normal_of_rank_two Q hQ hd
    (canonical_nonzero_transitive_of_moment_two s u hn hU hM') q hqSq hr

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
