import AdditiveDichotomyRebuild.NativePauliRankThreeCoreActualPerfect
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreActualReflection
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreAbelianResidual

/-! The rank-two physical wire involution and actual quadratic action
select a perfect minimal normal subgroup on the original labels. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module QuadraticMap GateSemantics ProjectiveTower NumberConservingTower
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeParityTranspositionTrace NativeParitySectorWireAction NativePauliEvenToUnary
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeCentralFittingResidualSocle
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- An original wire transposition has displacement rank two on the
actual canonical Pauli label group of either parity sector. -/
theorem canonical_physical_swap_rank_two {d : ℕ} (hd : 2 ≤ d) {e : Bit}
    (G : GateLibrary)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _)) :
    let Q := canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn
    ∃ g : Q, g^2 = 1 ∧ finrank (ZMod 2) (g.val.toLinearMap - LinearMap.id).range = 2 := by
  let a : Fin (d+1) := ⟨0,by omega⟩
  let b : Fin (d+1) := ⟨1,by omega⟩
  let c : Fin (d+1) := ⟨2,by omega⟩
  have hab : a ≠ b := fun h => by cases congrArg Fin.val h
  have hac : a ≠ c := fun h => by cases congrArg Fin.val h
  have hbc : b ≠ c := fun h => by cases congrArg Fin.val h
  let w : widthGroup G (d+1) :=
    ⟨physicalPermutationHom (d+1) (Equiv.swap a b),physicalPermutation_mem_widthGroup G _⟩
  let u := parityWidthRepresentation G (d+1) e hP
  let U := paritySectorUnitary G (d+1) e hP w
  let g := canonicalLabelProjection s u hn w
  refine ⟨g,?_,?_⟩
  · have hw : w^2 = 1 := by
      apply Subtype.ext
      change (physicalPermutationHom (d+1) (Equiv.swap a b))^2 = 1
      rw [← map_pow,pow_two,Equiv.swap_mul_self,map_one]
    change (canonicalLabelProjection s u hn w)^2 = 1
    rw [← map_pow,hw,map_one]
  · have hu : FiniteFormExtension.IsUnitaryMatrix (u w : Mat (parityLabels (d+1) e)) := by
      change FiniteFormExtension.IsUnitaryMatrix
        (parityWidthRepresentation G (d+1) e hP w : Mat (parityLabels (d+1) e))
      rw [← paritySectorUnitary_toUnits G hP w]
      change FiniteFormExtension.IsUnitaryMatrix U.val
      exact ⟨Matrix.mem_unitaryGroup_iff'.mp U.property,Matrix.mem_unitaryGroup_iff.mp U.property⟩
    have ht : ‖Matrix.trace (u w : Mat (parityLabels (d+1) e))‖^2 = (2:ℝ)^(2*d-2) := by
      change ‖Matrix.trace (tensorZParityRestriction e (physicalPermutation (Equiv.swap a b)))‖^2 = _
      rw [norm_trace_transposition_parity_sq e a b c hab hac hbc]
      congr 1
      omega
    exact canonicalLabelAction_displacement_rank_of_trace s u hn w hu (by omega) ht

/-- The actual quadratic label group has a nonabelian perfect minimal
normal subgroup at every half-width greater than three prime to three. -/
theorem canonical_rank_three_actual_perfect_minimal_of_not_three_dvd
    {d : ℕ} (hd : 3 < d) (h3 : ¬ 3 ∣ d)
    {e : Bit} {ε : Bool} (G : GateLibrary)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace ε A d) :
    let Q := canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn
    (∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y) →
    ∃ N : Subgroup Q, MinimalNormal N ∧ Group.IsPerfect N ∧ ¬ IsMulCommutative N := by
  intro Q hT
  have hV : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  have hnd : (polarBilin A).Nondegenerate := by
    cases ε
    · obtain ⟨x,hx⟩ := hA
      exact (isometry_minus_facts (by omega) x hx).2.2
    · obtain ⟨x,hx⟩ := hA
      exact (isometry_plus_facts x hx).2.2
  have hPolar : PolarNondeg A := PolarNondeg.of_forall fun x hx =>
    hnd.1 x (fun y => by simpa only [polarBilin_apply_apply] using hx y)
  obtain ⟨g,hg,hgRank⟩ := canonical_physical_swap_rank_two (by omega : 2 ≤ d) G hP s hn
  obtain ⟨R,hR,hne,hPerf⟩ := canonical_physical_perfect_residual hd G hP s hn
  let : R.Normal := hR
  let : Group.IsPerfect R := hPerf
  obtain ⟨N,hN,hNPerf,hNNoncom⟩ := rank_three_exists_perfect_minimal_in_residual A hPolar
    (by omega : 2 < d) h3 hV Q hT g hg hgRank R hne
  exact ⟨N,hN,hNPerf,hNNoncom⟩

/-- The actual binary Pauli quotient at prime rank has a perfect
nonabelian minimal normal subgroup whose binary representation is irreducible. -/
theorem canonical_rank_three_actual_perfect_minimal {d : ℕ} (hd : 3 < d) (hp : d.Prime)
    {e : Bit} {ε : Bool} (G : GateLibrary)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace ε A d) :
    let Q := canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn
    Q ≤ TauCeti.QuadraticMap.orthogonalGroup A →
    (∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y) →
    ∃ N : Subgroup Q, MinimalNormal N ∧ Group.IsPerfect N ∧ ¬ IsMulCommutative N ∧
      Representation.IsIrreducible ((labelRepresentation Q).comp N.subtype) := by
  intro Q hO hT
  have h3 : ¬ 3 ∣ d := fun h => by
    have hd3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  obtain ⟨N,hN,hNPerf,hNNoncom⟩ := canonical_rank_three_actual_perfect_minimal_of_not_three_dvd
    hd h3 G hP s hn A hA hT
  let : N.Normal := hN.1
  let : Group.IsPerfect N := hNPerf
  exact ⟨N,hN,hNPerf,hNNoncom,
    rank_three_prime_perfect_normal_restriction_irreducible hd hp A hA Q hO hT N hN.2.1⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
