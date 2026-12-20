import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEvenExceptional
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreFixedSocle
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSuzuki
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenTriality
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreLargeRee

/-! Exclude every even exceptional catalogue model on the actual
prime-width rank-three Pauli quotient. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module GateSemantics ProjectiveTower NativeParitySectorWireAction NativeParityTranspositionTrace
open NativePauliTransitiveCore NativePauliEvenToUnary
open NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.Blueprint CFSG.Open CFSG.Timmesfeld CFSG.Assembly.LowTwoRank
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.LocalAnalysis.ComponentInitial
open NativeFiniteFourthMomentAlmostSimple (titsProjectiveOrderBound)
open QuadraticMap

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Triality and the large Ree models also fail the actual orbit and
symplectic order constraints at prime width. -/
theorem canonical_rank_three_no_even_triality_or_largeRee
    {k : ℕ} (hk : 4 ≤ k) (hp : (k+1).Prime) {ε : Bool}
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N)))
    {f : ℕ} : ¬ (LieModel N .trialityD4 0 2 f ∨ LieModel N .twistedF4 0 2 f) := by
  intro h
  let Q := canonicalLabelQuotient s u hn
  let : Finite Q := Finite.of_surjective (canonicalLabelProjection s u hn)
    (canonicalLabelProjection_surjective s u hn)
  let : Finite N := Subtype.finite
  have h6 : k+1 ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
  obtain ⟨r,hr,-,hord,hrAut⟩ := canonical_rank_three_socle_orbit_prime hk h6 A hA s u hn hO hU hm N hfaith
  let j := orderOf (2 : ZMod r)
  have hj : 0 < j := by change 0 < orderOf (2 : ZMod r); rcases hord with h | h <;> rw [h] <;> omega
  have hdj : k+1 ∣ j := by
    change k+1 ∣ orderOf (2 : ZMod r)
    rcases hord with h | h
    · rw [h]
    · exact h ▸ dvd_mul_left _ _
  have hPrim : IsPrimitivePrimeDivisor r j := ⟨hr,Bang.primitive_of_orderOf rfl⟩
  let B := polarBilin A
  have hB : B.Nondegenerate := standard_quadratic_nondegenerate (by omega : 1 ≤ k) hA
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
  have hdim : finrank (ZMod 2) (HyperbolicSpace (k+1)) = 2*(k+1) := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  obtain ⟨EJ⟩ := BinaryStabilizer.nonempty_isometryGroup_mulEquiv_statedSp hAlt hB hdim
  let inc := (Subgroup.inclusion hle).comp N.subtype
  have hSp : Nat.card N ∣ Nat.card (StatedSp (k+1) (ZMod 2)) := by
    rw [← Nat.card_congr EJ.toEquiv]
    exact Subgroup.card_dvd_of_injective inc ((Subgroup.inclusion_injective hle).comp N.subtype_injective)
  rcases h with h | h
  · exact no_even_triality_of_rank_primitive_aut hp (by omega) (h.chevalleyExceptionalModel (by decide))
      hSp hj hdj hPrim hrAut
  · exact no_even_largeRee_of_rank_primitive_aut hp (by omega) (h.reeTitsModel (by decide)).2
      hSp hj hdj hPrim hrAut

/-- The original physical parity sector excludes all even exceptional
models at prime width above the fixed Tits bound. -/
theorem canonical_physical_rank_three_no_even_exceptional
    (G : GateLibrary) {k : ℕ} (hk : 4 ≤ k) (hp : (k+1).Prime) {ε : Bool} {e : Bit}
    [Fintype (widthGroup G (k+2))]
    (hlarge : titsProjectiveOrderBound < k+1)
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) (parityLabels (k+2) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+2) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn ≤
      TauCeti.QuadraticMap.orthogonalGroup A)
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue
      (parityWidthRepresentation G (k+2) e hP)) = 3)
    (N : Subgroup (canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn)) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N)))
    {t : StatedLieTag} {n f : ℕ} (ht : t ∉ classicalTags) : ¬ LieModel N t n 2 f := by
  intro h
  have hn0 : n = 0 := by
    rcases h with ⟨ht',_⟩ | ⟨hn0,_,_⟩ | ⟨hn0,_,_⟩ | ⟨hn0,_,_⟩
    · exact (ht ht').elim
    all_goals exact hn0
  subst n
  let u := parityWidthRepresentation G (k+2) e hP
  have hU (g : widthGroup G (k+2)) : FiniteFormExtension.IsUnitaryMatrix (u g : Mat (parityLabels (k+2) e)) := by
    change FiniteFormExtension.IsUnitaryMatrix (parityWidthRepresentation G (k+2) e hP g : Mat (parityLabels (k+2) e))
    rw [← paritySectorUnitary_toUnits G hP g]
    let U := paritySectorUnitary G (k+2) e hP g
    change FiniteFormExtension.IsUnitaryMatrix U.val
    exact ⟨Matrix.mem_unitaryGroup_iff'.mp U.property,Matrix.mem_unitaryGroup_iff.mp U.property⟩
  cases t with
  | PSL | PSU | PSp | POmegaOdd | POmegaPlus | POmegaMinus => exact ht (by decide)
  | G2 | F4 | E6 | E7 | E8 | twistedE6 =>
    exact canonical_rank_three_no_even_exceptional_six hk hp A hA s u hn hO hU hm N hfaith
      (by simp) h
  | trialityD4 =>
    exact canonical_rank_three_no_even_triality_or_largeRee hk hp A hA s u hn hO hU hm N hfaith (.inl h)
  | twistedF4 =>
    exact canonical_rank_three_no_even_triality_or_largeRee hk hp A hA s u hn hO hU hm N hfaith (.inr h)
  | twistedB2 =>
    exact canonical_rank_three_no_suzuki_socle G (d := k+1) (by omega) hP s hn N hfaith
      h.suzukiModel.2
  | twistedG2 =>
    have hbad : (2 : ℕ) = 3 := h.admissible.2.2.2.1
    contradiction
  | Tits =>
    let Q := canonicalLabelQuotient s u hn
    let : Finite Q := Finite.of_surjective (canonicalLabelProjection s u hn)
      (canonicalLabelProjection_surjective s u hn)
    let : Finite N := Subtype.finite
    have hAut := canonical_rank_three_socle_aut_order_gt hk hp A hA s u hn hO hU hm N hfaith
    have hBound := autOrder_le_tits_bound (h.reeTitsModel (by decide)).2
    have hBad : 2*(k+1) < titsProjectiveOrderBound := hAut.trans_le hBound
    omega

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
