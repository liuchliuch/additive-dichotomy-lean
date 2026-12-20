import AdditiveDichotomyRebuild.NativeCentralFittingResidualProjective
import AdditiveDichotomyRebuild.NativeMomentTwoCoreClifford

/-! Source-facing residual structure for actual faithful finite unitary
designs.  The original moment hypotheses produce either a physical Clifford
frame or a central Fitting subgroup, central solvable radical and a genuine
nonabelian perfect minimal normal subgroup of the central quotient. -/
namespace AdditiveDichotomyRebuild.NativeCentralFittingResidual
open GateSemantics NativeCharacteristicPCore NativeMomentTwoCoreClifford
open NativeCentralFittingResidualSolvable NativeCentralFittingResidualProjective
open FiniteMomentCommutant
noncomputable section
set_option maxHeartbeats 1000000
variable {G : Type*} [Group G] [Fintype G]

/-- A finite unitary representation of dimension at least two and fourth
moment below four has a nontrivial actual central quotient. -/
theorem projective_nontrivial_of_small_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4) :
    Nontrivial (G ⧸ Subgroup.center G) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let σ := matrixRepresentation (Unitary.toUnits.comp ρ)
  have : Representation.IsIrreducible σ :=
    SmallMomentIrreducibility.isIrreducible_of_fourthMoment_lt_four
      (Unitary.toUnits.comp ρ) (fun g => (ρ g).property.1) hm
  apply QuotientGroup.nontrivial_iff.mpr
  intro hz
  have : IsMulCommutative G := Subgroup.center_eq_top_iff.mp hz
  have he := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative σ
  have he' : Fintype.card ι = 1 := by simpa using he
  omega

/-- The residual alternative records actual group objects.  In particular
its minimal normal subgroup is produced by finite selection in the proof. -/
def ResidualStructure : Prop :=
  fitting (G := G) = Subgroup.center G ∧
  solvableRadical (G := G) = Subgroup.center G ∧
  Subgroup.center (G ⧸ Subgroup.center G) = ⊥ ∧
  (∀ R : Subgroup (G ⧸ Subgroup.center G), R.Normal → Group.IsSolvable R → R = ⊥) ∧
  ∃ N : Subgroup (G ⧸ Subgroup.center G), N.Normal ∧ N ≠ ⊥ ∧
    (∀ K : Subgroup (G ⧸ Subgroup.center G), K.Normal → K ≤ N → K = ⊥ ∨ K = N) ∧
    Group.IsPerfect N ∧ ¬ IsMulCommutative N

/-- Complete elementary residual reduction from the actual prime cores. -/
theorem residual_of_central_prime_cores
    (hcores : ∀ p : ℕ, p.Prime → pCore p G ≤ Subgroup.center G)
    [Nontrivial (G ⧸ Subgroup.center G)] : ResidualStructure (G := G) := by
  refine ⟨fitting_eq_center hcores,solvableRadical_eq_center hcores,
    projective_center_eq_bot hcores,?_,exists_projective_perfect_minimal_normal hcores⟩
  intro R hR hs
  have := hR
  have := hs
  exact projective_normal_solvable_eq_bot hcores R

/-- The moment-two source has either a common actual Clifford frame or the
proved central-Fitting/projective-perfect residual structure. -/
theorem moment_two_residual_or_clifford {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    ResidualStructure (G := G) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g : G, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_two_prime_cores_central_or_clifford ρ hf hd hm with hcores | hC
  · apply Or.inl
    have : Nontrivial (G ⧸ Subgroup.center G) :=
      projective_nontrivial_of_small_moment ρ hd (by rw [hm]; norm_num)
    exact residual_of_central_prime_cores hcores
  · exact Or.inr hC

/-- The form/moment-three source has the same proved residual alternative. -/
theorem moment_three_residual_or_clifford {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    ResidualStructure (G := G) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g : G, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) := by
  rcases moment_three_prime_cores_central_or_clifford ρ hf hd B hBn hB hm with hcores | hC
  · apply Or.inl
    have : Nontrivial (G ⧸ Subgroup.center G) :=
      projective_nontrivial_of_small_moment ρ (by omega) (by rw [hm]; norm_num)
    exact residual_of_central_prime_cores hcores
  · exact Or.inr hC

end
end AdditiveDichotomyRebuild.NativeCentralFittingResidual
