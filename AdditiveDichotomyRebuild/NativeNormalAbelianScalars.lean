import AdditiveDichotomyRebuild.NativeNormalCharacterBlocks
import AdditiveDichotomyRebuild.NativeAbelianDiagonalization
import Mathlib.GroupTheory.Subgroup.Center

/-! Normal abelian subgroups of the actual finite unitary moment-two and
form/moment-three representations act by a single scalar character.
Simultaneous eigencoordinates, the character blocks and their permutation
are all constructed internally. -/
namespace AdditiveDichotomyRebuild.NativeNormalAbelianScalars
open NativeAbelianDiagonalization NativeNormalCharacterBlocks
open NativeDesignPrimitivity NativeDesignTensorIndecomposability
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Actual finite moment two forces every actual normal abelian subgroup
to act by one scalar character, in the original coordinates. -/
theorem moment_two_normal_abelian_scalar
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : Subgroup G) [A.Normal] (hA : ∀ a b : A, a*b=b*a) :
    ∃ χ : A →* ℂ, ∀ a : A, (ρ a.val).val = χ a • (1 : Matrix ι ι ℂ) := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨W,hW⟩ := abelian_subgroup_simultaneous_diagonalization ρ A hA
  let μ := unitaryConjugate ρ W
  have hD : ∀ a : A, ∀ i j : ι, i ≠ j → (μ a.val).val i j = 0 := hW
  have hp : ¬ HasBlockSystem (fun g => (μ g).val) (jointLabel μ A) :=
    moment_two_primitive ρ hd hm W (jointLabel μ A)
  obtain ⟨χ,hχ⟩ := scalar_of_no_character_blocks μ A hD hp
  refine ⟨χ,?_⟩
  intro a
  exact scalar_of_unitary_conjugate W (ρ a.val).val (χ a) (hχ a)

/-- The form/moment-three branch has the same scalar conclusion. The
actual nonzero preserved tensor form is the only extra moment input. -/
theorem moment_three_normal_abelian_scalar
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : Subgroup G) [A.Normal] (hA : ∀ a b : A, a*b=b*a) :
    ∃ χ : A →* ℂ, ∀ a : A, (ρ a.val).val = χ a • (1 : Matrix ι ι ℂ) := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨W,hW⟩ := abelian_subgroup_simultaneous_diagonalization ρ A hA
  let μ := unitaryConjugate ρ W
  have hD : ∀ a : A, ∀ i j : ι, i ≠ j → (μ a.val).val i j = 0 := hW
  have hp : ¬ HasBlockSystem (fun g => (μ g).val) (jointLabel μ A) :=
    moment_three_primitive ρ hd B hBn hB hm W (jointLabel μ A)
  obtain ⟨χ,hχ⟩ := scalar_of_no_character_blocks μ A hD hp
  refine ⟨χ,?_⟩
  intro a
  exact scalar_of_unitary_conjugate W (ρ a.val).val (χ a) (hχ a)

/-- Scalar action of a normal subgroup becomes actual centrality whenever
the represented finite group is faithful. -/
theorem le_center_of_scalar_character
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hfaithful : Function.Injective ρ)
    (A : Subgroup G) (χ : A →* ℂ)
    (hχ : ∀ a : A, (ρ a.val).val = χ a • (1 : Matrix ι ι ℂ)) :
    A ≤ Subgroup.center G := by
  intro a ha
  rw [Subgroup.mem_center_iff]
  intro g
  apply hfaithful
  apply Subtype.ext
  simp only [map_mul]
  change (ρ g).val * (ρ a).val = (ρ a).val * (ρ g).val
  rw [hχ ⟨a,ha⟩]
  simp [mul_smul_comm,smul_mul_assoc]

theorem moment_two_normal_abelian_central
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hfaithful : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : Subgroup G) [A.Normal] (hA : ∀ a b : A, a*b=b*a) :
    A ≤ Subgroup.center G := by
  obtain ⟨χ,hχ⟩ := moment_two_normal_abelian_scalar ρ hd hm A hA
  exact le_center_of_scalar_character ρ hfaithful A χ hχ

theorem moment_three_normal_abelian_central
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hfaithful : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : Subgroup G) [A.Normal] (hA : ∀ a b : A, a*b=b*a) :
    A ≤ Subgroup.center G := by
  obtain ⟨χ,hχ⟩ := moment_three_normal_abelian_scalar ρ hd B hBn hB hm A hA
  exact le_center_of_scalar_character ρ hfaithful A χ hχ

end
end AdditiveDichotomyRebuild.NativeNormalAbelianScalars
