import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonal
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalWeights
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUCover
import CFSG.ClassicalGroups.Orthogonal.RootInvolutionModels
import CFSG.ClassicalGroups.Orthogonal.Models
import CFSG.LocalAnalysis.ComponentInitial.SymplecticOrthogonalCoverOddKernel

/-! The natural models give enough distinct point-radical weights to
exclude both signs of even orthogonal socle in dyadic complex degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis
open NativeFiniteFourthMomentEvenOrthogonalWeights
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open QuadraticMap Module

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem actual_even_orthogonal_level_patch_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (hOdd : Odd (Nat.card (socleLiftProjection A).ker))
    {K V : Type} [Field K] [Finite K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate)
    {P P₁ P₂ : HypPair Q} (h₁ : P.Orth P₁) (h₂ : P.Orth P₂) (h₁₂ : P₁.Orth P₂)
    (e : A.simpleSubgroup ≃* Gom Q) :
    (Nat.card K-1) * Nat.card K^(finrank K V-4) ≤ Fintype.card ι := by
  let π := e.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := e.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker = (socleLiftProjection A).ker := by
    ext x
    exact e.map_eq_one_iff
  have hCent : π.ker ≤ Subgroup.center (socleLift A) := by
    rw [hker]
    exact socleLiftProjection_ker_central A
  have hC : Nat.Coprime 2 (Nat.card π.ker) := by
    rw [hker]
    exact Nat.coprime_two_left.mpr hOdd
  let σ := (MultiplicityBellForms.representation ρ).comp (socleLift A).subtype
  have hσ : Function.Injective σ := by
    intro x y h
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective h
  have h1e : P₁.e ∈ P.perp := HypPair.mem_perp.mpr ⟨h₁.ee,h₁.fe⟩
  have h1f : P₁.f ∈ P.perp := HypPair.mem_perp.mpr ⟨h₁.ef,h₁.ff⟩
  have h2e : P₂.e ∈ P.perp := HypPair.mem_perp.mpr ⟨h₂.ee,h₂.fe⟩
  have h2f : P₂.f ∈ P.perp := HypPair.mem_perp.mpr ⟨h₂.ef,h₂.ff⟩
  have h := degree_ge_even_orthogonal_level_patch hQ P
    (h₁₂.restrict h1e h1f h2e h2f) π hπ hCent hC σ hσ
  rwa [Module.finrank_fintype_fun_eq_card] at h

/-- The actual complex degree has a point-radical lower bound. The one
binary rank-four split boundary is handled separately by order. -/
theorem degree_lower_even_orthogonal_of_actual_socle
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f : ℕ} {split : Bool}
    (hOff : split = true → a = 4 → f ≠ 1)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    (2^f-1) * (2^f)^(2*a-4) ≤ Fintype.card ι := by
  have ⟨hf,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact hModel.admissible.2
  letI : Group.IsPerfect (socleLift A) := socleLift_perfect A
  have hTag : (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .PSp ∨
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .POmegaPlus ∨
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .POmegaMinus := by
    cases split <;> simp
  have hBoundary :
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus,a,f) ∉
        [(.PSp,3,1),(.POmegaPlus,4,1)] := by
    cases split
    · simp
    · have h : ¬ (a = 4 ∧ f = 1) := fun h => hOff rfl h.1 h.2
      simpa using h
  have hOdd := even_symplectic_orthogonal_perfect_central_kernel_odd_off_two_boundaries
    (socleLiftProjection A) (socleLiftProjection_surjective A) (socleLiftProjection_ker_central A)
    hTag (hModel.statedClassicalModel_of_ne_zero (by omega)) hBoundary
  cases split
  · obtain ⟨F,_,_,_,b,c,hF,_,hIrr,⟨e⟩⟩ :=
      exists_mulEquiv_elementaryGroup_of_lieModel_POmegaMinus hModel
    let P (i : Fin (a-1)) := minusPair F b c i
    have hP (i j : Fin (a-1)) (hij : i.val ≠ j.val) : (P i).Orth (P j) :=
      minusPair_orth (fun h => hij (congrArg Fin.val h))
    have h := actual_even_orthogonal_level_patch_degree ρ hρ A hOdd
      (nondegenerate_polarBilin_quadMinus_of_finite a F hIrr)
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2)) e
    rwa [hF,CFSG.GroupTheory.WeirSylow.finrank_quadMinus_space (by omega : 1 ≤ a)] at h
  · obtain ⟨F,_,_,_,hF,_,⟨e⟩⟩ :=
      OrthogonalSplit.exists_mulEquiv_elementaryGroup_of_lieModel hModel
    let P (i : Fin a) := plusPair F i
    have hP (i j : Fin a) (hij : i.val ≠ j.val) : (P i).Orth (P j) :=
      plusPair_orth (fun h => hij (congrArg Fin.val h))
    have h := actual_even_orthogonal_level_patch_degree ρ hρ A hOdd
      (nondegenerate_polarBilin_quadPlus a F)
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2)) e
    rwa [hF,Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_fin,← two_mul] at h

/-- Both actual complex fourth-moment branches exclude even split and
nonsplit orthogonal socles uniformly in field and rank. -/
theorem no_even_orthogonal_socle_of_dyadic_moment
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f j : ℕ} {split : Bool}
    (hj : 8 ≤ j) (hd : Fintype.card ι = 2^j)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    False := by
  have ⟨hf,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact hModel.admissible.2
  have hcap := even_orthogonal_capacity_of_dyadic_moment ρ A (by omega) hd hModel hm
  have hcap' : j ≤ f*a+1 := hcap.trans (Nat.add_le_add_right (show
      evenOrthogonalPeriodCapacity split a f ≤ f*a by
    cases split
    · exact le_rfl
    · exact Nat.mul_le_mul_left f (Nat.sub_le _ _)) 1)
  have hOff : split = true → a = 4 → f ≠ 1 := by
    intro _ hae hfe
    rw [hae,hfe] at hcap'
    omega
  have hlo := degree_lower_even_orthogonal_of_actual_socle ρ hρ A hOff hModel
  rw [hd,← pow_mul] at hlo
  by_cases hF : f = 1
  · subst f
    norm_num at hcap' hlo
    have hExp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hlo
    omega
  · have hCoef : 2 < (2 : ℕ)^f-1 := by
      have h : (2 : ℕ)^2 ≤ 2^f := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hExp : f*a ≤ f*(2*a-4) := Nat.mul_le_mul_left f (by omega)
    have hi : (2 : ℕ)^j ≤ 2^(f*a+1) := Nat.pow_le_pow_right (by decide) hcap'
    have hBad : (2 : ℕ)^(f*a+1) < (2^f-1) * 2^(f*(2*a-4)) := calc
      _ = 2*(2:ℕ)^(f*a) := by rw [pow_succ,mul_comm]
      _ ≤ 2*(2:ℕ)^(f*(2*a-4)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hExp)
      _ < _ := Nat.mul_lt_mul_of_pos_right hCoef (by positivity)
    exact (not_lt_of_ge (hlo.trans hi)) hBad

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
