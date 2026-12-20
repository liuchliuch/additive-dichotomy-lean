import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalModerateField
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalExtendedDegree

/-! The second geometric weight chart closes the ordinary case over
the eight-element field. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis CFSG.Blueprint

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Both even orthogonal signs over the eight-element field are
excluded from the arbitrary-degree ordinary fourth moment. -/
theorem no_field_eight_even_orthogonal_socle_of_ordinary_moment
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a : ℕ} {split : Bool}
    (ha : 5 ≤ a) (hd : 10 ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 3)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) : False := by
  let d := Fintype.card ι
  have hd₀ : 10 ≤ d := hd
  have hD := degree_lower_even_orthogonal_two_patches_of_actual_socle ρ hρ A
    (fun _ _ => by decide) hModel
  change 63*(8:ℕ)^(2*a-5) ≤ d at hD
  have hM := (even_orthogonal_scaled_plane_moment_bounds ρ hρ A ha (by decide) (by omega) hModel
    (Or.inl hm)).2 hm
  change 4*(d^2-1) ≤ 30*(8:ℕ)^(4*a-7) at hM
  have hl : 63*(8:ℕ)^(2*a-3) ≤ 64*d := by
    calc
      _ = 64*(63*(8:ℕ)^(2*a-5)) := by
        rw [show 2*a-3=2*a-5+2 by omega,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  have hl₂ : 3969*(8:ℕ)^(4*a-6) ≤ 4096*d^2 := by
    calc
      _ = (63*(8:ℕ)^(2*a-3))*(63*8^(2*a-3)) := by
        rw [show 4*a-6=(2*a-3)+(2*a-3) by omega,pow_add]; ring
      _ ≤ (64*d)*(64*d) := Nat.mul_le_mul hl hl
      _ = _ := by ring
  have hDS : 100 ≤ d^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hd₀ hd₀
  have hsquare : 49*d^2 ≤ 50*(d^2-1) := by omega
  have hBig : 6223392*(8:ℕ)^(4*a-7) ≤ 6144000*8^(4*a-7) := calc
    _ = 196*(3969*(8:ℕ)^(4*a-6)) := by
      rw [show 4*a-6=4*a-7+1 by omega,pow_succ]; ring
    _ ≤ 196*(4096*d^2) := Nat.mul_le_mul_left _ hl₂
    _ = 16384*(49*d^2) := by ring
    _ ≤ 16384*(50*(d^2-1)) := Nat.mul_le_mul_left _ hsquare
    _ = 204800*(4*(d^2-1)) := by ring
    _ ≤ 204800*(30*(8:ℕ)^(4*a-7)) := Nat.mul_le_mul_left _ hM
    _ = _ := by ring
  exact (by decide : ¬ 6223392 ≤ 6144000)
    (Nat.le_of_mul_le_mul_right hBig (by positivity))

/-- At an explicit degree cutoff the remaining even orthogonal families
have rank at least five and a small field. The ordinary branch has
only the two smallest fields left. -/
theorem even_orthogonal_socle_remaining_parameters_of_fourthMoment
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f : ℕ} {split : Bool}
    (hd : max 10 (evenOrthogonalBoundedRankCutoff 4) ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    5 ≤ a ∧ (f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) ∧
      (FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 → f = 1 ∨ f = 2) := by
  obtain ⟨ha,hf⟩ := even_orthogonal_socle_small_field_of_fourthMoment ρ hρ A hd hModel hm
  have hd₀ : 10 ≤ Fintype.card ι := (max_le_iff.mp hd).1
  refine ⟨ha,hf,fun h₂ => ?_⟩
  rcases hf with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (no_field_eight_even_orthogonal_socle_of_ordinary_moment ρ hρ A ha hd₀ hModel h₂).elim
  · exact (no_moderate_field_even_orthogonal_socle_of_ordinary_moment
      ρ hρ A ha (by decide) hd₀ hModel h₂).elim

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
