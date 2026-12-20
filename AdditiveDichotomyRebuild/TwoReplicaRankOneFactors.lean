import Mathlib

/-!
# Common factors in spaces of matrices of rank at most one

If all 2 × 2 minors vanish on a real linear subspace of 3 × 3 matrices,
then its matrices admit outer product factorizations with a common
left factor or a common right factor. The same conclusion applies to
a real linear map whose values satisfy the minor equations.
-/

namespace AdditiveDichotomyRebuild.TwoReplicaRankOneFactors

noncomputable section

abbrev RealMatrix3 := Matrix (Fin 3) (Fin 3) ℝ

/-- All finite polynomial 2-by-2 minors, including redundant indices. -/
def VanishingMinors (A : RealMatrix3) : Prop :=
  ∀ i k j l, A i j * A k l = A i l * A k j

/-- A nonzero pivot gives a literal outer-product formula. -/
theorem factor_of_pivot {A : RealMatrix3} (hA : VanishingMinors A)
    {r c : Fin 3} (hp : A r c ≠ 0) :
    ∀ i j, A i j = A i c * (A r j / A r c) := by
  intro i j
  rw [← mul_div_assoc]
  apply (eq_div_iff hp).2
  exact hA i r j c

/-- Membership in the common-left constraint space fixed by a pivot. -/
def LeftConstraint (A : RealMatrix3) (r c : Fin 3) (B : RealMatrix3) : Prop :=
  ∀ i j, A r c * B i j = A i c * B r j

/-- Membership in the common-right constraint space fixed by a pivot. -/
def RightConstraint (A : RealMatrix3) (r c : Fin 3) (B : RealMatrix3) : Prop :=
  ∀ i j, A r c * B i j = B i c * A r j

/-- Polarization only uses the minors of A, B, and their actual sum. -/
theorem polarized_minor {A B : RealMatrix3}
    (hA : VanishingMinors A) (hB : VanishingMinors B)
    (hAB : VanishingMinors (A + B)) (r c i j : Fin 3) :
    A r c * B i j + B r c * A i j -
      A i c * B r j - B i c * A r j = 0 := by
  have ha := hA r i c j
  have hb := hB r i c j
  have hab := hAB r i c j
  change (A r c + B r c) * (A i j + B i j) =
    (A r j + B r j) * (A i c + B i c) at hab
  nlinarith [ha, hb, hab]

/-- The two possible failures of alignment have zero product. -/
theorem deviation_product {A B : RealMatrix3}
    (hA : VanishingMinors A) (hB : VanishingMinors B)
    (hAB : VanishingMinors (A + B)) (r c i j : Fin 3) :
    (A r c * B i c - A i c * B r c) *
      (A r c * B r j - A r j * B r c) = 0 := by
  have ha := hA r i c j
  have hb := hB r i c j
  have hm := polarized_minor hA hB hAB r c i j
  linear_combination
    -(A r c)^2 * hb + A r c * B r c * hm - (B r c)^2 * ha

/-- Two matrices whose sum also has vanishing minors share a factor. -/
theorem pair_alignment {A B : RealMatrix3}
    (hA : VanishingMinors A) (hB : VanishingMinors B)
    (hAB : VanishingMinors (A + B))
    {r c : Fin 3} (hp : A r c ≠ 0) :
    LeftConstraint A r c B ∨ RightConstraint A r c B := by
  classical
  by_cases hleft : ∀ i, A r c * B i c - A i c * B r c = 0
  · left
    intro i j
    have ha := hA r i c j
    have hm := polarized_minor hA hB hAB r c i j
    have hl := hleft i
    have hz : A r c * (A r c * B i j - A i c * B r j) = 0 := by
      linear_combination A r c * hm - B r c * ha + A r j * hl
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp)
  · push_neg at hleft
    obtain ⟨k, hk⟩ := hleft
    have hright : ∀ j, A r c * B r j - A r j * B r c = 0 := by
      intro j
      exact (mul_eq_zero.mp (deviation_product hA hB hAB r c k j)).resolve_left hk
    right
    intro i j
    have ha := hA r i c j
    have hm := polarized_minor hA hB hAB r c i j
    have hr := hright j
    have hz : A r c * (A r c * B i j - B i c * A r j) = 0 := by
      linear_combination A r c * hm - B r c * ha + A i c * hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp)

/-- Comparison with B+D prevents opposite choices within one subspace. -/
theorem uniform_alignment (S : Submodule ℝ RealMatrix3)
    (hS : ∀ B ∈ S, VanishingMinors B)
    {A : RealMatrix3} (hAS : A ∈ S) {r c : Fin 3} (hp : A r c ≠ 0) :
    (∀ B ∈ S, LeftConstraint A r c B) ∨
    (∀ B ∈ S, RightConstraint A r c B) := by
  classical
  have halign : ∀ B ∈ S, LeftConstraint A r c B ∨ RightConstraint A r c B := by
    intro B hB
    exact pair_alignment (hS A hAS) (hS B hB) (hS (A + B) (S.add_mem hAS hB)) hp
  by_cases hall : ∀ B ∈ S, LeftConstraint A r c B
  · exact Or.inl hall
  · right
    push_neg at hall
    obtain ⟨B, hB, hBL⟩ := hall
    have hBR := (halign B hB).resolve_left hBL
    intro D hD
    by_cases hDR : RightConstraint A r c D
    · exact hDR
    · have hDL := (halign D hD).resolve_right hDR
      rcases halign (B + D) (S.add_mem hB hD) with hsum | hsum
      · exfalso
        apply hBL
        intro i j
        have hs := hsum i j
        have hd := hDL i j
        change A r c * (B i j + D i j) = A i c * (B r j + D r j) at hs
        linear_combination hs - hd
      · exfalso
        apply hDR
        intro i j
        have hs := hsum i j
        have hb := hBR i j
        change A r c * (B i j + D i j) = (B i c + D i c) * A r j at hs
        linear_combination hs - hb

/-- A real linear space of 3-by-3 matrices with zero 2-by-2 minors has
one fixed left factor or one fixed right factor. Zero matrices and the
zero subspace are included. The variable factors are explicitly selected
from pivot rows or columns, so no factorization/classification oracle is
an input. -/
theorem common_factor (S : Submodule ℝ RealMatrix3)
    (hS : ∀ A ∈ S, VanishingMinors A) :
    (∃ u : Fin 3 → ℝ, ∀ A ∈ S, ∃ v : Fin 3 → ℝ,
      ∀ i j, A i j = u i * v j) ∨
    (∃ v : Fin 3 → ℝ, ∀ A ∈ S, ∃ u : Fin 3 → ℝ,
      ∀ i j, A i j = u i * v j) := by
  classical
  by_cases hzero : ∀ A ∈ S, A = 0
  · left
    refine ⟨fun _ => 0, ?_⟩
    intro A hA
    refine ⟨fun _ => 0, ?_⟩
    intro i j
    simp [hzero A hA]
  · push_neg at hzero
    obtain ⟨A, hAS, hA0⟩ := hzero
    have hex : ∃ r c, A r c ≠ 0 := by
      by_contra h
      push_neg at h
      apply hA0
      ext i j
      exact h i j
    obtain ⟨r, c, hp⟩ := hex
    rcases uniform_alignment S hS hAS hp with hleft | hright
    · left
      refine ⟨fun i => A i c, ?_⟩
      intro B hB
      refine ⟨fun j => B r j / A r c, ?_⟩
      intro i j
      rw [← mul_div_assoc]
      apply (eq_div_iff hp).2
      simpa only [mul_comm] using hleft B hB i j
    · right
      refine ⟨fun j => A r j, ?_⟩
      intro B hB
      refine ⟨fun i => B i c / A r c, ?_⟩
      intro i j
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hp).2
      simpa only [mul_comm] using hright B hB i j

/-- Apply the result directly to the coefficient map C(P) of a real
vector space, without asking the caller to construct its image subspace. -/
theorem common_factor_of_linearMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : V →ₗ[ℝ] RealMatrix3) (hC : ∀ P, VanishingMinors (C P)) :
    (∃ u : Fin 3 → ℝ, ∀ P, ∃ v : Fin 3 → ℝ,
      ∀ i j, C P i j = u i * v j) ∨
    (∃ v : Fin 3 → ℝ, ∀ P, ∃ u : Fin 3 → ℝ,
      ∀ i j, C P i j = u i * v j) := by
  have hrange : ∀ A ∈ C.range, VanishingMinors A := by
    rintro A ⟨P, rfl⟩
    exact hC P
  rcases common_factor C.range hrange with ⟨u, hu⟩ | ⟨v, hv⟩
  · exact Or.inl ⟨u, fun P => hu (C P) ⟨P, rfl⟩⟩
  · exact Or.inr ⟨v, fun P => hv (C P) ⟨P, rfl⟩⟩

end

end AdditiveDichotomyRebuild.TwoReplicaRankOneFactors
