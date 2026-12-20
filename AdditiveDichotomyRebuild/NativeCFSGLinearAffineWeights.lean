import CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof

/-! A scalar-field affine subgroup supplies all nontrivial translation
weights for the cross-characteristic degree bound. -/
namespace AdditiveDichotomyRebuild.NativeCFSGLinearAffineWeights

open Module CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof

variable {F G K V : Type} [Field F] [Finite F] [CharP F 2] [Group G]
  [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem affine_finrank_lower (hK : (2 : K) ≠ 0)
    (u : Multiplicative F →* G) (h : Fˣ → G)
    (hconj : ∀ (r : Fˣ) (a : F),
      u (Multiplicative.ofAdd a) * h r = h r * u (Multiplicative.ofAdd ((r : F) * a)))
    (hu : u (Multiplicative.ofAdd 1) ≠ 1)
    (σ : G →* Module.End K V) (hσ : Function.Injective σ) :
    Nat.card F - 1 ≤ finrank K V := by
  classical
  let A : F → Module.End K V := fun a => σ (u (Multiplicative.ofAdd a))
  have hadd (a b : F) : A (a+b) = A a * A b := by
    change (σ.comp u) (Multiplicative.ofAdd a * Multiplicative.ofAdd b) = _
    exact (σ.comp u).map_mul _ _
  have hzero : A 0 = 1 := (σ.comp u).map_one
  have hsq (a : F) : A a * A a = 1 := by rw [← hadd, CharTwo.add_self_eq_zero, hzero]
  have hcomm (a b : F) : Commute (A a) (A b) := by
    show A a * A b = A b * A a
    rw [← hadd, ← hadd, add_comm]
  let X := LinearMap.ker (A 1 + 1)
  obtain ⟨v₁,hv₁⟩ : ∃ v, A 1 v ≠ v := by
    by_contra! hh
    exact hu (hσ ((show A 1 = 1 from LinearMap.ext hh).trans σ.map_one.symm))
  have hfix (a : F) (v : V) : A a (A a v) = v := by
    rw [← Module.End.mul_apply, hsq, Module.End.one_apply]
  have hinv : ∀ a v, v ∈ X → A a v ∈ X := by
    intro a v hv
    change (A 1 + 1) (A a v) = 0
    change (A 1 + 1) v = 0 at hv
    calc
      (A 1 + 1) (A a v) = A a ((A 1 + 1) v) := by
        simp only [LinearMap.add_apply, Module.End.one_apply, map_add]
        rw [← Module.End.mul_apply, (hcomm 1 a).eq, Module.End.mul_apply]
      _ = 0 := by rw [hv, map_zero]
  have hne : v₁ - A 1 v₁ ≠ 0 := sub_ne_zero.mpr hv₁.symm
  have hmem : v₁ - A 1 v₁ ∈ X := by
    change (A 1 + 1) (v₁ - A 1 v₁) = 0
    simp only [LinearMap.add_apply, Module.End.one_apply, map_sub, hfix]
    abel
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨v,hvX,hv₀,χ,hχ⟩ := exists_common_eigenvector A hcomm hsq X hinv hmem hne Finset.univ
  have hv (a : F) : A a v = χ a • v := hχ a (Finset.mem_univ _)
  have hχ₀ : χ 0 = 1 := smul_left_injective K hv₀ (by
    change χ 0 • v = (1 : K) • v
    rw [← hv, hzero, one_smul, Module.End.one_apply])
  have hχ₁ : χ 1 = -1 := smul_left_injective K hv₀ (by
    change χ 1 • v = (-1 : K) • v
    change A 1 v + v = 0 at hvX
    rw [← hv, neg_one_smul]
    exact eq_neg_of_add_eq_zero_left hvX)
  have hχadd (a b : F) : χ (a+b) = χ a * χ b := smul_left_injective K hv₀ (by
    change χ (a+b) • v = (χ a * χ b) • v
    rw [← hv, hadd, Module.End.mul_apply, hv, map_smul, hv, smul_smul, mul_comm])
  have hχsq (a : F) : χ a * χ a = 1 := by rw [← hχadd, CharTwo.add_self_eq_zero, hχ₀]
  let w : Fˣ → V := fun r => σ (h r) v
  have hw (r : Fˣ) : w r ≠ 0 := by
    intro hh
    have hcheck : σ (h r)⁻¹ (w r) = v := by
      rw [show w r = σ (h r) v by rfl, ← Module.End.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, Module.End.one_apply]
    exact hv₀ (by simpa only [hh,map_zero] using hcheck.symm)
  have hweight (r : Fˣ) (a : F) : A a (w r) = χ ((r : F)*a) • w r := by
    change σ (u (Multiplicative.ofAdd a)) (σ (h r) v) = _
    rw [← Module.End.mul_apply, ← map_mul, hconj, map_mul, Module.End.mul_apply]
    change σ (h r) (A ((r : F)*a) v) = _
    rw [hv, map_smul]
  have hlin := linearIndependent_of_eigen A hcomm _ (injective_mul_char hK hχadd hχsq hχ₁) w hweight hw
  have hb := natCard_le_finrank hlin
  exact (Nat.card_units F).symm ▸ hb

end AdditiveDichotomyRebuild.NativeCFSGLinearAffineWeights
