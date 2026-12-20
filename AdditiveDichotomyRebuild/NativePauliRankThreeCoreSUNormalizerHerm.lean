import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSUNormalizerField

/-! A binary normalizer preserves the two distinct-size natural unitary
orbits. Its field-linear part therefore preserves the Hermitian form. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.ClassicalGroups.Unitary CFSG.LieType.BorelTits

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

private def normLevel (a : ZMod 2) : Set (Fin n → K) :=
  {x | x ≠ 0 ∧ binaryHermitianNorm x = a}

private theorem normLevel_card_ne (hK : Fintype.card K = 4) (hn : 4 ≤ n) :
    Nat.card (normLevel (K := K) (n := n) 0) ≠ Nat.card (normLevel (K := K) (n := n) 1) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+1 := ⟨n-1,by omega⟩
  have hzero : (0 : Fin (k+1) → K) ∈ hermitianZero := by simp [hermitianZero]
  have h0 : normLevel (K := K) (n := k+1) 0 =
      ((hermitianZero (K := K) (n := k+1)).erase 0 : Set (Fin (k+1) → K)) := by
    ext x
    simp [normLevel,hermitianZero,and_comm]
  have h1 : normLevel (K := K) (n := k+1) 1 =
      (hermitianNonzero (K := K) (n := k+1) : Set (Fin (k+1) → K)) := by
    ext x
    simp only [normLevel,Set.mem_ofPred_eq,hermitianNonzero,Finset.mem_coe,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,h⟩
      exact h.trans_ne one_ne_zero
    · intro h
      refine ⟨fun hx => h (hx ▸ binaryHermitianNorm_zero (k+1)),?_⟩
      exact (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) _ |>.resolve_left h
  rw [h0,h1,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_coe_finset,Set.ncard_coe_finset]
  rw [Finset.card_erase_of_mem hzero]
  intro heq
  have hpos : 1 ≤ (hermitianZero (K := K) (n := k+1)).card :=
    Finset.card_pos.mpr ⟨0,hzero⟩
  have hE := congrArg (fun x : ℕ => (x : ℤ)) heq
  rw [Nat.cast_sub hpos,Nat.cast_one] at hE
  obtain ⟨hU,hV⟩ := hermitian_level_cardinalities hK k
  rw [hU,hV] at hE
  have hp : (0:ℤ) < 2^k := by positivity
  by_cases h : Even (k+1) <;> simp [h] at hE <;> omega

private theorem orbit_iff_norm (hK : Fintype.card K = 4) (hn : 4 ≤ n)
    {x y : Fin n → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∃ g : naturalSU K n, g • x = y) ↔ binaryHermitianNorm x = binaryHermitianNorm y := by
  constructor
  · rintro ⟨g,rfl⟩
    have h := herm_smul_smul (sigmaFour K) g x x
    rw [herm_binary_norm hK,herm_binary_norm hK] at h
    exact ((ZMod.castHom (m := 2) (n := 2) dvd_rfl K).injective h).symm
  · exact naturalSU_transitive_hermitian_level hK hn hx hy

/-- The normalizer must preserve each natural SU orbit since the two
nonzero orbits have different sizes. -/
theorem normalizer_binaryHermitianNorm (hK : Fintype.card K = 4) (hn : 4 ≤ n)
    (f : suNormalizer K n) (x : Fin n → K) : binaryHermitianNorm (f.val.toAdd x) = binaryHermitianNorm x := by
  by_cases hx : x = 0
  · rw [hx,map_zero]
  have hf (x : Fin n → K) (hx : x ≠ 0) : f.val.toAdd x ≠ 0 :=
    fun h => hx (f.val.toAdd.injective (h.trans f.val.toAdd.map_zero.symm))
  have hlevel (y : Fin n → K) : y ∈ normLevel (binaryHermitianNorm x) ↔
      f.val.toAdd y ∈ normLevel (binaryHermitianNorm (f.val.toAdd x)) := by
    constructor
    · rintro ⟨hy₀,hy⟩
      refine ⟨hf y hy₀, ?_⟩
      obtain ⟨g,hg⟩ := (orbit_iff_norm hK hn hx hy₀).mpr hy.symm
      obtain ⟨h,hh⟩ := exists_unitary_pull f⁻¹ g
      have he := hh (f.val.toAdd x)
      simp only [Subgroup.coe_inv,binaryAutomorphism_inv_apply,AddEquiv.symm_apply_apply,hg] at he
      have hh' := congrArg f.val.toAdd he
      simp only [AddEquiv.apply_symm_apply] at hh'
      exact ((orbit_iff_norm hK hn (hf x hx) (hf y hy₀)).mp ⟨h,hh'⟩).symm
    · rintro ⟨hy₀,hy⟩
      have hz : y ≠ 0 := fun h => hy₀ (by simp [h])
      refine ⟨hz, ?_⟩
      obtain ⟨g,hg⟩ := (orbit_iff_norm hK hn (hf x hx) hy₀).mpr hy.symm
      obtain ⟨h,hh⟩ := exists_unitary_pull f g
      exact ((orbit_iff_norm hK hn hx hz).mp ⟨h,f.val.toAdd.injective ((hh x).trans hg)⟩).symm
  let e := f.val.toAdd.toEquiv.subtypeEquiv hlevel
  have hc := Nat.card_congr e
  have hbin : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hbin (binaryHermitianNorm x) with h₀ | h₁ <;>
    rcases hbin (binaryHermitianNorm (f.val.toAdd x)) with h'₀ | h'₁
  · exact h'₀.trans h₀.symm
  · exact ((normLevel_card_ne hK hn) (h₀ ▸ h'₁ ▸ hc)).elim
  · exact ((normLevel_card_ne hK hn) (h₁ ▸ h'₀ ▸ hc.symm)).elim
  · exact h'₁.trans h₁.symm

/-- When the field component is trivial, preservation of the Hermitian
norm polarizes to exact preservation of the sesquilinear form. -/
theorem normalizer_hermitian_of_field_one (hK : Fintype.card K = 4) (hn : 4 ≤ n)
    (f : suNormalizer K n) (hf : normalizerFieldHom hK hn f = 1) (x y : Fin n → K) :
    herm (sigmaFour K) (f.val.toAdd x) (f.val.toAdd y) = herm (sigmaFour K) x y := by
  have hK' : Nat.card K = (2^1)^2 := by simp [Nat.card_eq_fintype_card,hK]
  have hσ : IsUnitaryInvolution (sigmaFour K) := isUnitaryInvolution_unitaryInvolution hK'
  have hlin := (normalizerFieldHom_eq_one_iff hK hn f).mp hf
  have hnorm (v : Fin n → K) :
      herm (sigmaFour K) (f.val.toAdd v) (f.val.toAdd v) = herm (sigmaFour K) v v := by
    rw [herm_binary_norm hK,herm_binary_norm hK,normalizer_binaryHermitianNorm hK hn]
  let b (v w : Fin n → K) := herm (sigmaFour K) (f.val.toAdd v) (f.val.toAdd w) - herm (sigmaFour K) v w
  have htrace (v w : Fin n → K) : b v w + sigmaFour K (b v w) = 0 := by
    have hs := hnorm (v+w)
    simp only [map_add,herm_add_left,herm_add_right,hnorm] at hs
    rw [herm_conj _ hσ.invol (f.val.toAdd v) (f.val.toAdd w),herm_conj _ hσ.invol v w] at hs
    unfold b
    rw [map_sub]
    linear_combination hs
  obtain ⟨c,hc⟩ := hσ.exists_ne
  have hbc : b x (c • y) = c * b x y := by
    simp only [b,hlin,herm_smul_right]
    ring
  have he := htrace x (c • y)
  rw [hbc,map_mul] at he
  have hz : (c - sigmaFour K c) * b x y = 0 := by
    linear_combination he - sigmaFour K c * htrace x y
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc.symm))

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
