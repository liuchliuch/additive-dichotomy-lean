import AdditiveDichotomyRebuild.NativeBinaryGLCocycle

/-! Vanishing at the double hyperbolic exchange for a cocycle normalized on the Levi. -/
namespace AdditiveDichotomyRebuild.NativeBinaryGLCocycle

open Matrix

noncomputable section

abbrev HyperbolicSpace (d : ℕ) := BinarySpace d × BinarySpace d
abbrev HyperbolicLinear (d : ℕ) := HyperbolicSpace d ≃ₗ[ZMod 2] HyperbolicSpace d

def levi (d : ℕ) : BinaryGL d →* HyperbolicLinear d where
  toFun g := (natural d g).prodCongr (dual d g)
  map_one' := by
    apply LinearEquiv.ext
    intro v
    simp only [map_one, LinearEquiv.prodCongr_apply]
    exact Prod.ext rfl rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro v
    simp only [map_mul, LinearEquiv.prodCongr_apply, LinearEquiv.mul_apply]

@[simp] theorem levi_apply {d : ℕ} (g : BinaryGL d) (v : HyperbolicSpace d) :
    levi d g v = (natural d g v.1, dual d g v.2) := rfl

private def swapVector {d : ℕ} (s : Finset (Fin d)) (v : HyperbolicSpace d) :
    HyperbolicSpace d :=
  (fun i => if i ∈ s then v.2 i else v.1 i, fun i => if i ∈ s then v.1 i else v.2 i)

def swapOn {d : ℕ} (s : Finset (Fin d)) : HyperbolicLinear d where
  toFun := swapVector s
  invFun := swapVector s
  left_inv := by
    intro v
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ s <;> simp [swapVector, hi]
  right_inv := by
    intro v
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ s <;> simp [swapVector, hi]
  map_add' := by
    intro v w
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ s <;> simp [swapVector, hi]
  map_smul' := by
    intro k v
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ s <;> simp [swapVector, hi]

@[simp] theorem swapOn_fst {d : ℕ} (s : Finset (Fin d)) (v : HyperbolicSpace d) (i : Fin d) :
    (swapOn s v).1 i = if i ∈ s then v.2 i else v.1 i := rfl

@[simp] theorem swapOn_snd {d : ℕ} (s : Finset (Fin d)) (v : HyperbolicSpace d) (i : Fin d) :
    (swapOn s v).2 i = if i ∈ s then v.1 i else v.2 i := rfl

@[simp] theorem swapOn_square {d : ℕ} (s : Finset (Fin d)) :
    swapOn s * swapOn s = 1 :=
  LinearEquiv.ext fun v => (swapOn s).left_inv v

theorem swapOn_preserves_pairing {d : ℕ} (s : Finset (Fin d)) (v : HyperbolicSpace d) :
    dotProduct (swapOn s v).1 (swapOn s v).2 = dotProduct v.1 v.2 := by
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [hi, mul_comm]

/-- The exchange of the two indicated coordinate pairs. -/
abbrev doubleSwap {d : ℕ} (a b : Fin d) : HyperbolicLinear d := swapOn {a,b}

theorem inverseTranspose_elementary {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    inverseTranspose d (elementary i j hij) = elementary j i hij.symm := by
  apply Units.ext
  rw [inverseTranspose_matrix]
  change (Matrix.transvection i j (-(1 : ZMod 2))).transpose =
    Matrix.transvection j i (1 : ZMod 2)
  rw [show (-(1 : ZMod 2)) = 1 by decide]
  simp [Matrix.transvection, Matrix.transpose_single]

theorem levi_elementary_apply {d : ℕ} (i j : Fin d) (hij : i ≠ j) (v : HyperbolicSpace d) :
    levi d (elementary i j hij) v =
      (v.1 + Pi.single i (v.1 j), v.2 + Pi.single j (v.2 i)) := by
  rw [levi_apply, elementary_apply]
  change (v.1 + Pi.single i (v.1 j), natural d (inverseTranspose d (elementary i j hij)) v.2) = _
  rw [inverseTranspose_elementary, elementary_apply]

/-- Exchanges within one block transpose the elementary label. Exchanges in
the complementary block commute with it. -/
theorem levi_elementary_mul_swapOn {d : ℕ} (s : Finset (Fin d)) {i j : Fin d} (hij : i ≠ j)
    (hblock : i ∈ s ↔ j ∈ s) :
    levi d (elementary i j hij) * swapOn s =
      swapOn s * levi d (if i ∈ s then elementary j i hij.symm else elementary i j hij) := by
  apply LinearEquiv.ext
  intro v
  by_cases hi : i ∈ s
  · have hj := hblock.mp hi
    simp only [hi, ite_true, LinearEquiv.mul_apply, levi_elementary_apply]
    apply Prod.ext <;> funext k
    all_goals
      by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hk : k ∈ s <;>
        simp_all [Pi.add_apply]
  · have hj : j ∉ s := fun hj => hi (hblock.mpr hj)
    simp only [hi, ite_false, LinearEquiv.mul_apply, levi_elementary_apply]
    apply Prod.ext <;> funext k
    all_goals
      by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hk : k ∈ s <;>
        simp_all [Pi.add_apply]

/-- Each coordinate must have a distinct partner in its block. The elementary
matrices internal to the two blocks then have zero common fixed space. -/
theorem block_levi_fixed_eq_zero {d : ℕ} (s : Finset (Fin d))
    (hpartner : ∀ j : Fin d, ∃ i : Fin d, i ≠ j ∧ (i ∈ s ↔ j ∈ s))
    (v : HyperbolicSpace d)
    (hv : ∀ (i j : Fin d) (hij : i ≠ j), (i ∈ s ↔ j ∈ s) →
      levi d (elementary i j hij) v = v) :
    v = 0 := by
  apply Prod.ext <;> funext j <;> obtain ⟨i,hij,hblock⟩ := hpartner j
  · have h := congrArg (fun z : HyperbolicSpace d => z.1 i) (hv i j hij hblock)
    rw [levi_elementary_apply] at h
    exact add_left_cancel (show v.1 i + v.1 j = v.1 i + 0 by simpa using h)
  · have h := congrArg (fun z : HyperbolicSpace d => z.2 i) (hv j i hij.symm hblock.symm)
    rw [levi_elementary_apply] at h
    exact add_left_cancel (show v.2 i + v.2 j = v.2 i + 0 by simpa using h)

private theorem doubleSwap_partner {d : ℕ} (hd : 4 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ∀ j : Fin d, ∃ i : Fin d, i ≠ j ∧
      (i ∈ ({a,b} : Finset (Fin d)) ↔ j ∈ ({a,b} : Finset (Fin d))) := by
  intro j
  by_cases ha : j = a
  · subst j
    exact ⟨b, hab.symm, by simp⟩
  by_cases hb : j = b
  · subst j
    exact ⟨a, hab, by simp⟩
  have hcard : ({a,b,j} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
    have h : ({a,b,j} : Finset (Fin d)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
    simpa using show ({a,b,j} : Finset (Fin d)).card < d by omega
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  exact ⟨i, hi.2.2, by simp [hi.1,hi.2.1,ha,hb]⟩

variable {d : ℕ} {H : Subgroup (HyperbolicLinear d)}

/-- A cocycle normalized on the Levi vanishes at the double exchange. -/
theorem cocycle_doubleSwap_eq_zero (hd : 4 ≤ d) {a b : Fin d} (hab : a ≠ b)
    (hLevi : ∀ g, levi d g ∈ H) (hSwap : doubleSwap a b ∈ H)
    (c : H → HyperbolicSpace d)
    (hc : ∀ x y, c (x * y) = c x + (x : HyperbolicLinear d) (c y))
    (hzero : ∀ g, c ⟨levi d g, hLevi g⟩ = 0) :
    c ⟨doubleSwap a b, hSwap⟩ = 0 := by
  let w : H := ⟨doubleSwap a b, hSwap⟩
  change c w = 0
  apply block_levi_fixed_eq_zero {a,b} (doubleSwap_partner hd hab)
  intro i j hij hblock
  let g := elementary i j hij
  let g' := if i ∈ ({a,b} : Finset (Fin d)) then elementary j i hij.symm else g
  let x : H := ⟨levi d g, hLevi g⟩
  let x' : H := ⟨levi d g', hLevi g'⟩
  have he : x * w = w * x' := Subtype.ext (levi_elementary_mul_swapOn {a,b} hij hblock)
  have hl := hc x w
  have hr := hc w x'
  have hx : c x = 0 := hzero g
  have hx' : c x' = 0 := hzero g'
  rw [he, hx, zero_add] at hl
  rw [hx', map_zero, add_zero] at hr
  exact hl.symm.trans hr

end
end AdditiveDichotomyRebuild.NativeBinaryGLCocycle
