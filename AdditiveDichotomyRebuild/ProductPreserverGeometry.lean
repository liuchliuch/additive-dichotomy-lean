import AdditiveDichotomyRebuild.GateSemantics

/-! Local geometry of actual product vectors, including zero and arbitrary
scalar multiples. All flattening identities use literal finite products. -/
namespace AdditiveDichotomyRebuild.ProductPreserverGeometry
noncomputable section
open GateSemantics
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Product vectors with an arbitrary scalar, so the zero vector is included
and the zero-wire case has the correct one-dimensional interpretation. -/
def IsProductTensor {n : ℕ} (ψ : State n) : Prop :=
  ∃ (c : ℂ) (v : Fin n → UnaryState), ψ = c • tensorState v

/-- Equality of nonzero complex factor rays. -/
def SameRay {α : Type*} (u v : α → ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ v = c • u

def unaryDet (u v : UnaryState) : ℂ := u 0 * v 1 - v 0 * u 1

theorem isProductTensor_of_pure {n : ℕ} {ψ : State n}
    (h : IsPureProductState ψ) : IsProductTensor ψ := by
  obtain ⟨v,c,_,_,he⟩ := h
  exact ⟨c,v,he⟩

@[simp] theorem isProductTensor_zero (n : ℕ) : IsProductTensor (0 : State n) :=
  ⟨0, fun _ _ => 0, by simp⟩

theorem isProductTensor_tensorState {n : ℕ} (v : Fin n → UnaryState) :
    IsProductTensor (tensorState v) := ⟨1,v,by simp⟩

theorem IsProductTensor.smul {n : ℕ} {ψ : State n} (h : IsProductTensor ψ) (c : ℂ) :
    IsProductTensor (c • ψ) := by
  obtain ⟨d,v,rfl⟩ := h
  exact ⟨c*d,v,by simp [smul_smul]⟩

theorem sameRay_iff_det_eq_zero {u v : UnaryState} (hu : u ≠ 0) (hv : v ≠ 0) :
    SameRay u v ↔ unaryDet u v = 0 := by
  constructor
  · rintro ⟨c,_,rfl⟩
    simp [unaryDet, Pi.smul_apply, smul_eq_mul]
    ring
  · intro hd
    have hex : ∃ b : Bit, u b ≠ 0 := by
      by_contra h
      apply hu
      funext b
      simpa using not_exists.mp h b
    obtain ⟨b,hb⟩ := hex
    have hcross : ∀ a : Bit, v a * u b = v b * u a := by
      intro a
      fin_cases a <;> fin_cases b <;> dsimp [unaryDet] at hd ⊢
      · linear_combination -hd
      · linear_combination hd
    have hprop : v = (v b / u b) • u := by
      funext a
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hb).mpr (hcross a)
    refine ⟨v b / u b, ?_, hprop⟩
    intro hz
    apply hv
    simpa [hz] using hprop

section Partial
variable {ι : Type*} [DecidableEq ι]

/-- A partial coordinate product, used for actual one-site flattenings. -/
def partialTensor (s : Finset ι) (v : ι → UnaryState) (x : ι → Bit) : ℂ :=
  ∏ j ∈ s, v j (x j)

theorem partialTensor_factor (s : Finset ι) (v : ι → UnaryState) (x : ι → Bit)
    {i : ι} (hi : i ∈ s) :
    partialTensor s v x = v i (x i) * partialTensor (s.erase i) v x := by
  exact (Finset.mul_prod_erase s (fun j => v j (x j)) hi).symm

theorem partialTensor_update (s : Finset ι) (v : ι → UnaryState) (x : ι → Bit)
    {i : ι} (hi : i ∈ s) (b : Bit) :
    partialTensor s v (Function.update x i b) = v i b * partialTensor (s.erase i) v x := by
  rw [partialTensor_factor s v _ hi, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem partialTensor_exists_ne_zero (s : Finset ι) (v : ι → UnaryState)
    (hv : ∀ i ∈ s, v i ≠ 0) : ∃ x : ι → Bit, partialTensor s v x ≠ 0 := by
  classical
  have hex : ∀ i, ∃ b : Bit, i ∈ s → v i b ≠ 0 := by
    intro i
    by_cases hi : i ∈ s
    · have hn : ∃ b : Bit, v i b ≠ 0 := by
        by_contra h
        apply hv i hi
        funext b
        simpa using not_exists.mp h b
      obtain ⟨b,hb⟩ := hn
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose x hx using hex
  exact ⟨x,Finset.prod_ne_zero_iff.mpr hx⟩

/-- Vanishing cross-minors of two nonzero partial products forces equality
of every included local factor ray. No common nonzero coordinate is assumed. -/
theorem factor_det_zero_of_cross (s : Finset ι) (u v : ι → UnaryState)
    (hu : ∀ i ∈ s, u i ≠ 0) (hv : ∀ i ∈ s, v i ≠ 0)
    (hcross : ∀ x y, partialTensor s u x * partialTensor s v y =
      partialTensor s v x * partialTensor s u y) {i : ι} (hi : i ∈ s) :
    unaryDet (u i) (v i) = 0 := by
  obtain ⟨x,hux⟩ := partialTensor_exists_ne_zero s u hu
  obtain ⟨y,hvy⟩ := partialTensor_exists_ne_zero s v hv
  have hvx : partialTensor s v x ≠ 0 := by
    have h := mul_ne_zero hux hvy
    rw [hcross x y] at h
    exact (mul_ne_zero_iff.mp h).1
  have htu : partialTensor (s.erase i) u x ≠ 0 := by
    rw [partialTensor_factor s u x hi] at hux
    exact (mul_ne_zero_iff.mp hux).2
  have htv : partialTensor (s.erase i) v x ≠ 0 := by
    rw [partialTensor_factor s v x hi] at hvx
    exact (mul_ne_zero_iff.mp hvx).2
  have h := hcross (Function.update x i 0) (Function.update x i 1)
  rw [partialTensor_update s u x hi, partialTensor_update s v x hi,
    partialTensor_update s v x hi, partialTensor_update s u x hi] at h
  have he : unaryDet (u i) (v i) *
      (partialTensor (s.erase i) u x * partialTensor (s.erase i) v x) = 0 := by
    dsimp [unaryDet]
    linear_combination h
  exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero htu htv)

end Partial

/-- Every actual one-site flattening of a product tensor has zero minors. -/
theorem oneSite_minor {n : ℕ} {ψ : State n} (h : IsProductTensor ψ)
    (i : Fin n) (x y : Bits n) :
    ψ (Function.update x i 0) * ψ (Function.update y i 1) =
      ψ (Function.update x i 1) * ψ (Function.update y i 0) := by
  obtain ⟨c,v,rfl⟩ := h
  change (c * partialTensor Finset.univ v (Function.update x i 0)) *
      (c * partialTensor Finset.univ v (Function.update y i 1)) =
    (c * partialTensor Finset.univ v (Function.update x i 1)) *
      (c * partialTensor Finset.univ v (Function.update y i 0))
  rw [partialTensor_update _ _ _ (Finset.mem_univ i),
    partialTensor_update _ _ _ (Finset.mem_univ i),
    partialTensor_update _ _ _ (Finset.mem_univ i),
    partialTensor_update _ _ _ (Finset.mem_univ i)]
  ring

/-- If a sum remains a product and one local factor ray changes, all
remaining factors have vanishing pair determinant. -/
theorem sum_product_other_det_zero {n : ℕ} (u v : Fin n → UnaryState)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hsum : IsProductTensor (tensorState u + tensorState v))
    {i : Fin n} (hi : unaryDet (u i) (v i) ≠ 0)
    {j : Fin n} (hji : j ≠ i) : unaryDet (u j) (v j) = 0 := by
  apply factor_det_zero_of_cross (Finset.univ.erase i) u v
    (fun k _ => hu k) (fun k _ => hv k) ?_ (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
  intro x y
  have h := oneSite_minor hsum i x y
  change
    (partialTensor Finset.univ u (Function.update x i 0) +
      partialTensor Finset.univ v (Function.update x i 0)) *
    (partialTensor Finset.univ u (Function.update y i 1) +
      partialTensor Finset.univ v (Function.update y i 1)) =
    (partialTensor Finset.univ u (Function.update x i 1) +
      partialTensor Finset.univ v (Function.update x i 1)) *
    (partialTensor Finset.univ u (Function.update y i 0) +
      partialTensor Finset.univ v (Function.update y i 0)) at h
  simp only [partialTensor_update _ _ _ (Finset.mem_univ i)] at h
  have he : unaryDet (u i) (v i) *
      (partialTensor (Finset.univ.erase i) u x * partialTensor (Finset.univ.erase i) v y -
        partialTensor (Finset.univ.erase i) v x * partialTensor (Finset.univ.erase i) u y) = 0 := by
    dsimp [unaryDet]
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hi)

/-- Two product tensors whose sum is a product can differ in at most one
factor ray. This is the local rank-two obstruction in the source lemma. -/
theorem sum_product_pair_det {n : ℕ} (u v : Fin n → UnaryState)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hsum : IsProductTensor (tensorState u + tensorState v))
    (i j : Fin n) (hij : i ≠ j) :
    unaryDet (u i) (v i) = 0 ∨ unaryDet (u j) (v j) = 0 := by
  by_cases hi : unaryDet (u i) (v i) = 0
  · exact Or.inl hi
  · exact Or.inr (sum_product_other_det_zero u v hu hv hsum hi hij.symm)

end
end AdditiveDichotomyRebuild.ProductPreserverGeometry
