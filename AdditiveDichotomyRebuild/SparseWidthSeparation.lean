import Mathlib

/-!
# Finite counting bounds for sparse sets of widths

If the elements of a set above a threshold are separated by at least
`d > 0`, each interval of `d` consecutive integers above that threshold
contains at most one of them. This bounds `countBelow` by a finite initial
count plus a ceiling term. Bounds for affine preimages and finite unions
then give a criterion for simultaneous avoidance.
-/

namespace AdditiveDichotomyRebuild
namespace SparseWidthSeparation

/-- The first `N` natural numbers that belong to `E`; the endpoint is excluded. -/
noncomputable def «prefix» (E : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun n => n ∈ E)

/-- The counting function uses `[0,N)`, including `0` and excluding `N`. -/
noncomputable def countBelow (E : Set ℕ) (N : ℕ) : ℕ :=
  («prefix» E N).card

@[simp] theorem mem_prefix {E : Set ℕ} {N n : ℕ} :
    n ∈ «prefix» E N ↔ n < N ∧ n ∈ E := by
  classical
  simp [«prefix»]

theorem countBelow_le (E : Set ℕ) (N : ℕ) : countBelow E N ≤ N := by
  classical
  have hsub : «prefix» E N ⊆ Finset.range N := by
    intro n hn
    exact Finset.mem_range.mpr (mem_prefix.mp hn).1
  simpa [countBelow] using Finset.card_le_card hsub

/-- Ordered formulation of pairwise spacing at least `d`. -/
def SeparatedBy (d : ℕ) (s : Finset ℕ) : Prop :=
  ∀ ⦃x : ℕ⦄, x ∈ s → ∀ ⦃y : ℕ⦄, y ∈ s → x < y → x + d ≤ y

/-- Spacing by `d > 0` puts distinct elements in distinct quotient buckets. -/
theorem quotient_injective_on {s : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (hsep : SeparatedBy d s) :
    Set.InjOn (fun n : ℕ => n / d) (↑s : Set ℕ) := by
  intro x hx y hy hquot
  by_contra hne
  have hxmod := Nat.mod_lt x hd
  have hymod := Nat.mod_lt y hd
  have hxsplit := Nat.mod_add_div x d
  have hysplit := Nat.mod_add_div y d
  change x / d = y / d at hquot
  rw [hquot] at hxsplit
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hgap := hsep hx hy hxy
    omega
  · have hgap := hsep hy hx hyx
    omega

/-- The natural-number expression `(N + d - 1) / d` is a ceiling for `N / d`. -/
theorem le_mul_ceil {d : ℕ} (hd : 0 < d) (N : ℕ) :
    N ≤ d * ((N + d - 1) / d) := by
  have hsplit := Nat.mod_add_div (N + d - 1) d
  have hmod := Nat.mod_lt (N + d - 1) hd
  omega

/-- Every bucket used by `[0,N)` lies below the ceiling, including when `N=0`. -/
theorem quotient_lt_ceil {n N d : ℕ} (hd : 0 < d) (hn : n < N) :
    n / d < (N + d - 1) / d := by
  have hcap := le_mul_ceil hd N
  have hsplit := Nat.mod_add_div n d
  by_contra hnot
  have hquot : (N + d - 1) / d ≤ n / d := by omega
  have hmul := Nat.mul_le_mul_left d hquot
  omega

/-- Exact bucket-counting bound for a finite separated set in `[0,N)`. -/
theorem card_le_ceil_of_separated {s : Finset ℕ} {N d : ℕ}
    (hd : 0 < d) (hbound : ∀ n ∈ s, n < N)
    (hsep : SeparatedBy d s) :
    s.card ≤ (N + d - 1) / d := by
  classical
  have hinj := quotient_injective_on hd hsep
  have hsub : s.image (fun n => n / d) ⊆
      Finset.range ((N + d - 1) / d) := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_range.mpr (quotient_lt_ceil hd (hbound n hn))
  calc
    s.card = (s.image (fun n => n / d)).card :=
      (Finset.card_image_iff.mpr hinj).symm
    _ ≤ (Finset.range ((N + d - 1) / d)).card :=
      Finset.card_le_card hsub
    _ = (N + d - 1) / d := Finset.card_range _

/-- Separation only needs to hold after a threshold. -/
def SeparatedAfter (E : Set ℕ) (d T : ℕ) : Prop :=
  ∀ ⦃x y : ℕ⦄, x ∈ E → y ∈ E → T ≤ x → T ≤ y → x < y → x + d ≤ y

/-- An arbitrary finite «prefix» plus one point per bucket bounds the count. -/
theorem countBelow_le_prefix_add_ceil {E : Set ℕ} {d T : ℕ}
    (hd : 0 < d) (hsep : SeparatedAfter E d T) (N : ℕ) :
    countBelow E N ≤ countBelow E T + (N + d - 1) / d := by
  classical
  let early := («prefix» E N).filter (fun n => n < T)
  let late := («prefix» E N).filter (fun n => T ≤ n)
  have hearly : early.card ≤ countBelow E T := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hnprefix, hnT⟩ := Finset.mem_filter.mp hn
    exact mem_prefix.mpr ⟨hnT, (mem_prefix.mp hnprefix).2⟩
  have hlate : late.card ≤ (N + d - 1) / d := by
    apply card_le_ceil_of_separated hd
    · intro n hn
      exact (mem_prefix.mp (Finset.mem_filter.mp hn).1).1
    · intro x hx y hy hxy
      obtain ⟨hxp, hxT⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyp, hyT⟩ := Finset.mem_filter.mp hy
      exact hsep (mem_prefix.mp hxp).2 (mem_prefix.mp hyp).2 hxT hyT hxy
  have hcover : «prefix» E N ⊆ early ∪ late := by
    intro n hn
    by_cases hnT : n < T
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hn, hnT⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hn, by omega⟩))
  calc
    countBelow E N = («prefix» E N).card := rfl
    _ ≤ (early ∪ late).card := Finset.card_le_card hcover
    _ ≤ early.card + late.card := Finset.card_union_le _ _
    _ ≤ countBelow E T + (N + d - 1) / d := Nat.add_le_add hearly hlate

/-- The paper's spacing `L+1` gives the exact requested ceiling expression. -/
theorem countBelow_le_prefix_add_width_bound {E : Set ℕ} {L T : ℕ}
    (hsep : SeparatedAfter E (L + 1) T) (N : ℕ) :
    countBelow E N ≤ countBelow E T + (N + L) / (L + 1) := by
  have h := countBelow_le_prefix_add_ceil (by omega : 0 < L + 1) hsep N
  have harith : N + (L + 1) - 1 = N + L := by omega
  simpa only [harith] using h

/-- Usual natural density zero, stated using the actual real counting ratio.

No density-zero theorem is claimed merely by introducing this definition.
-/
def HasNaturalDensityZero (E : Set ℕ) : Prop :=
  Filter.Tendsto (fun N : ℕ => (countBelow E N : ℝ) / (N : ℝ))
    Filter.atTop (nhds (0 : ℝ))

/-- An injective nonnegative affine map cannot increase a truncated count. -/
theorem countBelow_affine_preimage_le (E : Set ℕ) {a : ℕ}
    (ha : 0 < a) (b N : ℕ) :
    countBelow ((fun k : ℕ => a * k + b) ⁻¹' E) N ≤
      countBelow E (a * N + b) := by
  classical
  let s := «prefix» ((fun k : ℕ => a * k + b) ⁻¹' E) N
  have hinj : Set.InjOn (fun k : ℕ => a * k + b) (↑s : Set ℕ) := by
    intro x _ y _ hxy
    change a * x + b = a * y + b at hxy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · have hmul := Nat.mul_lt_mul_of_pos_left hlt ha
      omega
    · exact heq
    · have hmul := Nat.mul_lt_mul_of_pos_left hgt ha
      omega
  have hsub : s.image (fun k => a * k + b) ⊆ «prefix» E (a * N + b) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hkN, hkE⟩ := mem_prefix.mp hk
    have hmul := Nat.mul_lt_mul_of_pos_left hkN ha
    exact mem_prefix.mpr ⟨by omega, hkE⟩
  calc
    countBelow ((fun k : ℕ => a * k + b) ⁻¹' E) N = s.card := rfl
    _ = (s.image (fun k => a * k + b)).card :=
      (Finset.card_image_iff.mpr hinj).symm
    _ ≤ («prefix» E (a * N + b)).card := Finset.card_le_card hsub
    _ = countBelow E (a * N + b) := rfl

/-- Finite unions have subadditive counting functions. -/
theorem countBelow_union_le (E F : Set ℕ) (N : ℕ) :
    countBelow (E ∪ F) N ≤ countBelow E N + countBelow F N := by
  classical
  have hprefix : «prefix» (E ∪ F) N = «prefix» E N ∪ «prefix» F N := by
    ext n
    simp only [mem_prefix, Set.mem_union, Finset.mem_union]
    tauto
  unfold countBelow
  rw [hprefix]
  exact Finset.card_union_le _ _

/-- A finite family of exceptional sets, retaining its actual membership data. -/
def finiteUnion {ι : Type*} (J : Finset ι) (E : ι → Set ℕ) : Set ℕ :=
  {n | ∃ j ∈ J, n ∈ E j}

theorem countBelow_finiteUnion_le {ι : Type*} (J : Finset ι)
    (E : ι → Set ℕ) (N : ℕ) :
    countBelow (finiteUnion J E) N ≤ ∑ j ∈ J, countBelow (E j) N := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [finiteUnion, countBelow, «prefix»]
  | @insert j J hj ih =>
    have hsets : finiteUnion (insert j J) E = E j ∪ finiteUnion J E := by
      ext n
      simp only [finiteUnion, Set.mem_setOf_eq, Set.mem_union, Finset.mem_insert]
      aesop
    rw [hsets, Finset.sum_insert hj]
    exact (countBelow_union_le (E j) (finiteUnion J E) N).trans
      (Nat.add_le_add_left ih _)

/-- Concrete finite bound on all failures of simultaneous affine avoidance. -/
theorem countBelow_finite_affine_bad_le {ι : Type*} (J : Finset ι)
    (E : ι → Set ℕ) (a b : ι → ℕ) (ha : ∀ j ∈ J, 0 < a j) (N : ℕ) :
    countBelow (finiteUnion J (fun j => (fun k => a j * k + b j) ⁻¹' E j)) N ≤
      ∑ j ∈ J, countBelow (E j) (a j * N + b j) := by
  apply (countBelow_finiteUnion_le J _ N).trans
  apply Finset.sum_le_sum
  intro j hj
  exact countBelow_affine_preimage_le (E j) (ha j hj) (b j) N

/-- Finite pigeonhole criterion for a good width beyond any prescribed `K`.

This is a proved implication from concrete counts, not a replacement of the
paper's density-zero assumptions by its desired conclusion.
-/
theorem exists_simultaneous_good_of_count_bound {ι : Type*} (J : Finset ι)
    (E : ι → Set ℕ) (a b : ι → ℕ) (ha : ∀ j ∈ J, 0 < a j)
    (K N : ℕ)
    (hsmall : K + (∑ j ∈ J, countBelow (E j) (a j * N + b j)) < N) :
    ∃ k, K ≤ k ∧ k < N ∧ ∀ j ∈ J, a j * k + b j ∉ E j := by
  classical
  let B := finiteUnion J (fun j => (fun k => a j * k + b j) ⁻¹' E j)
  by_contra hnone
  have hcover : Finset.range N ⊆ Finset.range K ∪ «prefix» B N := by
    intro k hk
    have hkN := Finset.mem_range.mp hk
    by_cases hkK : k < K
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr hkK))
    · have hkB : k ∈ B := by
        by_contra hknot
        apply hnone
        refine ⟨k, by omega, hkN, ?_⟩
        intro j hj hjbad
        exact hknot ⟨j, hj, hjbad⟩
      exact Finset.mem_union.mpr (Or.inr (mem_prefix.mpr ⟨hkN, hkB⟩))
  have hcoverCard := Finset.card_le_card hcover
  have hunionCard := Finset.card_union_le (Finset.range K) («prefix» B N)
  have hbad := countBelow_finite_affine_bad_le J E a b ha N
  have hcount : countBelow B N ≤
      ∑ j ∈ J, countBelow (E j) (a j * N + b j) := hbad
  simp only [Finset.card_range] at hcoverCard hunionCard
  change («prefix» B N).card ≤
    ∑ j ∈ J, countBelow (E j) (a j * N + b j) at hcount
  omega

end SparseWidthSeparation
end AdditiveDichotomyRebuild
