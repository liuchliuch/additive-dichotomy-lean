import Mathlib

/-! The sum-zero natural module and the supported roots of the actual
physical transpositions in characteristic two. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open scoped BigOperators
noncomputable section

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

def wireSum : (I → F) →ₗ[F] F where
  toFun x := ∑ i, x i
  map_add' x y := Finset.sum_add_distrib
  map_smul' a x := by
    change (∑ i, a * x i) = a * (∑ i, x i)
    rw [Finset.mul_sum]

/-- The literal sum-zero subspace supported on the wires in `S`. -/
def supportedSumZero (S : Finset I) : Submodule F (I → F) where
  carrier := {x | wireSum x = 0 ∧ ∀ i ∉ S, x i = 0}
  zero_mem' := ⟨map_zero _, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hxS⟩ ⟨hy,hyS⟩
    exact ⟨by rw [map_add, hx, hy, zero_add],
      fun i hi => by change x i + y i = 0; rw [hxS i hi, hyS i hi, zero_add]⟩
  smul_mem' := by
    rintro a x ⟨hx,hxS⟩
    exact ⟨by rw [map_smul, hx, smul_zero],
      fun i hi => by change a * x i = 0; rw [hxS i hi, mul_zero]⟩

omit [DecidableEq I] in
theorem mem_supportedSumZero {S : Finset I} {x : I → F} :
    x ∈ supportedSumZero S ↔ (∑ i, x i) = 0 ∧ ∀ i ∉ S, x i = 0 := Iff.rfl

def wireRoot (i j : I) : I → F := Pi.single i 1 + Pi.single j 1

variable [CharP F 2]

theorem root_mem_supportedSumZero {S : Finset I} {i j : I} (hi : i ∈ S) (hj : j ∈ S) :
    wireRoot i j ∈ supportedSumZero (F := F) S := by
  rw [mem_supportedSumZero]
  refine ⟨?_, ?_⟩
  · simp only [wireRoot, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, CharTwo.add_self_eq_zero]
  · intro a ha
    have hai : a ≠ i := fun h => ha (h.symm ▸ hi)
    have haj : a ≠ j := fun h => ha (h.symm ▸ hj)
    simp [wireRoot, hai, haj]

omit [Fintype I] in
/-- The swap acts on the natural labels by the root transvection. -/
theorem wireSwap_root_formula {i j : I} (hij : i ≠ j) (x : I → F) :
    (fun l => x (Equiv.swap i j l)) = x + (x i + x j) • wireRoot i j := by
  funext l
  rcases eq_or_ne l i with rfl | hli
  · simp [Equiv.swap_apply_left, wireRoot, hij, CharTwo.add_cancel_left]
  rcases eq_or_ne l j with rfl | hlj
  · simp [Equiv.swap_apply_right, wireRoot, hij.symm,
      add_left_comm (x l) (x i) (x l), CharTwo.add_self_eq_zero]
  · simp [Equiv.swap_apply_of_ne_of_ne hli hlj, wireRoot, hli, hlj]

/-- The roots of the internal transpositions through one wire span the
entire supported sum-zero subspace. -/
theorem supportedSumZero_eq_span_wireRoots (S : Finset I) {i : I} (hi : i ∈ S) :
    supportedSumZero (F := F) S =
      Submodule.span F {v | ∃ j ∈ S.erase i, wireRoot i j = v} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hsum,hout⟩ := mem_supportedSumZero.mp hx
    have hS : (∑ j ∈ S, x j) = 0 := by
      simpa only [Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => hout j hj)] using hsum
    have hiSum : (∑ j ∈ S.erase i, x j) = x i := by
      have h := (Finset.sum_erase_add S x hi).trans hS
      simpa only [CharTwo.neg_eq] using (eq_neg_of_add_eq_zero_left h)
    have hexpand : (∑ j ∈ S.erase i, x j • wireRoot i j) = x := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hli : l = i
      · subst l
        rw [← hiSum]
        apply Finset.sum_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        simp [wireRoot, hji.symm]
      · have hterm (j : I) : x j * wireRoot i j l = if j = l then x l else 0 := by
          rcases eq_or_ne j l with rfl | hj
          · simp [wireRoot, hli]
          · simp [wireRoot, hli, hj, Ne.symm hj]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        by_cases hl : l ∈ S
        · simp [hli,hl]
        · simp [hl, hout l hl]
    rw [← hexpand]
    exact Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact root_mem_supportedSumZero hi (Finset.mem_of_mem_erase hj)

theorem supportedSumZero_finrank (S : Finset I) {i : I} (hi : i ∈ S) :
    Module.finrank F (supportedSumZero (F := F) S) = S.card - 1 := by
  let v : ↥(S.erase i) → I → F := fun j => wireRoot i j.val
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun hc j.val
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h
    have hj : j.val ≠ i := (Finset.mem_erase.mp j.property).1
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at h
    · simpa [v, wireRoot, hj] using h
    · intro k _ hkj
      have hne : j.val ≠ k.val := fun he => hkj (Subtype.ext he.symm)
      simp [v, wireRoot, hj, hne]
  have hrange : Set.range v = {x | ∃ j ∈ S.erase i, wireRoot i j = x} := by
    ext x
    exact ⟨fun ⟨j,hj⟩ => ⟨j.val,j.property,hj⟩,
      fun ⟨j,hj,he⟩ => ⟨⟨j,hj⟩,he⟩⟩
  rw [supportedSumZero_eq_span_wireRoots S hi, ← hrange, finrank_span_eq_card hli,
    Fintype.card_coe, Finset.card_erase_of_mem hi]

omit [Fintype I] in
/-- A nontrivial action of an internal transposition on a stable subspace
forces its root into that subspace. -/
theorem wireRoot_mem_of_swap_stable {i j : I} (hij : i ≠ j) (U : Submodule F (I → F))
    {x : I → F} (hx : x ∈ U) (hswap : (fun l => x (Equiv.swap i j l)) ∈ U)
    (hmove : x i + x j ≠ 0) : wireRoot i j ∈ U := by
  rw [wireSwap_root_formula hij] at hswap
  have hc := U.sub_mem hswap hx
  rw [add_sub_cancel_left] at hc
  exact inv_smul_smul₀ hmove (wireRoot i j : I → F) ▸ U.smul_mem (x i + x j)⁻¹ hc

/-- It suffices to put the roots of the swaps through a single wire
in an invariant subspace of the expected rank. -/
theorem eq_supportedSumZero_of_internal_roots (S : Finset I) {i : I} (hi : i ∈ S)
    (U : Submodule F (I → F)) (hdim : Module.finrank F U = S.card - 1)
    (hroots : ∀ j ∈ S.erase i, wireRoot i j ∈ U) : U = supportedSumZero S := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [supportedSumZero_eq_span_wireRoots S hi]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact hroots j hj
  · rw [hdim, supportedSumZero_finrank S hi]

omit [DecidableEq I] in
/-- The all-ones direction has norm one for the standard Hermitian form
at odd width. -/
theorem wireSum_ones_of_odd (hI : Odd (Fintype.card I)) :
    wireSum (F := F) (fun _ : I => 1) = 1 := by
  have hcast : (Fintype.card I : F) = 1 :=
    natCast_eq_one_of_odd_of_two_eq_zero hI CharTwo.two_eq_zero
  simpa [wireSum] using hcast

theorem hermitian_sumZero_nondegenerate (σ : F ≃+* F) (hI : Odd (Fintype.card I))
    (x : I → F) (hx : wireSum x = 0)
    (h : ∀ y : I → F, wireSum y = 0 → ∑ j, x j * σ (y j) = 0) : x = 0 := by
  funext i
  have heq (j : I) : x j = x i := by
    have hr : wireSum (wireRoot j i : I → F) = 0 :=
      (mem_supportedSumZero.mp (root_mem_supportedSumZero (S := Finset.univ)
        (Finset.mem_univ j) (Finset.mem_univ i))).1
    have hz := h _ hr
    simp only [wireRoot, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib] at hz
    have hsingle (l : I) : (∑ j, x j * σ ((Pi.single l 1 : I → F) j)) = x l := by
      simp [Pi.single_apply, apply_ite, Finset.sum_ite_eq']
    rw [hsingle, hsingle] at hz
    simpa only [CharTwo.neg_eq] using (eq_neg_of_add_eq_zero_left hz)
  have hc : x = x i • (fun _ : I => (1 : F)) := by funext j; simpa using heq j
  rw [hc, map_smul, wireSum_ones_of_odd hI, smul_eq_mul, mul_one] at hx
  exact hx

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
