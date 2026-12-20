import AdditiveDichotomyRebuild.NativePermutedTensorObstructionFinite

/-! Rank-one minor obstruction for arbitrary finite-site tensor permutation
systems. Either three sites or three local coordinates supply two disjoint
local-swap edges. The only remaining nontrivial case is dimension four. -/
namespace AdditiveDichotomyRebuild.NativePermutedTensorObstructionFinite
open DesignCommutantGenerators NativeDesignTensorIndecomposability NativeDesignGLPrimitivity
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]
local notation "C" => Config (S := S) (D := D)

theorem flipSum_zero_of_no_swap (p q : C × C) (h : ∀ i, swapAt i p ≠ q) : flipSum p q = 0 := by
  change (∑ i : S, localFlip i) p q = 0
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  simp [localFlip, permMatrix, swapAtEquiv, h i]

/-- At one coordinate a local swap can only choose one of the two source
entries. A third target value excludes every local swap. -/
theorem flipSum_zero_of_third_value (p q : C × C) (i : S)
    (h₁ : p.1 i ≠ q.1 i) (h₂ : p.2 i ≠ q.1 i) : flipSum p q = 0 := by
  apply flipSum_zero_of_no_swap
  intro k h
  have he := congrArg (fun p : C × C => p.1 i) h
  by_cases hik : i = k
  · exact h₂ (by simpa [swapAt, hik] using he)
  · exact h₁ (by simpa [swapAt, hik] using he)

/-- A local flip cannot change two different first-copy coordinates. -/
theorem flipSum_zero_of_two_differences (p q : C × C) (i j : S) (hij : i ≠ j)
    (hi : p.1 i ≠ q.1 i) (hj : p.1 j ≠ q.1 j) : flipSum p q = 0 := by
  apply flipSum_zero_of_no_swap
  intro k h
  by_cases hik : i = k
  · have he := congrArg (fun p : C × C => p.1 j) h
    exact hj (by simpa [swapAt, ← hik, hij.symm] using he)
  · have he := congrArg (fun p : C × C => p.1 i) h
    exact hi (by simpa [swapAt, hik] using he)

private theorem pair_ne_of_fst (p q : C × C) (i : S) (h : p.1 i ≠ q.1 i) : p ≠ q :=
  fun he => h (congrArg (fun p : C × C => p.1 i) he)

private theorem minor_obstruction (p q r t : C × C)
    (hpr : p ≠ r) (hqt : q ≠ t) (hpt : p ≠ t) (hqr : q ≠ r)
    (hspr : p.swap ≠ r) (hsqt : q.swap ≠ t) (hspt : p.swap ≠ t) (hsqr : q.swap ≠ r)
    (epr : flipSum p r = 1) (eqt : flipSum q t = 1)
    (ept : flipSum p t = 0) (eqr : flipSum q r = 0)
    (u v : PairVector C) (x y z : ℂ) :
    flipSum ≠ x • (1 : PairMatrix C) + y • flipMatrix + z • Matrix.vecMulVec u v := by
  intro h
  have he (a b : C × C) (hab : a ≠ b) (hs : a.swap ≠ b) :
      z * Matrix.vecMulVec u v a b = flipSum a b := by
    simpa [Matrix.one_apply, flipMatrix, hab, hs, smul_eq_mul] using
      congrArg (fun M : PairMatrix C => M a b) h.symm
  have hm := scaled_dyad_minor z u v p q r t
  rw [he p r hpr hspr, he q t hqt hsqt, he p t hpt hspt, he q r hqr hsqr,
    epr, eqt, ept, eqr] at hm
  norm_num at hm

/-- Two sites and three local values already yield the required dyad minor. -/
theorem flipSum_ne_dyad_of_three_values
    (i j : S) (hij : i ≠ j) (a b c : D) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (u v : PairVector C) (x y z : ℂ) :
    flipSum ≠ x • (1 : PairMatrix C) + y • flipMatrix + z • Matrix.vecMulVec u v := by
  let p : C × C := (fun _ => a, fun _ => b)
  let q : C × C := (fun _ => a, Function.update (fun _ => b) i c)
  let r := swapAt i p
  let t := swapAt i q
  have hpr : p ≠ r := pair_ne_of_fst p r i (by simpa [p,r,swapAt] using hab)
  have hqt : q ≠ t := pair_ne_of_fst q t i (by simpa [q,t,swapAt] using hac)
  have hpt : p ≠ t := pair_ne_of_fst p t i (by simpa [p,q,t,swapAt] using hac)
  have hqr : q ≠ r := pair_ne_of_fst q r i (by simpa [p,q,r,swapAt] using hab)
  have hspr : p.swap ≠ r := pair_ne_of_fst p.swap r j
    (by simpa [p,r,swapAt,hij.symm] using hab.symm)
  have hsqt : q.swap ≠ t := pair_ne_of_fst q.swap t j
    (by simpa [q,t,swapAt,hij.symm] using hab.symm)
  have hspt : p.swap ≠ t := pair_ne_of_fst p.swap t j
    (by simpa [p,q,t,swapAt,hij.symm] using hab.symm)
  have hsqr : q.swap ≠ r := pair_ne_of_fst q.swap r j
    (by simpa [p,q,r,swapAt,hij.symm] using hab.symm)
  have epr : flipSum p r = 1 := flipSum_swapAt_entry p i hab
  have eqt : flipSum q t = 1 := flipSum_swapAt_entry q i (by simpa [q] using hac)
  have ept : flipSum p t = 0 := flipSum_zero_of_third_value p t i
    (by simpa [p,q,t,swapAt] using hac) (by simpa [p,q,t,swapAt] using hbc)
  have eqr : flipSum q r = 0 := flipSum_zero_of_third_value q r i
    (by simpa [p,q,r,swapAt] using hab) (by simpa [p,q,r,swapAt] using hbc.symm)
  exact minor_obstruction p q r t hpr hqt hpt hqr hspr hsqt hspt hsqr epr eqt ept eqr u v x y z

/-- Three distinct sites supply a minor even when each local factor has only
two coordinates. This is the higher tensor-power part of the obstruction. -/
theorem flipSum_ne_dyad_of_three_sites
    (i j k : S) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b : D) (hab : a ≠ b) (u v : PairVector C) (x y z : ℂ) :
    flipSum ≠ x • (1 : PairMatrix C) + y • flipMatrix + z • Matrix.vecMulVec u v := by
  let p : C × C := (fun _ => a, fun _ => b)
  let q := swapAt i p
  let r := swapAt j p
  let t := swapAt k q
  have hpr : p ≠ r := pair_ne_of_fst p r j (by simpa [p,r,swapAt] using hab)
  have hqt : q ≠ t := pair_ne_of_fst q t k (by simpa [p,q,t,swapAt,hik.symm] using hab)
  have hpt : p ≠ t := pair_ne_of_fst p t i (by simpa [p,q,t,swapAt,hik] using hab)
  have hqr : q ≠ r := pair_ne_of_fst q r i (by simpa [p,q,r,swapAt,hij] using hab.symm)
  have hspr : p.swap ≠ r := pair_ne_of_fst p.swap r i
    (by simpa [p,r,swapAt,hij] using hab.symm)
  have hsqt : q.swap ≠ t := pair_ne_of_fst q.swap t j
    (by simpa [p,q,t,swapAt,hij.symm,hjk] using hab.symm)
  have hspt : p.swap ≠ t := pair_ne_of_fst p.swap t j
    (by simpa [p,q,t,swapAt,hij.symm,hjk] using hab.symm)
  have hsqr : q.swap ≠ r := pair_ne_of_fst q.swap r k
    (by simpa [p,q,r,swapAt,hik.symm,hjk.symm] using hab.symm)
  have epr : flipSum p r = 1 := flipSum_swapAt_entry p j hab
  have eqt : flipSum q t = 1 := flipSum_swapAt_entry q k (by simpa [p,q,swapAt,hik.symm] using hab)
  have ept : flipSum p t = 0 := flipSum_zero_of_two_differences p t i k hik
    (by simpa [p,q,t,swapAt,hik] using hab) (by simpa [p,q,t,swapAt,hik.symm] using hab)
  have eqr : flipSum q r = 0 := flipSum_zero_of_two_differences q r i j hij
    (by simpa [p,q,r,swapAt,hij] using hab.symm) (by simpa [p,q,r,swapAt,hij.symm] using hab)
  exact minor_obstruction p q r t hpr hqt hpt hqr hspr hsqt hspt hsqr epr eqt ept eqr u v x y z

variable [Nontrivial S] [Nontrivial D]

/-- The full ambient dimension threshold retains exactly the potentially
exceptional two-sites/two-values configuration. -/
theorem flipSum_ne_identity_flip_dyad (hd : 5 ≤ Fintype.card C)
    (u v : PairVector C) (x y z : ℂ) :
    flipSum ≠ x • (1 : PairMatrix C) + y • flipMatrix + z • Matrix.vecMulVec u v := by
  have hs : 2 ≤ Fintype.card S := Fintype.one_lt_card
  have hD : 2 ≤ Fintype.card D := Fintype.one_lt_card
  by_cases hs3 : 3 ≤ Fintype.card S
  · let e := indexEmbedding (ι := S) 3 hs3
    have he (a b : Fin 3) (h : a ≠ b) : e a ≠ e b := fun he => h (e.injective he)
    obtain ⟨a,b,hab⟩ := exists_pair_ne D
    exact flipSum_ne_dyad_of_three_sites (e 0) (e 1) (e 2)
      (he _ _ (by decide)) (he _ _ (by decide)) (he _ _ (by decide)) a b hab u v x y z
  · have hD3 : 3 ≤ Fintype.card D := by
      by_contra h
      have hS2 : Fintype.card S = 2 := by omega
      have hD2 : Fintype.card D = 2 := by omega
      change 5 ≤ Fintype.card (S → D) at hd
      simp [hS2, hD2] at hd
    let e := indexEmbedding (ι := D) 3 hD3
    have he (a b : Fin 3) (h : a ≠ b) : e a ≠ e b := fun he => h (e.injective he)
    obtain ⟨i,j,hij⟩ := exists_pair_ne S
    exact flipSum_ne_dyad_of_three_values i j hij (e 0) (e 1) (e 2)
      (he _ _ (by decide)) (he _ _ (by decide)) (he _ _ (by decide)) u v x y z

theorem flipSum_not_mem_formSpan (hd : 5 ≤ Fintype.card C) (v : PairVector C) :
    flipSum ∉ formSpan v := by
  intro h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  apply flipSum_ne_identity_flip_dyad hd v (fun p => star (v p)) (c 0) (c 1) (c 2)
  change flipSum = c 0 • (1 : PairMatrix C) + c 1 • flipMatrix + c 2 • contraction v
  simpa only [formGenerators, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val, add_assoc] using hc.symm

end
end AdditiveDichotomyRebuild.NativePermutedTensorObstructionFinite
