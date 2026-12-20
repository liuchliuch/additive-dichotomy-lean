import AdditiveDichotomyRebuild.NativePauliRankThreeCoreReductionReflection

/-! A two-level transitive binary quadratic action cannot preserve a
nontrivial direct-sum system in dimension at least five. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.ClassicalGroups.Orthogonal
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open Module QuadraticMap
open scoped BigOperators

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {I : Type*} [Fintype I] [DecidableEq I] {W : I → Type*}
variable [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod 2) (W i)]

private def blockSupport (x : ∀ i, W i) : Finset I := by
  classical
  exact Finset.univ.filter fun i => x i ≠ 0

omit [DecidableEq I] [∀ i, Module (ZMod 2) (W i)] in
@[simp] private theorem mem_blockSupport (x : ∀ i, W i) (i : I) :
    i ∈ blockSupport x ↔ x i ≠ 0 := by
  classical
  simp [blockSupport]

omit [∀ i, Module (ZMod 2) (W i)] in
private theorem support_single (i : I) (x : W i) (hx : x ≠ 0) :
    blockSupport (Pi.single i x) = {i} := by
  classical
  ext j
  by_cases hj : j = i
  · subst j
    simp [hx]
  · simp [hj]

omit [∀ i, Module (ZMod 2) (W i)] in
private theorem support_two {i j : I} (hij : i ≠ j) {x : W i} (hx : x ≠ 0)
    {y : W j} (hy : y ≠ 0) :
    blockSupport (Pi.single i x + Pi.single j y) = {i,j} := by
  classical
  ext l
  by_cases hi : l = i
  · subst l
    simp [Pi.single_eq_of_ne hij,hx]
  by_cases hj : l = j
  · subst l
    simp [Pi.single_eq_of_ne hij.symm,hy]
  · simp [hi,hj]

/-- Level transitivity rules out any system of two or more nonzero
blocks permuted by every element. The hypothesis on a block permutation
only uses whether each component vanishes. -/
theorem no_permuted_block_decomposition
    [∀ i, Nontrivial (W i)] [∀ i, FiniteDimensional (ZMod 2) (W i)]
    {G : Type*} [Group G]
    (A : QuadraticForm (ZMod 2) V) (ρ : G →* (V ≃ₗ[ZMod 2] V))
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : G, ρ g x = y)
    (e : V ≃ₗ[ZMod 2] (∀ i, W i)) (hV : 5 ≤ finrank (ZMod 2) V)
    (hI : 1 < Fintype.card I)
    (hperm : ∀ g : G, ∃ σ : Equiv.Perm I,
      ∀ (x : V) (i : I), e (ρ g x) (σ i) = 0 ↔ e x i = 0) :
    False := by
  classical
  let rank (x : ∀ i, W i) : ℕ := (blockSupport x).card
  let q : QuadraticForm (ZMod 2) (∀ i, W i) := A.comp e.symm.toLinearMap
  have hsame {x y : ∀ i, W i} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : q x = q y) :
      rank x = rank y := by
    have h₀ (z : ∀ i, W i) (hz : z ≠ 0) : e.symm z ≠ 0 :=
      fun h => hz (e.symm.injective (h.trans (map_zero e.symm).symm))
    obtain ⟨g,hg⟩ := htrans (e.symm x) (e.symm y) (h₀ x hx) (h₀ y hy) hxy
    obtain ⟨σ,hσ⟩ := hperm g
    have hh (i : I) : y (σ i) = 0 ↔ x i = 0 := by simpa [hg] using hσ (e.symm x) i
    have he : (blockSupport x).map σ.toEmbedding = blockSupport y := by
      ext i
      obtain ⟨l,rfl⟩ := σ.surjective i
      rw [Finset.mem_map_equiv,Equiv.symm_apply_apply,mem_blockSupport,mem_blockSupport]
      exact not_congr (hh l).symm
    exact (Finset.card_map _).symm.trans (congrArg Finset.card he)
  have hnz {x : ∀ i, W i} (hx : rank x ≠ 0) : x ≠ 0 := by
    rintro rfl
    apply hx
    simp [rank,blockSupport]
  have hex : ∀ k ≤ Fintype.card I, ∃ x : ∀ i, W i, rank x = k := by
    intro k hk
    obtain ⟨s,_,hs⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset I)) (by simpa using hk)
    choose u hu using fun i : I => exists_ne (0 : W i)
    let x : ∀ i, W i := fun i => if i ∈ s then u i else 0
    have he : blockSupport x = s := by
      ext i
      by_cases h : i ∈ s <;> simp [x,h,hu]
    exact ⟨x,by simpa [rank,he] using hs⟩
  have htwo : Fintype.card I ≤ 2 := by
    by_contra! h
    obtain ⟨x,hx⟩ := hex 1 (by omega)
    obtain ⟨y,hy⟩ := hex 2 (by omega)
    obtain ⟨z,hz⟩ := hex 3 (by omega)
    have hx' := hnz (show rank x ≠ 0 by omega)
    have hy' := hnz (show rank y ≠ 0 by omega)
    have hz' := hnz (show rank z ≠ 0 by omega)
    have neqXY : q x ≠ q y := fun he => by have := hsame hx' hy' he; omega
    have neqXZ : q x ≠ q z := fun he => by have := hsame hx' hz' he; omega
    have neqYZ : q y ≠ q z := fun he => by have := hsame hy' hz' he; omega
    exact (show ∀ a b c : ZMod 2, a ≠ b → a ≠ c → b ≠ c → False by decide)
      _ _ _ neqXY neqXZ neqYZ
  have hbig : ∃ i : I, 3 ≤ finrank (ZMod 2) (W i) := by
    by_contra! h
    have hsum : (∑ i, finrank (ZMod 2) (W i)) ≤ 2 * Fintype.card I := by
      simpa [Nat.mul_comm] using
        (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset I)) => show
          finrank (ZMod 2) (W i) ≤ 2 by have := h i; omega)
    rw [e.finrank_eq, Module.finrank_pi_fintype] at hV
    omega
  obtain ⟨i,hi⟩ := hbig
  let _ : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hI
  obtain ⟨j,hji⟩ := exists_ne i
  obtain ⟨v,hv⟩ := exists_ne (0 : W j)
  let y : ∀ l, W l := Pi.single j v
  obtain ⟨a,ha⟩ := exists_ne (0 : W i)
  let x : ∀ l, W l := Pi.single i a
  have hx : rank x = 1 := by simp [rank,x,support_single _ _ ha]
  have hy : rank y = 1 := by simp [rank,y,support_single _ _ hv]
  have hxy : rank (x+y) = 2 := by simp [rank,x,y,support_two hji.symm ha hv,hji.symm]
  let r : ZMod 2 := q x
  let s : ZMod 2 := q (x+y)
  have hrs : r ≠ s := fun he => by
    have := hsame (hnz (show rank x ≠ 0 by omega))
      (hnz (show rank (x+y) ≠ 0 by omega)) he
    omega
  have hbin : ∀ a b c : ZMod 2, a ≠ b → c ≠ a → c = b := by decide
  have hsingle (z : ∀ i, W i) (hz : rank z = 1) : q z = r := by
    by_contra hn
    have hn' := hbin r s (q z) hrs hn
    have := hsame (hnz (show rank z ≠ 0 by omega)) (hnz (show rank (x+y) ≠ 0 by omega)) hn'
    omega
  have hpair (z : ∀ i, W i) (hz : rank z = 2) : q z = s := by
    by_contra hn
    have hn' := hbin s r (q z) hrs.symm hn
    have := hsame (hnz (show rank z ≠ 0 by omega)) (hnz (show rank x ≠ 0 by omega)) hn'
    omega
  let inject := LinearMap.single (R := ZMod 2) (φ := W) i
  have hcoord (w : W i) : inject w = Pi.single i w := rfl
  have hpure (w : W i) (hw : w ≠ 0) : q (inject w) = r :=
    hsingle _ (by simp [rank,hcoord,support_single _ _ hw])
  rcases zero_or_one_zmod r with hr | hr
  · have hs : s = 1 := (zero_or_one_zmod s).resolve_left (fun hh => hrs (hr.trans hh.symm))
    have hpolar (w : W i) (hw : w ≠ 0) : polar q (inject w) y = 1 := by
      have he2 : rank (inject w+y) = 2 := by simp [rank,hcoord,y,support_two hji.symm hw hv,hji.symm]
      rw [polar,hpair _ he2, hpure _ hw, hsingle _ hy,hr,hs]
      norm_num
    obtain ⟨v',hv'⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ZMod 2)
      (by omega : 1 < finrank (ZMod 2) (W i)) ha
    have hv'0 : v' ≠ 0 := hv'.ne_zero 1
    have hne : a ≠ v' := fun he => (by decide : (0 : Fin 2) ≠ 1) (hv'.injective he)
    have hsum : a+v' ≠ 0 := fun he => hne <| calc
      a = -v' := eq_neg_of_add_eq_zero_left he
      _ = v' := by rw [← neg_one_smul (ZMod 2) v', show (-1 : ZMod 2) = 1 by decide, one_smul]
    have hh := hpolar (a+v') hsum
    rw [map_add,polar_add_left,hpolar a ha,hpolar v' hv'0] at hh
    exact (by decide : (1+1 : ZMod 2) ≠ 1) hh
  · obtain ⟨w,hw,hq⟩ := exists_ne_zero_map_eq_zero (Q := q.comp inject) hi
    exact zero_ne_one (hq.symm.trans ((hpure w hw).trans hr))

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
