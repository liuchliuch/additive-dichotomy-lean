import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingTripleOperators

/-! The orientation character on three points is separated from the
unordered action using the actual alternating group. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv Equiv.Perm Finset

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem swap_preserves_mem {n : ℕ} (s : Finset (Fin n)) {i j : Fin n}
    (h : i ∈ s ↔ j ∈ s) (a : Fin n) : swap i j a ∈ s ↔ a ∈ s := by
  by_cases hi : a = i
  · subst a
    simpa only [swap_apply_left] using h.symm
  by_cases hj : a = j
  · subst a
    simpa only [swap_apply_right] using h
  rw [swap_apply_of_ne_of_ne hi hj]

private theorem map_eq_self_of_preserves_mem {n : ℕ} (s : Finset (Fin n)) (p : Perm (Fin n))
    (h : ∀ a, p a ∈ s ↔ a ∈ s) : s.map p.toEmbedding = s := by
  ext a
  rw [mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (h b).mpr hb
  · intro ha
    refine ⟨p.symm a, (h (p.symm a)).mp (by simpa using ha), ?_⟩
    exact p.apply_symm_apply a

private theorem exists_reorder_eq_mem {n : ℕ} (s t : Finset (Fin n)) (ht : t.card = 3) :
    ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ t = {i,j,k} ∧ (i ∈ s ↔ j ∈ s) := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp ht
  by_cases hm₁ : a ∈ s ↔ b ∈ s
  · exact ⟨a,b,c,hab,hac,hbc,rfl,hm₁⟩
  by_cases hm₂ : a ∈ s ↔ c ∈ s
  · exact ⟨a,c,b,hac,hab,hbc.symm,by ext x; simp [or_left_comm, or_comm],hm₂⟩
  have hm₃ : b ∈ s ↔ c ∈ s := by tauto
  exact ⟨b,c,a,hbc,hab.symm,hac.symm,by ext x; simp [or_left_comm, or_comm],hm₃⟩

/-- An even permutation can preserve one unordered triple while
reversing any other triple, using two spare points for parity. -/
theorem alternatingTriple_separating_permutation {n : ℕ} (hn : 8 ≤ n)
    (x y : AlternatingThreeCycles n) :
    ∃ p : AltGroup n,
      (x.conjugate p.val).support = x.support ∧ y.conjugate p.val = y.reverse := by
  classical
  let s := x.support.val
  let t := y.support.val
  obtain ⟨i,j,k,hij,hik,hjk,ht,hmem⟩ := exists_reorder_eq_mem s t y.support.property
  have hjoint : (s ∪ t).card ≤ 6 := (card_union_le s t).trans (by
    change x.support.val.card + y.support.val.card ≤ 6
    rw [x.support.property, y.support.property])
  obtain ⟨a,b,ha,hb,hab⟩ := CFSG.Alternating.Multipliers.exists_pair_notMem (s ∪ t) (by omega)
  have has : a ∉ s := fun h => ha (mem_union_left _ h)
  have hat : a ∉ t := fun h => ha (mem_union_right _ h)
  have hbs : b ∉ s := fun h => hb (mem_union_left _ h)
  have hbt : b ∉ t := fun h => hb (mem_union_right _ h)
  let p := swap i j * swap a b
  have hp : p ∈ alternatingGroup (Fin n) := by
    apply Equiv.Perm.mem_alternatingGroup.mpr
    simp only [p, map_mul, sign_swap hij, sign_swap hab, neg_mul_neg, one_mul]
  have hp₁ (z : Fin n) : p z ∈ s ↔ z ∈ s := by
    change swap i j (swap a b z) ∈ s ↔ z ∈ s
    rw [swap_preserves_mem s hmem, swap_preserves_mem s (by simp [has, hbs])]
  have hp₂ (z : Fin n) : p z ∈ t ↔ z ∈ t := by
    have hi : i ∈ t := by simp [ht]
    have hj : j ∈ t := by simp [ht]
    change swap i j (swap a b z) ∈ t ↔ z ∈ t
    rw [swap_preserves_mem t (by simp [hi, hj]), swap_preserves_mem t (by simp [hat, hbt])]
  refine ⟨⟨p,hp⟩, Subtype.ext ?_, ?_⟩
  · change (p * x.val.val * p⁻¹).support = s
    rw [support_conj]
    exact map_eq_self_of_preserves_mem s p hp₁
  have ht₂ : y.support = (y.conjugate p).support := by
    apply Subtype.ext
    change t = (p * y.val.val * p⁻¹).support
    rw [support_conj]
    exact (map_eq_self_of_preserves_mem t p hp₂).symm
  rcases AlternatingThreeCycles.same_support ht₂ with he | he
  · have fk : p k = k := by
      change swap i j (swap a b k) = k
      have hk : k ∈ t := by simp [ht]
      have hka : k ≠ a := by intro e; apply hat; rwa [← e]
      have hkb : k ≠ b := by intro e; apply hbt; rwa [← e]
      rw [swap_apply_of_ne_of_ne hka hkb,
        swap_apply_of_ne_of_ne hik.symm hjk.symm]
    have fi : p i = j := by
      change swap i j (swap a b i) = j
      have hi : i ∈ t := by simp [ht]
      have hia : i ≠ a := by intro e; apply hat; rwa [← e]
      have hib : i ≠ b := by intro e; apply hbt; rwa [← e]
      rw [swap_apply_of_ne_of_ne hia hib, swap_apply_left]
    let c := y.val.val
    have hc : c.IsThreeCycle := y.property
    have hcj : p * c * p⁻¹ = c := congrArg (fun z : AlternatingThreeCycles n => z.val.val) he
    have hpc : p * c = c * p := by
      have h := congrArg (· * p) hcj
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using h
    have hpc' (z : Fin n) : p (c z) = c (p z) := congrFun (congrArg DFunLike.coe hpc) z
    have h1 : p (c k) = c k := (hpc' k).trans (congrArg c fk)
    have h2 : p (c (c k)) = c (c k) := (hpc' (c k)).trans (congrArg c h1)
    have hk : k ∈ c.support := by change k ∈ t; simp [ht]
    have hct := (hc.support_eq_iff_mem_support).mpr hk
    have hi : i ∈ c.support := by change i ∈ t; simp [ht]
    rw [hct] at hi
    simp only [mem_insert, mem_singleton] at hi
    have h : p i = i := by rcases hi with rfl | rfl | rfl <;> assumption
    exact (hij (h.symm.trans fi)).elim
  · exact he

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
