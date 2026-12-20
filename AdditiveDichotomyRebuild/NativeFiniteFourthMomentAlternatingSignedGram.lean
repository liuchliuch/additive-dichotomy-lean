import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingTripleSeparation

/-! The sign-sensitive Gram matrix of the orbit of a 3-cycle can have
nonzero coefficients only at overlap two or three. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv Equiv.Perm Finset
open NativeResidualAlmostSimple NativePauliMomentOrbits
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem conjugate_eq_reverse_of_fixed_and_moved {n : ℕ}
    (x : AlternatingThreeCycles n) (p : Perm (Fin n))
    (hs : x.support = (x.conjugate p).support)
    {k i : Fin n} (hk : k ∈ x.support.val) (hi : i ∈ x.support.val)
    (hfix : p k = k) (hmove : p i ≠ i) :
    x.conjugate p = x.reverse := by
  rcases AlternatingThreeCycles.same_support hs with h | h
  · let c := x.val.val
    have he : p * c * p⁻¹ = c := congrArg (fun z : AlternatingThreeCycles n => z.val.val) h
    have hc : p * c = c * p := by
      have h := congrArg (· * p) he
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using h
    have hc' (z : Fin n) : p (c z) = c (p z) := congrFun (congrArg DFunLike.coe hc) z
    have hf₁ : p (c k) = c k := (hc' k).trans (congrArg c hfix)
    have hf₂ : p (c (c k)) = c (c k) := (hc' (c k)).trans (congrArg c hf₁)
    have hs' : c.support = {k,c k,c (c k)} := x.property.support_eq_iff_mem_support.mpr hk
    change i ∈ c.support at hi
    rw [hs'] at hi
    simp only [mem_insert, mem_singleton] at hi
    exact (hmove (by rcases hi with rfl | rfl | rfl <;> assumption)).elim
  · exact h

/-- At overlap zero or one, an even permutation fixes the first
oriented triple and reverses the second oriented triple. -/
theorem alternatingTriple_signed_orthogonality_permutation {n : ℕ} (hn : 8 ≤ n)
    (x y : AlternatingThreeCycles n)
    (hoverlap : (x.support.val ∩ y.support.val).card ≤ 1) :
    ∃ p : AltGroup n, x.conjugate p.val = x ∧ y.conjugate p.val = y.reverse := by
  classical
  let s := x.support.val
  let t := y.support.val
  change (s ∩ t).card ≤ 1 at hoverlap
  have hs : s.card = 3 := x.support.property
  have ht : t.card = 3 := y.support.property
  have hcard : 1 < (t \ s).card := by
    rw [card_sdiff, ht]
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcard
  have his : i ∉ s := (mem_sdiff.mp hi).2
  have hjs : j ∉ s := (mem_sdiff.mp hj).2
  have hit : i ∈ t := (mem_sdiff.mp hi).1
  have hjt : j ∈ t := (mem_sdiff.mp hj).1
  have hkcard : 0 < (t.erase i |>.erase j).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hjt⟩), card_erase_of_mem hit, ht]
    decide
  obtain ⟨k,hk⟩ := card_pos.mp hkcard
  have hkj := (mem_erase.mp hk).1
  obtain ⟨hki,hkt⟩ := mem_erase.mp (mem_erase.mp hk).2
  obtain ⟨a,b,ha,hb,hab⟩ := CFSG.Alternating.Multipliers.exists_pair_notMem (s ∪ t) (by
    have h := card_union_le s t
    omega)
  have has : a ∉ s := fun h => ha (mem_union_left _ h)
  have hbs : b ∉ s := fun h => hb (mem_union_left _ h)
  have hat : a ∉ t := fun h => ha (mem_union_right _ h)
  have hbt : b ∉ t := fun h => hb (mem_union_right _ h)
  let p := swap i j * swap a b
  have hp : p ∈ alternatingGroup (Fin n) := by
    apply Equiv.Perm.mem_alternatingGroup.mpr
    simp only [p, map_mul, sign_swap hij, sign_swap hab, neg_mul_neg, one_mul]
  have hS : _root_.Disjoint p.support s := by
    refine Finset.disjoint_left.mpr (fun z hz hzs => ?_)
    have hmem := support_mul_le (swap i j) (swap a b) hz
    rw [support_swap hij, support_swap hab] at hmem
    change z ∈ ({i,j} : Finset (Fin n)) ∪ {a,b} at hmem
    have he : (z = i ∨ z = j) ∨ (z = a ∨ z = b) := by
      simpa only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] using hmem
    rcases he with (rfl | rfl) | (rfl | rfl) <;> contradiction
  have hpT (z : Fin n) : p z ∈ t ↔ z ∈ t := by
    change swap i j (swap a b z) ∈ t ↔ z ∈ t
    have hswap (c d : Fin n) (h : c ∈ t ↔ d ∈ t) (z : Fin n) :
        swap c d z ∈ t ↔ z ∈ t := by
      by_cases hc : z = c
      · subst z
        simpa only [swap_apply_left] using h.symm
      by_cases hd : z = d
      · subst z
        simpa only [swap_apply_right] using h
      rw [swap_apply_of_ne_of_ne hc hd]
    rw [hswap i j (by simp [hit,hjt]), hswap a b (by simp [hat,hbt])]
  refine ⟨⟨p,hp⟩, ?_, ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    change p * x.val.val * p⁻¹ = x.val.val
    have h := (disjoint_iff_disjoint_support.mpr hS).commute.eq
    rw [h, mul_assoc, mul_inv_cancel, mul_one]
  · have hS' : y.support = (y.conjugate p).support := by
      apply Subtype.ext
      change t = (p * y.val.val * p⁻¹).support
      rw [support_conj]
      change t = t.map p.toEmbedding
      ext z
      rw [mem_map]
      exact ⟨fun hz => ⟨p.symm z,(hpT (p.symm z)).mp (by simpa using hz),p.apply_symm_apply z⟩,
        fun ⟨w,hw,he⟩ => he ▸ (hpT w).mpr hw⟩
    apply conjugate_eq_reverse_of_fixed_and_moved y p hS' hkt hit
    · have hka : k ≠ a := by intro e; apply hat; rwa [← e]
      have hkb : k ≠ b := by intro e; apply hbt; rwa [← e]
      change swap i j (swap a b k) = k
      rw [swap_apply_of_ne_of_ne hka hkb, swap_apply_of_ne_of_ne hki hkj]
    · have hia : i ≠ a := by intro e; apply hat; rwa [← e]
      have hib : i ≠ b := by intro e; apply hbt; rwa [← e]
      change swap i j (swap a b i) ≠ i
      rw [swap_apply_of_ne_of_ne hia hib, swap_apply_left]
      exact hij.symm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
