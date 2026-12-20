import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingTripleOperators

/-! Ordered embeddings of three points carry literal 3-cycles.
Reordering the embedding by an odd permutation reverses the cycle. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv Equiv.Perm Finset

noncomputable section
set_option backward.isDefEq.respectTransparency false

def reindexOrderedTriple {n : ℕ} (t : Fin 3 ↪ Fin n) (p : Perm (Fin 3)) :
    Fin 3 ↪ Fin n :=
  p.toEmbedding.trans t

def relabelOrderedTriple {n : ℕ} (t : Fin 3 ↪ Fin n) (p : Perm (Fin n)) :
    Fin 3 ↪ Fin n :=
  t.trans p.toEmbedding

private def cyclePermOfTriple {n : ℕ} (t : Fin 3 ↪ Fin n) : Perm (Fin n) :=
  swap (t 0) (t 1) * swap (t 0) (t 2)

def cycleOfOrderedTriple {n : ℕ} (t : Fin 3 ↪ Fin n) : AlternatingThreeCycles n := by
  have h : (cyclePermOfTriple t).IsThreeCycle :=
    isThreeCycle_swap_mul_swap_same (t.injective.ne (by decide)) (t.injective.ne (by decide))
      (t.injective.ne (by decide))
  exact ⟨⟨cyclePermOfTriple t, Equiv.Perm.mem_alternatingGroup.mpr h.sign⟩,h⟩

@[simp] theorem cycleOfOrdered_support {n : ℕ} (t : Fin 3 ↪ Fin n) :
    (cycleOfOrderedTriple t).support.val = Finset.univ.map t := by
  change (cyclePermOfTriple t).support = _
  rw [cyclePermOfTriple, swap_comm (t 0) (t 1), support_swap_mul_swap]
  · ext z
    simp only [mem_insert, mem_singleton, mem_map, mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨1,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨2,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
  · simp [List.nodup_cons, t.injective.eq_iff]

private theorem conj_swap_eq {α : Type*} [DecidableEq α] (p : Perm α) (i j : α) :
    p * swap i j * p⁻¹ = swap (p i) (p j) :=
  (swap_apply_apply p i j).symm

theorem cycleOfOrdered_conjugate {n : ℕ} (t : Fin 3 ↪ Fin n) (p : Perm (Fin n)) :
    (cycleOfOrderedTriple t).conjugate p = cycleOfOrderedTriple (relabelOrderedTriple t p) := by
  apply Subtype.ext
  apply Subtype.ext
  change p * (swap (t 0) (t 1) * swap (t 0) (t 2)) * p⁻¹ =
    swap (p (t 0)) (p (t 1)) * swap (p (t 0)) (p (t 2))
  repeat rw [← conj_swap_eq]
  group

private def extendTriplePerm {n : ℕ} (t : Fin 3 ↪ Fin n) : Perm (Fin 3) →* Perm (Fin n) := by
  classical
  exact extendDomainHom (Equiv.ofInjective t t.injective)

private theorem extendTriplePerm_swap {n : ℕ} (t : Fin 3 ↪ Fin n) (i j : Fin 3) :
    extendTriplePerm t (swap i j) = swap (t i) (t j) := by
  classical
  ext x
  by_cases hx : x ∈ Set.range t
  · obtain ⟨k,rfl⟩ := hx
    have h := Perm.extendDomain_apply_image (swap i j) (Equiv.ofInjective t t.injective) k
    change extendTriplePerm t (swap i j) (t k) = t (swap i j k) at h
    rw [h]
    simp only [swap_apply_def, t.injective.eq_iff]
    split_ifs <;> rfl
  · have h := Perm.extendDomain_apply_not_subtype (swap i j) (Equiv.ofInjective t t.injective) hx
    change extendTriplePerm t (swap i j) x = x at h
    rw [h, swap_apply_of_ne_of_ne (fun e => hx ⟨i,e.symm⟩) (fun e => hx ⟨j,e.symm⟩)]

private def cycle₃ : Perm (Fin 3) := swap 0 1 * swap 0 2

private theorem three_cycle_reindex :
    ∀ p : Perm (Fin 3),
      swap (p 0) (p 1) * swap (p 0) (p 2) = if sign p = 1 then cycle₃ else cycle₃⁻¹ := by
  decide +kernel

/-- Reordering three coordinates preserves the cycle for the trivial
orientation character and reverses it for the sign character. -/
theorem cycleOfOrdered_reindex {n : ℕ} (t : Fin 3 ↪ Fin n) (p : Perm (Fin 3)) :
    cycleOfOrderedTriple (reindexOrderedTriple t p) =
      if sign p = 1 then cycleOfOrderedTriple t else (cycleOfOrderedTriple t).reverse := by
  have h := congrArg (extendTriplePerm t) (three_cycle_reindex p)
  by_cases hp : sign p = 1
  · rw [ite_eq_left hp]
    apply Subtype.ext
    apply Subtype.ext
    rw [ite_eq_left hp] at h
    change cyclePermOfTriple (reindexOrderedTriple t p) = cyclePermOfTriple t
    simpa only [map_mul, cycle₃, cyclePermOfTriple, reindexOrderedTriple, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, extendTriplePerm_swap] using h
  · rw [ite_eq_right hp]
    apply Subtype.ext
    apply Subtype.ext
    rw [ite_eq_right hp] at h
    change cyclePermOfTriple (reindexOrderedTriple t p) = (cyclePermOfTriple t)⁻¹
    simpa only [map_mul, map_inv, cycle₃, cyclePermOfTriple, reindexOrderedTriple, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, extendTriplePerm_swap] using h

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
