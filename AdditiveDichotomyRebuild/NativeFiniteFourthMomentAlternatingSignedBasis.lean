import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingOrientedTriples
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingSignedAction

/-! The exterior basis vectors and oriented 3-cycles use the same
sign under reordering of their three points. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv Equiv.Perm Module
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev SignedTripleIndex (n : ℕ) := Set.powersetCard (Fin n) 3

def orderedTripleIndex {n : ℕ} (t : Fin 3 ↪ Fin n) : SignedTripleIndex n :=
  Set.powersetCard.ofFinEmb 3 (Fin n) t

def tripleIndexOrder {n : ℕ} (s : SignedTripleIndex n) : Fin 3 ↪ Fin n :=
  (Set.powersetCard.ofFinEmbEquiv.symm s).toEmbedding

@[simp] theorem orderedTripleIndex_indexOrder {n : ℕ} (s : SignedTripleIndex n) :
    orderedTripleIndex (tripleIndexOrder s) = s :=
  Set.powersetCard.ofFinEmbEquiv.apply_symm_apply s

def signedTripleIndexRelabel {n : ℕ} (s : SignedTripleIndex n) (p : Perm (Fin n)) :
    SignedTripleIndex n :=
  Set.powersetCard.map 3 p.toEmbedding s

theorem orderedTripleIndex_relabel {n : ℕ} (t : Fin 3 ↪ Fin n) (p : Perm (Fin n)) :
    orderedTripleIndex (relabelOrderedTriple t p) =
      signedTripleIndexRelabel (orderedTripleIndex t) p := by
  apply Subtype.ext
  change Finset.univ.map (t.trans p.toEmbedding) = (Finset.univ.map t).map p.toEmbedding
  rw [Finset.map_map]

/-- The order of a triple with a specified support differs from the
canonical order by a genuine permutation of the three positions. -/
theorem exists_triple_reindex {n : ℕ} (t : Fin 3 ↪ Fin n) :
    ∃ q : Perm (Fin 3), reindexOrderedTriple (tripleIndexOrder (orderedTripleIndex t)) q = t := by
  let u := tripleIndexOrder (orderedTripleIndex t)
  have he : Set.range t = Set.range u := by
    have h₁ : (↑(orderedTripleIndex t) : Set (Fin n)) = Set.range t := Set.powersetCard.coe_ofFinEmb _ _ _
    have h₂ : (↑(orderedTripleIndex u) : Set (Fin n)) = Set.range u := Set.powersetCard.coe_ofFinEmb _ _ _
    rw [show orderedTripleIndex u = orderedTripleIndex t from orderedTripleIndex_indexOrder _] at h₂
    exact h₁.symm.trans h₂
  let e := Equiv.ofInjective t t.injective
  let f := Equiv.ofInjective u u.injective
  let transport : Set.range t ≃ Set.range u :=
    (Equiv.refl (Fin n)).subtypeEquiv (fun x => by change x ∈ Set.range t ↔ x ∈ Set.range u; rw [he])
  let q : Perm (Fin 3) := e.trans (transport.trans f.symm)
  refine ⟨q, ?_⟩
  apply Function.Embedding.ext
  intro i
  change u (f.symm (transport (e i))) = t i
  have h := f.apply_symm_apply (transport (e i))
  exact congrArg (fun w : Set.range u => (w : Fin n)) h

def orderedTripleVector {n : ℕ} (t : Fin 3 ↪ Fin n) : SignedTriplesSpace n :=
  exteriorPower.ιMulti ℂ 3 (Pi.basisFun ℂ (Fin n) ∘ t)

def signedTripleBasis (n : ℕ) : Basis (SignedTripleIndex n) ℂ (SignedTriplesSpace n) :=
  (Pi.basisFun ℂ (Fin n)).exteriorPower 3

@[simp] theorem signedTripleBasis_apply {n : ℕ} (s : SignedTripleIndex n) :
    signedTripleBasis n s = orderedTripleVector (tripleIndexOrder s) := by
  rw [signedTripleBasis, exteriorPower.basis_apply]
  rfl

theorem orderedTripleVector_reindex {n : ℕ} (t : Fin 3 ↪ Fin n) (q : Perm (Fin 3)) :
    orderedTripleVector (reindexOrderedTriple t q) = sign q • orderedTripleVector t := by
  change exteriorPower.ιMulti ℂ 3 (((Pi.basisFun ℂ (Fin n)) ∘ t) ∘ q) =
    sign q • exteriorPower.ιMulti ℂ 3 ((Pi.basisFun ℂ (Fin n)) ∘ t)
  exact (exteriorPower.ιMulti ℂ 3).map_perm ((Pi.basisFun ℂ (Fin n)) ∘ t) q

private theorem pointRelabel_basis {n : ℕ} (p : Perm (Fin n)) (i : Fin n) :
    pointRelabelRepresentation n p (Pi.basisFun ℂ (Fin n) i) =
      Pi.basisFun ℂ (Fin n) (p i) := by
  classical
  rw [Pi.basisFun_apply, Pi.basisFun_apply]
  funext j
  change Pi.single (M := fun _ => ℂ) i 1 (p⁻¹ j) = Pi.single (M := fun _ => ℂ) (p i) 1 j
  have he : p⁻¹ j = i ↔ j = p i := p.symm_apply_eq
  simp only [Pi.single_apply, he]

theorem orderedTripleVector_relabel {n : ℕ} (t : Fin 3 ↪ Fin n) (p : Perm (Fin n)) :
    signedTripleRepresentation n p (orderedTripleVector t) =
      orderedTripleVector (relabelOrderedTriple t p) := by
  change exteriorPower.map 3 (pointRelabelRepresentation n p)
    (exteriorPower.ιMulti ℂ 3 (Pi.basisFun ℂ (Fin n) ∘ t)) = _
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  exact pointRelabel_basis p (t i)

theorem signedTripleBasis_relabel {n : ℕ} (p : Perm (Fin n)) (s : SignedTripleIndex n) :
    ∃ q : Perm (Fin 3),
      reindexOrderedTriple (tripleIndexOrder (signedTripleIndexRelabel s p)) q =
        relabelOrderedTriple (tripleIndexOrder s) p ∧
      signedTripleRepresentation n p (signedTripleBasis n s) =
        sign q • signedTripleBasis n (signedTripleIndexRelabel s p) := by
  obtain ⟨q,hq⟩ := exists_triple_reindex (relabelOrderedTriple (tripleIndexOrder s) p)
  rw [orderedTripleIndex_relabel, orderedTripleIndex_indexOrder] at hq
  refine ⟨q,hq, ?_⟩
  rw [signedTripleBasis_apply, signedTripleBasis_apply, orderedTripleVector_relabel, ← hq,
    orderedTripleVector_reindex]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
