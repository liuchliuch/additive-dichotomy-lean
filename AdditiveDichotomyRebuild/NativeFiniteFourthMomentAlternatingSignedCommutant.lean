import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingSignedBasis
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingSignedGram
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingTriplePairOrbits

/-! A commuting operator on signed triples has zero coefficients at
overlap zero or one. The other two coefficients determine the operator. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv Equiv.Perm Finset Module FiniteMomentCommutant

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000

private theorem signedRelabel_injective {n : ℕ} (p : Perm (Fin n)) :
    Function.Injective (fun s : SignedTripleIndex n => signedTripleIndexRelabel s p) := by
  intro s t h
  apply Subtype.ext
  exact Finset.map_injective p.toEmbedding (congrArg Subtype.val h)

private theorem basis_relabel_scalar {n : ℕ} (p : Perm (Fin n)) (s : SignedTripleIndex n) :
    ∃ a : ℂ, (a = 1 ∨ a = -1) ∧
      signedTripleRepresentation n p (signedTripleBasis n s) =
        a • signedTripleBasis n (signedTripleIndexRelabel s p) := by
  obtain ⟨q,-,h⟩ := signedTripleBasis_relabel p s
  rcases Int.units_eq_one_or (sign q) with hq | hq
  · exact ⟨1,Or.inl rfl,by simpa [hq] using h⟩
  · refine ⟨-1,Or.inr rfl,?_⟩
    have hneg : signedTripleRepresentation n p (signedTripleBasis n s) =
        -signedTripleBasis n (signedTripleIndexRelabel s p) := by
      simpa [hq,Units.smul_def] using h
    exact hneg.trans (neg_one_smul ℂ _).symm

private theorem signedCoordinate_relabel {n : ℕ} (p : Perm (Fin n)) (s : SignedTripleIndex n)
    {a : ℂ} (ha : signedTripleRepresentation n p (signedTripleBasis n s) =
      a • signedTripleBasis n (signedTripleIndexRelabel s p)) (x : SignedTriplesSpace n) :
    (signedTripleBasis n).coord (signedTripleIndexRelabel s p) (signedTripleRepresentation n p x) =
      a * (signedTripleBasis n).coord s x := by
  let b := signedTripleBasis n
  let f := (b.coord (signedTripleIndexRelabel s p)).comp (signedTripleRepresentation n p)
  let g := a • b.coord s
  have h : f = g := by
    apply b.ext
    intro t
    by_cases ht : t = s
    · subst t
      change b.coord _ (signedTripleRepresentation n p (b s)) = a • b.coord s (b s)
      rw [ha, map_smul, Basis.coord_apply, Basis.coord_apply, Basis.repr_self, Basis.repr_self]
      simp
    · obtain ⟨a',-,ha'⟩ := basis_relabel_scalar p t
      change b.coord _ (signedTripleRepresentation n p (b t)) = a • b.coord s (b t)
      have ht' : signedTripleIndexRelabel t p ≠ signedTripleIndexRelabel s p :=
        (signedRelabel_injective p).ne ht
      rw [ha', map_smul, Basis.coord_apply, Basis.coord_apply, Basis.repr_self, Basis.repr_self,
        Finsupp.single_eq_of_ne' ht', Finsupp.single_eq_of_ne' ht, smul_zero, smul_zero]
  exact LinearMap.congr_fun h x

private def signedEntry {n : ℕ} (s t : SignedTripleIndex n) :
    Module.End ℂ (SignedTriplesSpace n) →ₗ[ℂ] ℂ :=
  ((signedTripleBasis n).coord s).comp (LinearMap.applyₗ (signedTripleBasis n t))

private theorem entry_relabel {n : ℕ} (T : Module.End ℂ (SignedTriplesSpace n))
    (p : AltGroup n)
    (hT : T.comp (signedTripleRepresentation n p.val) =
      (signedTripleRepresentation n p.val).comp T)
    (s t : SignedTripleIndex n) {a b : ℂ}
    (ha : signedTripleRepresentation n p.val (signedTripleBasis n s) =
      a • signedTripleBasis n (signedTripleIndexRelabel s p.val))
    (hb : signedTripleRepresentation n p.val (signedTripleBasis n t) =
      b • signedTripleBasis n (signedTripleIndexRelabel t p.val)) :
    b * signedEntry (signedTripleIndexRelabel s p.val) (signedTripleIndexRelabel t p.val) T =
      a * signedEntry s t T := by
  have he := LinearMap.congr_fun hT (signedTripleBasis n t)
  change T (signedTripleRepresentation n p.val (signedTripleBasis n t)) =
    signedTripleRepresentation n p.val (T (signedTripleBasis n t)) at he
  rw [hb,map_smul] at he
  have h := congrArg ((signedTripleBasis n).coord (signedTripleIndexRelabel s p.val)) he
  rw [map_smul, signedCoordinate_relabel p.val s ha] at h
  exact h

private theorem cycle_ne_reverse {n : ℕ} (x : AlternatingThreeCycles n) : x ≠ x.reverse := by
  intro h
  have h₁ : x.val.val = (x.val.val)⁻¹ := congrArg (fun a : AlternatingThreeCycles n => a.val.val) h
  have h₂ : x.val.val ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [h₁]
    exact mul_inv_cancel _
  have hd := orderOf_dvd_of_pow_eq_one h₂
  rw [x.property.orderOf] at hd
  omega

private theorem canonical_cycle_support {n : ℕ} (s : SignedTripleIndex n) :
    (cycleOfOrderedTriple (tripleIndexOrder s)).support.val = s.val := by
  rw [cycleOfOrdered_support]
  exact congrArg Subtype.val (orderedTripleIndex_indexOrder s)

private theorem signedBasis_fixed_of_cycle_fixed {n : ℕ} (s : SignedTripleIndex n)
    (p : Perm (Fin n))
    (h : (cycleOfOrderedTriple (tripleIndexOrder s)).conjugate p =
      cycleOfOrderedTriple (tripleIndexOrder s)) :
    signedTripleIndexRelabel s p = s ∧
      signedTripleRepresentation n p (signedTripleBasis n s) = signedTripleBasis n s := by
  obtain ⟨q,hq,ha⟩ := signedTripleBasis_relabel p s
  have hs : signedTripleIndexRelabel s p = s := by
    apply Subtype.ext
    have he := congrArg (fun x : AlternatingThreeCycles n => x.support.val) h
    change (p * (cycleOfOrderedTriple (tripleIndexOrder s)).val.val * p⁻¹).support = _ at he
    rw [support_conj] at he
    change (cycleOfOrderedTriple (tripleIndexOrder s)).support.val.map p.toEmbedding =
      (cycleOfOrderedTriple (tripleIndexOrder s)).support.val at he
    rw [canonical_cycle_support] at he
    exact he
  rw [hs] at hq ha
  have he := (cycleOfOrdered_conjugate (tripleIndexOrder s) p).symm.trans h
  rw [← hq, cycleOfOrdered_reindex] at he
  have hq' : sign q = 1 := by
    by_contra hn
    rw [ite_eq_right hn] at he
    exact cycle_ne_reverse _ he.symm
  exact ⟨hs,by simpa [hq'] using ha⟩

private theorem signedBasis_neg_of_cycle_reverse {n : ℕ} (s : SignedTripleIndex n)
    (p : Perm (Fin n))
    (h : (cycleOfOrderedTriple (tripleIndexOrder s)).conjugate p =
      (cycleOfOrderedTriple (tripleIndexOrder s)).reverse) :
    signedTripleIndexRelabel s p = s ∧
      signedTripleRepresentation n p (signedTripleBasis n s) = -signedTripleBasis n s := by
  obtain ⟨q,hq,ha⟩ := signedTripleBasis_relabel p s
  have hs : signedTripleIndexRelabel s p = s := by
    apply Subtype.ext
    have he := congrArg (fun x : AlternatingThreeCycles n => x.support.val) h
    change (p * (cycleOfOrderedTriple (tripleIndexOrder s)).val.val * p⁻¹).support =
      ((cycleOfOrderedTriple (tripleIndexOrder s)).val.val⁻¹).support at he
    rw [support_conj,support_inv] at he
    change (cycleOfOrderedTriple (tripleIndexOrder s)).support.val.map p.toEmbedding =
      (cycleOfOrderedTriple (tripleIndexOrder s)).support.val at he
    rw [canonical_cycle_support] at he
    exact he
  rw [hs] at hq ha
  have he := (cycleOfOrdered_conjugate (tripleIndexOrder s) p).symm.trans h
  rw [← hq, cycleOfOrdered_reindex] at he
  have hq' := (Int.units_eq_one_or (sign q)).resolve_left (by
    intro hp
    rw [ite_eq_left hp] at he
    exact cycle_ne_reverse _ he)
  exact ⟨hs,by simpa [hq',Units.smul_def] using ha⟩

private theorem signed_entry_zero_of_overlap_le_one {n : ℕ} (hn : 8 ≤ n)
    (T : Module.End ℂ (SignedTriplesSpace n))
    (hT : ∀ p : AltGroup n, T.comp (signedTripleRepresentation n p.val) =
      (signedTripleRepresentation n p.val).comp T)
    (s t : SignedTripleIndex n) (h : (s.val ∩ t.val).card ≤ 1) :
    signedEntry s t T = 0 := by
  have hh : ((cycleOfOrderedTriple (tripleIndexOrder s)).support.val ∩
      (cycleOfOrderedTriple (tripleIndexOrder t)).support.val).card ≤ 1 := by
    rwa [canonical_cycle_support,canonical_cycle_support]
  obtain ⟨p,hp₁,hp₂⟩ := alternatingTriple_signed_orthogonality_permutation hn _ _ hh
  obtain ⟨hs,hs'⟩ := signedBasis_fixed_of_cycle_fixed s p.val hp₁
  obtain ⟨ht,ht'⟩ := signedBasis_neg_of_cycle_reverse t p.val hp₂
  have he := entry_relabel T p (hT p) s t (a := 1) (b := -1)
    (by rwa [hs,one_smul]) (by rw [ht]; exact ht'.trans (neg_one_smul ℂ _).symm)
  rw [hs,ht,one_mul,neg_one_mul] at he
  linear_combination -he / 2

/-- The signed triple commutant for the actual alternating group has
dimension at most two. -/
theorem finrank_signedTriple_alternating_commutant_le_two {n : ℕ} (hn : 8 ≤ n) :
    finrank ℂ (commutant ((signedTripleRepresentation n).comp (alternatingGroup (Fin n)).subtype)) ≤ 2 := by
  classical
  let ρ := (signedTripleRepresentation n).comp (alternatingGroup (Fin n)).subtype
  let C := commutant ρ
  let occurs (i : Fin 2) := ∃ s t : SignedTripleIndex n, (s.val ∩ t.val).card = i.val + 2
  let sample (i : Fin 2) : Module.End ℂ (SignedTriplesSpace n) →ₗ[ℂ] ℂ :=
    if h : occurs i then signedEntry h.choose h.choose_spec.choose else 0
  let F : C →ₗ[ℂ] (Fin 2 → ℂ) := (LinearMap.pi sample).comp C.subtype
  have hFi : Function.Injective F := by
    intro L R hEq
    apply Subtype.ext
    have hCom (T : C) (p : AltGroup n) :
        T.val.comp (signedTripleRepresentation n p.val) =
          (signedTripleRepresentation n p.val).comp T.val :=
      (mem_commutant_iff ρ T.val).mp T.property p
    have hEntries (s t : SignedTripleIndex n) : signedEntry s t L.val = signedEntry s t R.val := by
      by_cases hsmall : (s.val ∩ t.val).card ≤ 1
      · rw [signed_entry_zero_of_overlap_le_one hn L.val (hCom L) s t hsmall,
          signed_entry_zero_of_overlap_le_one hn R.val (hCom R) s t hsmall]
      let i : Fin 2 := ⟨(s.val ∩ t.val).card - 2, by
        have hle : (s.val ∩ t.val).card ≤ s.val.card := card_le_card inter_subset_left
        rw [s.prop] at hle
        omega⟩
      have hi : (s.val ∩ t.val).card = i.val + 2 := by
        dsimp only [i]
        omega
      have he : occurs i := ⟨s,t,hi⟩
      obtain ⟨p,hp₁,hp₂⟩ := alternatingTriple_pair_orbit hn
        ⟨he.choose.val,he.choose.prop⟩ ⟨he.choose_spec.choose.val,he.choose_spec.choose.prop⟩
        ⟨s.val,s.prop⟩ ⟨t.val,t.prop⟩ (he.choose_spec.choose_spec.trans hi.symm)
      have hs : signedTripleIndexRelabel he.choose p.val = s := Subtype.ext hp₁
      have ht : signedTripleIndexRelabel he.choose_spec.choose p.val = t := Subtype.ext hp₂
      obtain ⟨a,-,ha⟩ := basis_relabel_scalar p.val he.choose
      obtain ⟨b,hb,hb'⟩ := basis_relabel_scalar p.val he.choose_spec.choose
      have hL := entry_relabel L.val p (hCom L p) _ _ ha hb'
      have hR := entry_relabel R.val p (hCom R p) _ _ ha hb'
      rw [hs,ht] at hL hR
      have hsamp := congrFun hEq i
      change (sample i) L.val = (sample i) R.val at hsamp
      rw [show sample i = signedEntry he.choose he.choose_spec.choose from dite_eq_left he] at hsamp
      have hb0 : b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
      apply mul_left_cancel₀ hb0
      exact hL.trans ((congrArg (a * ·) hsamp).trans hR.symm)
    apply (signedTripleBasis n).ext
    intro t
    apply (signedTripleBasis n).repr.injective
    ext s
    exact hEntries s t
  have h := LinearMap.finrank_le_finrank_of_injective hFi
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using h

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
