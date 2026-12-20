import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingTripleSeparation

/-! Two pairs of unordered three-element supports are in the same
actual alternating orbit exactly when their intersection sizes agree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv Equiv.Perm Finset

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def profile {n : ℕ} (s t : Finset (Fin n)) (x : Fin n) : Bool × Bool :=
  (decide (x ∈ s), decide (x ∈ t))

private def profilePart {n : ℕ} (s t : Finset (Fin n)) : Bool × Bool → Finset (Fin n)
  | (false, false) => (s ∪ t)ᶜ
  | (false, true) => t \ s
  | (true, false) => s \ t
  | (true, true) => s ∩ t

private theorem mem_profilePart {n : ℕ} (s t : Finset (Fin n)) (x : Fin n) (c : Bool × Bool) :
    x ∈ profilePart s t c ↔ profile s t x = c := by
  obtain ⟨u,v⟩ := c
  cases u <;> cases v <;> simp [profilePart, profile, Prod.ext_iff, and_comm, not_or]

private theorem card_profilePart {n : ℕ} (s t u v : AlternatingTriples n)
    (h : (s.val ∩ t.val).card = (u.val ∩ v.val).card) (c : Bool × Bool) :
    (profilePart s.val t.val c).card = (profilePart u.val v.val c).card := by
  have hsum := card_union_add_card_inter s.val t.val
  have hsum' := card_union_add_card_inter u.val v.val
  rw [s.property, t.property] at hsum
  rw [u.property, v.property] at hsum'
  have hU : (s.val ∪ t.val).card = (u.val ∪ v.val).card := by omega
  obtain ⟨a,b⟩ := c
  have h' : (t.val ∩ s.val).card = (v.val ∩ u.val).card := by
    rw [inter_comm t.val s.val, inter_comm v.val u.val]
    exact h
  cases a <;> cases b
  · change ((s.val ∪ t.val)ᶜ).card = ((u.val ∪ v.val)ᶜ).card
    rw [Finset.card_compl, Finset.card_compl, hU]
  all_goals simp only [profilePart, Finset.card_sdiff, s.property, t.property,
    u.property, v.property, h, h']

private theorem exists_perm_same_profile {n : ℕ} (s t u v : AlternatingTriples n)
    (h : (s.val ∩ t.val).card = (u.val ∩ v.val).card) :
    ∃ p : Perm (Fin n), ∀ x, profile u.val v.val (p x) = profile s.val t.val x := by
  let e₁ (c : Bool × Bool) : {x : Fin n // profile s.val t.val x = c} ≃ profilePart s.val t.val c :=
    ⟨fun x => ⟨x.val, (mem_profilePart _ _ _ _).mpr x.property⟩,
     fun x => ⟨x.val, (mem_profilePart _ _ _ _).mp x.property⟩, fun _ => rfl, fun _ => rfl⟩
  let e₂ (c : Bool × Bool) : {x : Fin n // profile u.val v.val x = c} ≃ profilePart u.val v.val c :=
    ⟨fun x => ⟨x.val, (mem_profilePart _ _ _ _).mpr x.property⟩,
     fun x => ⟨x.val, (mem_profilePart _ _ _ _).mp x.property⟩, fun _ => rfl, fun _ => rfl⟩
  let f (c : Bool × Bool) : {x : Fin n // profile s.val t.val x = c} ≃
      {x : Fin n // profile u.val v.val x = c} :=
    (e₁ c).trans ((Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe]
      exact card_profilePart s t u v h c)).trans (e₂ c).symm)
  exact ⟨Equiv.ofFiberEquiv f, Equiv.ofFiberEquiv_map f⟩

private theorem swap_outside_preserves_profile {n : ℕ} (s t : Finset (Fin n))
    {a b : Fin n} (ha : a ∉ s ∪ t) (hb : b ∉ s ∪ t) (x : Fin n) :
    profile s t (swap a b x) = profile s t x := by
  have has : a ∉ s := fun h => ha (mem_union_left _ h)
  have hat : a ∉ t := fun h => ha (mem_union_right _ h)
  have hbs : b ∉ s := fun h => hb (mem_union_left _ h)
  have hbt : b ∉ t := fun h => hb (mem_union_right _ h)
  by_cases hx : x = a
  · subst x
    simp [profile, has, hat, hbs, hbt]
  by_cases hy : x = b
  · subst x
    simp [profile, has, hat, hbs, hbt]
  rw [swap_apply_of_ne_of_ne hx hy]

/-- The actual alternating group is transitive on ordered pairs of
three-element sets with each fixed intersection size. -/
theorem alternatingTriple_pair_orbit {n : ℕ} (hn : 8 ≤ n) (s t u v : AlternatingTriples n)
    (h : (s.val ∩ t.val).card = (u.val ∩ v.val).card) :
    ∃ p : AltGroup n, s.val.map p.val.toEmbedding = u.val ∧ t.val.map p.val.toEmbedding = v.val := by
  obtain ⟨q,hq⟩ := exists_perm_same_profile s t u v h
  have he : ∃ p : AltGroup n, ∀ x, profile u.val v.val (p.val x) = profile s.val t.val x := by
    rcases Int.units_eq_one_or (sign q) with hsign | hsign
    · exact ⟨⟨q, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩, hq⟩
    · have hu : (u.val ∪ v.val).card ≤ 6 := (card_union_le _ _).trans (by
        rw [u.property, v.property])
      obtain ⟨a,b,ha,hb,hab⟩ := CFSG.Alternating.Multipliers.exists_pair_notMem (u.val ∪ v.val) (by omega)
      let p := swap a b * q
      have hp : p ∈ alternatingGroup (Fin n) := by
        apply Equiv.Perm.mem_alternatingGroup.mpr
        simp [p, sign_swap hab, hsign]
      refine ⟨⟨p,hp⟩, fun x => ?_⟩
      exact (swap_outside_preserves_profile _ _ ha hb (q x)).trans (hq x)
  obtain ⟨p,hp⟩ := he
  refine ⟨p, ?_, ?_⟩
  · ext x
    rw [Finset.mem_map_equiv]
    have he := congrArg Prod.fst (hp (p.val.symm x))
    simpa [profile] using he.symm
  · ext x
    rw [Finset.mem_map_equiv]
    have he := congrArg Prod.snd (hp (p.val.symm x))
    simpa [profile] using he.symm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
