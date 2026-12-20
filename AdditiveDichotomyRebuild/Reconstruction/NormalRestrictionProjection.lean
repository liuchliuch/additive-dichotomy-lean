import AdditiveDichotomyRebuild.Reconstruction.NormalRestrictionChain
import AdditiveDichotomyRebuild.Reconstruction.NormalSumIdentification
import AdditiveDichotomyRebuild.Reconstruction.IsotypicClassAction
import AdditiveDichotomyRebuild.Reconstruction.IntertwinerSimple

/-!
# Detecting simple constituents by projection onto orbit factors

Projections from a direct-sum decomposition into translates identify every
simple constituent of the restriction with a translated factor. For a
finite-dimensional irreducible representation of `G` and a normal subgroup `H`,
the action of `G` on the isomorphism classes of simple `H`-constituents is
transitive.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport
open IntertwinerTransport IsotypicConstituentBridge IsotypicClassAction
variable {K G V U : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

/-- Ambient simplicity implies simplicity of the actual restricted action. -/
theorem restricted_simple (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (P : Submodule K V) (hP : IsSimpleInvariant ρ H P) :
    invariantSimple (restrictedAction ρ H P hP.1) := by
  intro S hS
  have hi : IsInvariant ρ H (S.map P.subtype) := by
    intro h hh y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨restrictedAction ρ H P hP.1 ⟨h, hh⟩ x,
      hS ⟨h, hh⟩ x hx, rfl⟩
  have hle : S.map P.subtype ≤ P := by
    rintro y ⟨x, hx, rfl⟩
    exact x.property
  rcases hP.2.2 _ hi hle with hz | ht
  · left
    apply le_antisymm _ bot_le
    intro x hx
    have hm : (x : V) ∈ S.map P.subtype := ⟨x, hx, rfl⟩
    rw [hz] at hm
    change x = 0
    apply Subtype.ext
    exact hm
  · right
    apply top_unique
    intro x hx
    have hm : (x : V) ∈ S.map P.subtype := by rw [ht]; exact x.property
    obtain ⟨y, hy, he⟩ := hm
    have : y = x := Subtype.ext he
    simpa [this] using hy

/-- Recursive coordinate detection on the actual nested external product. -/
theorem orbitFactors_nonzero_projection
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hn : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (P : Submodule K V) (hP : IsInvariant ρ H P)
    (a : H → Module.End K U) (gs : List G)
    (f : U →ₗ[K] OrbitFactors ρ P gs) (hf : f ≠ 0)
    (he : ∀ h x, f (a h x) = orbitFactorAction ρ H hn P hP h gs (f x)) :
    ∃ g ∈ gs, ∃ p : homSpace a
      (restrictedAction ρ H (translate ρ g P) (invariant_translate ρ H hn P hP g)),
      p.val ≠ 0 := by
  induction gs with
  | nil =>
    exfalso
    apply hf
    ext x
    apply Subtype.ext
    exact (f x).property
  | cons g gs ih =>
    let p : U →ₗ[K] translate ρ g P := (LinearMap.fst K _ _).comp f
    by_cases hp : p = 0
    · let q : U →ₗ[K] OrbitFactors ρ P gs := (LinearMap.snd K _ _).comp f
      have hq : q ≠ 0 := by
        intro hq
        apply hf
        ext x
        apply Prod.ext
        · exact congrArg (fun l : U →ₗ[K] translate ρ g P => l x) hp
        · exact congrArg (fun l : U →ₗ[K] OrbitFactors ρ P gs => l x) hq
      obtain ⟨k, hk, t, ht⟩ := ih q hq (fun h x => congrArg Prod.snd (he h x))
      exact ⟨k, List.mem_cons_of_mem g hk, t, ht⟩
    · exact ⟨g, List.mem_cons_self, ⟨p, fun h x => congrArg Prod.fst (he h x)⟩, hp⟩

/-- Embed a genuine invariant subspace into the constructed orbit factors.
The map is the inverse sum equivalence followed by the second projection. -/
theorem constituent_embedding_in_orbitFactors
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hn : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (P : Submodule K V) (hP : IsInvariant ρ H P)
    (Q : Submodule K V) (hQ : IsInvariant ρ H Q) (hQ0 : Q ≠ ⊥)
    (gs : List G) (hc : OrbitDirectChain ρ P ⊥ gs ⊤) :
    ∃ f : Q →ₗ[K] OrbitFactors ρ P gs, f ≠ 0 ∧
      ∀ h x, f (restrictedAction ρ H Q hQ h x) =
        orbitFactorAction ρ H hn P hP h gs (f x) := by
  have hb : IsInvariant ρ H (⊥ : Submodule K V) := by
    intro h hh x hx
    have : x = 0 := hx
    simp [this]
  obtain ⟨e, he⟩ := orbitDirectChain_external_equiv_equivariant
    ρ H hn P ⊥ ⊤ hP hb gs hc
  let incl : Q →ₗ[K] (⊤ : Submodule K V) :=
    { toFun := fun x => ⟨x.val, Submodule.mem_top⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let t := e.symm.toLinearMap.comp incl
  let f : Q →ₗ[K] OrbitFactors ρ P gs := (LinearMap.snd K _ _).comp t
  have hrecover (x : Q) : e (t x) = incl x := e.apply_symm_apply _
  refine ⟨f, ?_, ?_⟩
  · intro hf
    apply hQ0
    apply le_antisymm _ bot_le
    intro y hy
    let x : Q := ⟨y, hy⟩
    have hz : t x = 0 := by
      apply Prod.ext
      · apply Subtype.ext
        exact (t x).1.property
      · exact congrArg (fun l : Q →ₗ[K] OrbitFactors ρ P gs => l x) hf
    have hh := hrecover x
    rw [hz, map_zero] at hh
    exact (congrArg (fun z : (⊤ : Submodule K V) => z.val) hh).symm
  · intro h x
    have ht : t (restrictedAction ρ H Q hQ h x) =
        (restrictedAction ρ H ⊥ hb h (t x).1,
          orbitFactorAction ρ H hn P hP h gs (t x).2) := by
      apply e.injective
      apply Subtype.ext
      rw [hrecover]
      rw [he]
      rw [hrecover]
      rfl
    exact congrArg Prod.snd ht

/-- Every actual simple normal constituent is isomorphic to a translated
factor in the finite direct chain. This is coverage, not classification. -/
theorem every_constituent_iso_orbit_factor
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hn : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (P Q : Submodule K V) (hP : IsSimpleInvariant ρ H P)
    (hQ : IsSimpleInvariant ρ H Q)
    (gs : List G) (hc : OrbitDirectChain ρ P ⊥ gs ⊤) :
    ∃ g ∈ gs, ∃ e : Q ≃ₗ[K] translate ρ g P,
      ∀ h x, e (restrictedAction ρ H Q hQ.1 h x) =
        restrictedAction ρ H (translate ρ g P)
          (invariant_translate ρ H hn P hP.1 g) h (e x) := by
  obtain ⟨f, hf, he⟩ := constituent_embedding_in_orbitFactors
    ρ H hn P hP.1 Q hQ.1 hQ.2.1 gs hc
  obtain ⟨g, hg, p, hp⟩ := orbitFactors_nonzero_projection
    ρ H hn P hP.1 (restrictedAction ρ H Q hQ.1) gs f hf he
  let a := restrictedAction ρ H Q hQ.1
  let b := restrictedAction ρ H (translate ρ g P)
    (invariant_translate ρ H hn P hP.1 g)
  have ha : invariantSimple a := restricted_simple ρ H Q hQ
  have hb : invariantSimple b := restricted_simple ρ H _ (simple_translate ρ H hn P hP g)
  exact ⟨g, hg, nonzeroIntertwinerEquiv a b ha hb p hp,
    nonzeroIntertwinerEquiv_equivariant a b ha hb p hp⟩

/-- Conjugation acts transitively on actual equivariant isomorphism classes.
The finite decomposition is derived for the chosen source constituent. -/
theorem actual_classes_transitive [FiniteDimensional K V]
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hn : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (hirr : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule K V))
    (c d : ActualClass ρ H) :
    ∃ g : G, classMap ρ H hn g c = d := by
  refine Quotient.inductionOn₂ c d ?_
  intro P Q
  obtain ⟨gs, hc⟩ := exists_finite_orbit_direct_chain_from_bot
    ρ H hn hirr P.val P.property
  obtain ⟨g, hg, e, he⟩ := every_constituent_iso_orbit_factor
    ρ H hn P.val Q.val P.property Q.property gs hc
  refine ⟨g, ?_⟩
  change classOf ρ H (IsotypicConjugation.translated ρ H hn P g) = classOf ρ H Q
  symm
  apply Quotient.sound
  exact ⟨e, he⟩

end AdditiveDichotomyRebuild.NormalInvariantTransport
