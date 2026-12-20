import AdditiveDichotomyRebuild.NativeBinaryQuadraticLevels
import CFSG.ClassicalGroups.Orthogonal.Models

/-! The actual two nonzero quadratic orbits rule out a plus/minus Pauli graph.
An equal-type graph preserves the quadratic refinements and their polar forms. -/
namespace AdditiveDichotomyRebuild.NativeParityOrthogonalGraphMixed

open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open NativeBinaryQuadraticLevels QuadraticMap

noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

theorem map_polar_of_map_quadratic {Q : QuadraticForm (ZMod 2) V} {Q' : QuadraticForm (ZMod 2) W}
    (e : V ≃ₗ[ZMod 2] W) (he : ∀ x, Q' (e x) = Q x) (x y : V) :
    polar Q' (e x) (e y) = polar Q x y := by
  simp only [polar, ← map_add, he]

private def pullPair {Q : QuadraticForm (ZMod 2) V} {Q' : QuadraticForm (ZMod 2) W}
    (e : V ≃ₗ[ZMod 2] W) (he : ∀ x, Q' (e x) = Q x) (P : HypPair Q') : HypPair Q where
  e := e.symm P.e
  f := e.symm P.f
  Q_e := by rw [← he, e.apply_symm_apply, P.Q_e]
  Q_f := by rw [← he, e.apply_symm_apply, P.Q_f]
  polar_ef := by
    rw [← map_polar_of_map_quadratic e he, e.apply_symm_apply, e.apply_symm_apply, P.polar_ef]

private theorem level_transitive_of_isometry {Q : QuadraticForm (ZMod 2) V}
    {Q' : QuadraticForm (ZMod 2) W} (e : V ≃ₗ[ZMod 2] W) (he : ∀ x, Q' (e x) = Q x)
    (hnd : (polarBilin Q').Nondegenerate) {P P' : HypPair Q'} (hP : P.Orth P')
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : Q x = Q y) :
    ∃ g ∈ elementaryGroup Q, g x = y := by
  have hQ : PolarNondeg Q := PolarNondeg.of_forall fun v hv => by
    apply e.injective
    rw [map_zero]
    apply eq_zero_of_polar_eq_zero hnd
    intro w
    obtain ⟨u,rfl⟩ := e.surjective w
    rw [map_polar_of_map_quadratic e he, hv]
  have hp : (pullPair e he P).Orth (pullPair e he P') := by
    constructor <;> simp only [pullPair, ← map_polar_of_map_quadratic e he, e.apply_symm_apply]
    exacts [hP.ee,hP.ef,hP.fe,hP.ff]
  exact exists_mem_elementaryGroup_apply_eq hQ hp hx hy hxy

theorem level_transitive {ε : Bool} {k : ℕ} (hk : 2 ≤ k)
    {Q : QuadraticForm (ZMod 2) V} (hQ : IsStdSpace ε Q (k+1))
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : Q x = Q y) :
    ∃ g ∈ elementaryGroup Q, g x = y := by
  cases ε
  · obtain ⟨e,he⟩ := hQ
    let i : Fin ((k+1)-1) := ⟨0,by omega⟩
    let j : Fin ((k+1)-1) := ⟨1,by omega⟩
    have hij : i ≠ j := by
      intro h
      have := congrArg Fin.val h
      simp [i,j] at this
    exact level_transitive_of_isometry e he
      (nondegenerate_polarBilin_quadMinus (k+1) (ZMod 2) (b := 1) (c := 1) (by decide))
      (minusPair_orth hij) hx hy hxy
  · obtain ⟨e,he⟩ := hQ
    let i : Fin (k+1) := ⟨0,by omega⟩
    let j : Fin (k+1) := ⟨1,by omega⟩
    have hij : i ≠ j := by
      intro h
      have := congrArg Fin.val h
      simp [i,j] at this
    exact level_transitive_of_isometry e he (nondegenerate_polarBilin_quadPlus (k+1) (ZMod 2))
      (plusPair_orth hij) hx hy hxy

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The actual finite nonzero level through a vector. -/
def level (Q : QuadraticForm (ZMod 2) V) (v : V) : Finset V :=
  if Q v = 0 then singular Q else nonsingular Q

theorem mem_level {Q : QuadraticForm (ZMod 2) V} {v u : V} :
    u ∈ level Q v ↔ u ≠ 0 ∧ Q u = Q v := by
  by_cases hv : Q v = 0
  · simp [level,hv,singular]
  · have hv' : Q v = 1 := (zero_or_one_zmod (Q v)).resolve_left hv
    have h1 : Q u ≠ 0 ↔ Q u = 1 :=
      ⟨fun hn => (zero_or_one_zmod (Q u)).resolve_left hn,
        fun he => he ▸ one_ne_zero⟩
    have h2 : Q u = 1 → u ≠ 0 := by
      rintro he rfl
      simp at he
    rw [level, ite_eq_right hv]
    simp only [nonsingular,Finset.mem_filter,Finset.mem_univ,true_and,h1,hv']
    exact ⟨fun h => ⟨h2 h,h⟩, And.right⟩

variable {Q₁ : QuadraticForm (ZMod 2) V} {Q₂ : QuadraticForm (ZMod 2) W}
  {G₁ : Subgroup (V ≃ₗ[ZMod 2] V)} {G₂ : Subgroup (W ≃ₗ[ZMod 2] W)}

/-- Equivariance transports the two actual quadratic orbits, including
when a transitive level action has a natural unitary core. -/
theorem equivariant_level_card_of_transitive
    (ht₁ : ∀ x y : V, x ≠ 0 → y ≠ 0 → Q₁ x = Q₁ y → ∃ g : G₁, g.val x = y)
    (ht₂ : ∀ x y : W, x ≠ 0 → y ≠ 0 → Q₂ x = Q₂ y → ∃ g : G₂, g.val x = y)
    (hO₁ : G₁ ≤ TauCeti.QuadraticMap.orthogonalGroup Q₁)
    (hO₂ : G₂ ≤ TauCeti.QuadraticMap.orthogonalGroup Q₂)
    (f : G₁ ≃* G₂) (e : V ≃ₗ[ZMod 2] W)
    (he : ∀ (g : G₁) v, e (g.val v) = (f g).val (e v))
    (v : V) (hv : v ≠ 0) :
    (level Q₁ v).card = (level Q₂ (e v)).card := by
  have hev : e v ≠ 0 := fun h => hv (e.injective (h.trans (map_zero e).symm))
  have hmap : (level Q₁ v).map e.toEquiv.toEmbedding = level Q₂ (e v) := by
    ext w
    constructor
    · intro hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨hu0,huq⟩ := mem_level.mp hu
      obtain ⟨g,heq⟩ := ht₁ v u hv hu0 huq.symm
      apply mem_level.mpr
      refine ⟨fun h => hu0 (e.injective (h.trans (map_zero e).symm)),?_⟩
      change Q₂ (e u) = Q₂ (e v)
      rw [← heq,he]
      exact map_of_mem (hO₂ (f g).property) _
    · intro hw
      obtain ⟨hw0,hwq⟩ := mem_level.mp hw
      obtain ⟨g,heq⟩ := ht₂ (e v) w hev hw0 hwq.symm
      obtain ⟨g',hg'⟩ := f.surjective g
      refine Finset.mem_map.mpr ⟨g'.val v,mem_level.mpr ⟨?_,map_of_mem (hO₁ g'.property) _⟩,?_⟩
      · exact fun h => hv (g'.val.injective (h.trans (map_zero g'.val).symm))
      · change e (g'.val v) = w
        rw [he,hg']
        exact heq
  rw [← hmap, Finset.card_map]

/-- The orbit-cardinality obstruction applies to any actual
level-transitive plus/minus pair. -/
theorem no_mixed_equivariant_equiv_of_transitive {k : ℕ}
    (h₁ : IsStdSpace true Q₁ (k+1)) (h₂ : IsStdSpace false Q₂ (k+1))
    (ht₁ : ∀ x y : V, x ≠ 0 → y ≠ 0 → Q₁ x = Q₁ y → ∃ g : G₁, g.val x = y)
    (ht₂ : ∀ x y : W, x ≠ 0 → y ≠ 0 → Q₂ x = Q₂ y → ∃ g : G₂, g.val x = y)
    (hO₁ : G₁ ≤ TauCeti.QuadraticMap.orthogonalGroup Q₁)
    (hO₂ : G₂ ≤ TauCeti.QuadraticMap.orthogonalGroup Q₂)
    (f : G₁ ≃* G₂) (e : V ≃ₗ[ZMod 2] W)
    (he : ∀ (g : G₁) v, e (g.val v) = (f g).val (e v)) : False := by
  obtain ⟨hs₁,hn₁⟩ := level_cardinalities h₁
  obtain ⟨hs₂,hn₂⟩ := level_cardinalities h₂
  simp only [ite_true] at hn₁
  simp only [Bool.false_eq_true,ite_false] at hs₂ hn₂
  have hpow : (2:ℤ)^k < 2^(2*k+1) := pow_lt_pow_right₀ (by decide) (by omega)
  have hn : 0 < (nonsingular Q₁).card := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hn
  have hvq : Q₁ v ≠ 0 := by simpa [nonsingular] using hv
  have hv0 : v ≠ 0 := fun h => hvq (h ▸ map_zero Q₁)
  have hh := equivariant_level_card_of_transitive ht₁ ht₂ hO₁ hO₂ f e he v hv0
  have hpos : 0 < (2:ℤ)^k := by positivity
  by_cases heq : Q₂ (e v) = 0
  · simp only [level,hvq,heq,ite_false,ite_true] at hh
    omega
  · simp only [level,hvq,heq,ite_false] at hh
    omega

theorem map_quadratic_of_equivariant_equiv_of_transitive {ε : Bool} {k : ℕ}
    (h₁ : IsStdSpace ε Q₁ (k+1)) (h₂ : IsStdSpace ε Q₂ (k+1))
    (ht₁ : ∀ x y : V, x ≠ 0 → y ≠ 0 → Q₁ x = Q₁ y → ∃ g : G₁, g.val x = y)
    (ht₂ : ∀ x y : W, x ≠ 0 → y ≠ 0 → Q₂ x = Q₂ y → ∃ g : G₂, g.val x = y)
    (hO₁ : G₁ ≤ TauCeti.QuadraticMap.orthogonalGroup Q₁)
    (hO₂ : G₂ ≤ TauCeti.QuadraticMap.orthogonalGroup Q₂)
    (f : G₁ ≃* G₂) (e : V ≃ₗ[ZMod 2] W)
    (he : ∀ (g : G₁) v, e (g.val v) = (f g).val (e v)) (v : V) :
    Q₂ (e v) = Q₁ v := by
  by_cases hv : v = 0
  · simp [hv]
  have hh := equivariant_level_card_of_transitive ht₁ ht₂ hO₁ hO₂ f e he v hv
  obtain ⟨hs₁,hn₁⟩ := level_cardinalities h₁
  obtain ⟨hs₂,hn₂⟩ := level_cardinalities h₂
  have hpos : 0 < (2:ℤ)^k := by positivity
  rcases zero_or_one_zmod (Q₁ v) with hq | hq <;>
    rcases zero_or_one_zmod (Q₂ (e v)) with hr | hr <;>
    simp only [level,hq,hr,zero_ne_one,one_ne_zero,ite_true,ite_false] at hh ⊢
  · cases ε <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hs₁ hn₂ <;> omega
  · cases ε <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hn₁ hs₂ <;> omega


theorem equivariant_level_card {ε₁ ε₂ : Bool} {k : ℕ} (hk : 2 ≤ k)
    (h₁ : IsStdSpace ε₁ Q₁ (k+1)) (h₂ : IsStdSpace ε₂ Q₂ (k+1))
    (hΩ₁ : elementaryGroup Q₁ ≤ G₁) (hΩ₂ : elementaryGroup Q₂ ≤ G₂)
    (hO₁ : G₁ ≤ TauCeti.QuadraticMap.orthogonalGroup Q₁)
    (hO₂ : G₂ ≤ TauCeti.QuadraticMap.orthogonalGroup Q₂)
    (f : G₁ ≃* G₂) (e : V ≃ₗ[ZMod 2] W)
    (he : ∀ (g : G₁) v, e (g.val v) = (f g).val (e v))
    (v : V) (hv : v ≠ 0) :
    (level Q₁ v).card = (level Q₂ (e v)).card :=
  equivariant_level_card_of_transitive
    (fun _ _ hx hy hxy => by
      obtain ⟨g,hg,heq⟩ := level_transitive hk h₁ hx hy hxy
      exact ⟨⟨g,hΩ₁ hg⟩,heq⟩)
    (fun _ _ hx hy hxy => by
      obtain ⟨g,hg,heq⟩ := level_transitive hk h₂ hx hy hxy
      exact ⟨⟨g,hΩ₂ hg⟩,heq⟩)
    hO₁ hO₂ f e he v hv

theorem no_mixed_equivariant_equiv {k : ℕ} (hk : 2 ≤ k)
    (h₁ : IsStdSpace true Q₁ (k+1)) (h₂ : IsStdSpace false Q₂ (k+1))
    (hΩ₁ : elementaryGroup Q₁ ≤ G₁) (hΩ₂ : elementaryGroup Q₂ ≤ G₂)
    (hO₁ : G₁ ≤ TauCeti.QuadraticMap.orthogonalGroup Q₁)
    (hO₂ : G₂ ≤ TauCeti.QuadraticMap.orthogonalGroup Q₂)
    (f : G₁ ≃* G₂) (e : V ≃ₗ[ZMod 2] W)
    (he : ∀ (g : G₁) v, e (g.val v) = (f g).val (e v)) : False :=
  no_mixed_equivariant_equiv_of_transitive h₁ h₂
    (fun _ _ hx hy hxy => by
      obtain ⟨g,hg,heq⟩ := level_transitive hk h₁ hx hy hxy
      exact ⟨⟨g,hΩ₁ hg⟩,heq⟩)
    (fun _ _ hx hy hxy => by
      obtain ⟨g,hg,heq⟩ := level_transitive hk h₂ hx hy hxy
      exact ⟨⟨g,hΩ₂ hg⟩,heq⟩)
    hO₁ hO₂ f e he

theorem map_quadratic_of_equivariant_equiv {ε : Bool} {k : ℕ} (hk : 2 ≤ k)
    (h₁ : IsStdSpace ε Q₁ (k+1)) (h₂ : IsStdSpace ε Q₂ (k+1))
    (hΩ₁ : elementaryGroup Q₁ ≤ G₁) (hΩ₂ : elementaryGroup Q₂ ≤ G₂)
    (hO₁ : G₁ ≤ TauCeti.QuadraticMap.orthogonalGroup Q₁)
    (hO₂ : G₂ ≤ TauCeti.QuadraticMap.orthogonalGroup Q₂)
    (f : G₁ ≃* G₂) (e : V ≃ₗ[ZMod 2] W)
    (he : ∀ (g : G₁) v, e (g.val v) = (f g).val (e v)) (v : V) :
    Q₂ (e v) = Q₁ v :=
  map_quadratic_of_equivariant_equiv_of_transitive h₁ h₂
    (fun _ _ hx hy hxy => by
      obtain ⟨g,hg,heq⟩ := level_transitive hk h₁ hx hy hxy
      exact ⟨⟨g,hΩ₁ hg⟩,heq⟩)
    (fun _ _ hx hy hxy => by
      obtain ⟨g,hg,heq⟩ := level_transitive hk h₂ hx hy hxy
      exact ⟨⟨g,hΩ₂ hg⟩,heq⟩)
    hO₁ hO₂ f e he v


end
end AdditiveDichotomyRebuild.NativeParityOrthogonalGraphMixed
