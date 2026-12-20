import AdditiveDichotomyRebuild.NativeCharacteristicPCore

/-! Dimension bounds for binary modules of an extension by a normal
2-subgroup. Odd-order elements detect nontrivial action on the fixed
submodule or on its quotient. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockModuleBounds

open NativeCharacteristicPCore Representation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Binary := ZMod 2

def Sees {G V : Type} [Group G] [AddCommGroup V] [Module Binary V]
    (ρ : Representation Binary G V) (g : G) : Prop :=
  ∃ v, ρ g v ≠ v

theorem not_sees_iff {G V : Type} [Group G] [AddCommGroup V] [Module Binary V]
    {ρ : Representation Binary G V} {g : G} : ¬ Sees ρ g ↔ ρ g = 1 := by
  classical
  simp only [Sees, not_exists, not_not]
  exact ⟨fun h => LinearMap.ext h, fun h v => by rw [h]; rfl⟩

structure CoreDegreeBounds (S : Type) [Group S] (m : ℕ) : Prop where
  single {V : Type} [AddCommGroup V] [Module Binary V] [FiniteDimensional Binary V]
    (ρ : Representation Binary S V) (h : ∃ g, Sees ρ g) : m ≤ Module.finrank Binary V
  product {V : Type} [AddCommGroup V] [Module Binary V] [FiniteDimensional Binary V]
    (ρ : Representation Binary (S × S) V) (hl : ∃ g : S, Sees ρ (g,1))
    (hr : ∃ g : S, Sees ρ (1,g)) : 2*m ≤ Module.finrank Binary V

theorem sees_sub_or_quot {G V : Type} [Group G] [AddCommGroup V] [Module Binary V]
    {ρ : Representation Binary G V} (W : Subrepresentation ρ) {g : G} {k : ℕ}
    (hk : Odd k) (hg : g^k = 1) (h : Sees ρ g) :
    Sees W.toRepresentation g ∨ Sees W.quotient g := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨hf, hq⟩ := hn
  have hf' := not_sees_iff.mp hf
  have hq' := not_sees_iff.mp hq
  have hw (v : V) : ρ g v-v ∈ W.toSubmodule := by
    rw [← Submodule.Quotient.mk_eq_zero (p := W.toSubmodule)]
    change W.toSubmodule.mkQ (ρ g v-v) = 0
    rw [map_sub, sub_eq_zero]
    exact (W.quotient_apply_mk g v).symm.trans (by rw [hq']; rfl)
  have he (v : V) : ρ g (ρ g v-v) = ρ g v-v := by
    let w : W.toSubmodule := ⟨ρ g v-v,hw v⟩
    have hfix : W.toRepresentation g w = w := by rw [hf']; rfl
    exact congrArg Subtype.val hfix
  have htwo (v : V) : v+v = 0 := by
    rw [← two_smul Binary, show (2:Binary) = 0 by decide, zero_smul]
  have hs : (ρ g)^2 = 1 := by
    ext v
    change ρ g (ρ g v) = v
    calc
      ρ g (ρ g v) = ρ g (ρ g v-v) + ρ g v := by rw [← map_add, sub_add_cancel]
      _ = v := by
        rw [he, sub_add_eq_add_sub, htwo, zero_sub]
        exact neg_eq_of_add_eq_zero_left (htwo v)
  obtain ⟨l,hl⟩ := hk
  have hf1 : ρ g = 1 := by
    have hp : (ρ g)^k = 1 := by rw [← map_pow, hg, map_one]
    rw [show k = 2*l+1 by omega, pow_succ, pow_mul, hs, one_pow, one_mul] at hp
    exact hp
  exact (not_sees_iff.mpr hf1) h

variable {T S : Type} [Group T] [Group S]
    (q : T →* S) (hq : Function.Surjective q)
    (hp : IsPGroup 2 (q.prodMap q).ker)

abbrev coreProjection := q.prodMap q

include hq in
theorem coreProjection_surjective : Function.Surjective (coreProjection q) := by
  rintro ⟨s,t⟩
  obtain ⟨x,rfl⟩ := hq s
  obtain ⟨y,rfl⟩ := hq t
  exact ⟨(x,y), rfl⟩

variable {V : Type} [AddCommGroup V] [Module Binary V]

def descend (ρ : Representation Binary (T × T) V)
    (h : (coreProjection q).ker ≤ ρ.ker) : Representation Binary (S × S) V :=
  (QuotientGroup.lift _ ρ h).comp
    (QuotientGroup.quotientKerEquivOfSurjective (coreProjection q)
      (coreProjection_surjective q hq)).symm.toMonoidHom

@[simp] theorem descend_apply (ρ : Representation Binary (T × T) V)
    (h : (coreProjection q).ker ≤ ρ.ker) (x : T × T) :
    descend q hq ρ h (coreProjection q x) = ρ x := by
  let e := QuotientGroup.quotientKerEquivOfSurjective (coreProjection q)
    (coreProjection_surjective q hq)
  have he : e (QuotientGroup.mk x) = coreProjection q x := rfl
  change QuotientGroup.lift _ ρ h (e.symm (coreProjection q x)) = ρ x
  rw [← he, e.symm_apply_apply, QuotientGroup.lift_mk]

def pauliFixed (ρ : Representation Binary (T × T) V) : Subrepresentation ρ :=
  normalFixedSubrepresentation ρ (coreProjection q).ker

theorem pauliFixed_kills (ρ : Representation Binary (T × T) V) :
    (coreProjection q).ker ≤ (pauliFixed q ρ).toRepresentation.ker := by
  intro g hg
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact v.property ⟨g,hg⟩

include hp in
theorem pauliFixed_finrank_pos [FiniteDimensional Binary V] [Nontrivial V]
    (ρ : Representation Binary (T × T) V) :
    0 < Module.finrank Binary (pauliFixed q ρ).toSubmodule := by
  let : Finite V := Cardinal.lt_aleph0_iff_finite.mp
    (cardinal_lt_aleph0_of_finiteDimensional Binary V)
  obtain ⟨v,hv,hfix⟩ := pGroup_exists_nonzero_fixed
    (ρ.comp (coreProjection q).ker.subtype) hp
  apply Nat.pos_of_ne_zero
  intro h0
  have hbot := Submodule.finrank_eq_zero.mp h0
  have hm : v ∈ (pauliFixed q ρ).toSubmodule := hfix
  rw [hbot] at hm
  exact hv hm

theorem pauliFixed_not_top (ρ : Representation Binary (T × T) V)
    (h : ¬ (coreProjection q).ker ≤ ρ.ker) : (pauliFixed q ρ).toSubmodule ≠ ⊤ := by
  intro ht
  apply h
  intro g hg
  apply LinearMap.ext
  intro v
  have hv : v ∈ (pauliFixed q ρ).toSubmodule := by rw [ht]; trivial
  exact hv ⟨g,hg⟩

theorem nontrivial_of_not_killed (ρ : Representation Binary (T × T) V)
    (h : ¬ (coreProjection q).ker ≤ ρ.ker) : Nontrivial V := by
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  apply h
  intro g _
  apply LinearMap.ext
  intro v
  exact hsub.elim _ _

include hq in
/-- Both dimension bounds when the normal 2-subgroup acts trivially. -/
theorem bounds_of_kills [FiniteDimensional Binary V] {m : ℕ} (D : CoreDegreeBounds S m)
    (ρ : Representation Binary (T × T) V) (h : (coreProjection q).ker ≤ ρ.ker) (x : T) :
    (Sees ρ (x,1) → m ≤ Module.finrank Binary V) ∧
    (Sees ρ (1,x) → m ≤ Module.finrank Binary V) ∧
    (Sees ρ (x,1) → Sees ρ (1,x) → 2*m ≤ Module.finrank Binary V) := by
  let σ := descend q hq ρ h
  have hl : Sees ρ (x,1) → Sees σ (q x,1) := by
    intro h
    have he : coreProjection q (x,1) = (q x,1) := by change (q x,q 1) = _; rw [map_one]
    simpa only [← he, Sees, σ, descend_apply] using h
  have hr : Sees ρ (1,x) → Sees σ (1,q x) := by
    intro h
    have he : coreProjection q (1,x) = (1,q x) := by change (q 1,q x) = _; rw [map_one]
    simpa only [← he, Sees, σ, descend_apply] using h
  exact ⟨fun h => D.single (σ.comp (MonoidHom.inl S S)) ⟨q x,hl h⟩,
    fun h => D.single (σ.comp (MonoidHom.inr S S)) ⟨q x,hr h⟩,
    fun h k => D.product σ ⟨q x,hl h⟩ ⟨q x,hr k⟩⟩

include q hq hp in
/-- The same bounds hold before factoring the normal two-subgroup out,
as long as visibility is detected by an actual odd-order element. -/
theorem bounds {m : ℕ} (D : CoreDegreeBounds S m)
    (x : T) {k : ℕ} (hk : Odd k) (hx : x^k = 1)
    [FiniteDimensional Binary V] (ρ : Representation Binary (T × T) V) :
    (Sees ρ (x,1) → m ≤ Module.finrank Binary V) ∧
    (Sees ρ (1,x) → m ≤ Module.finrank Binary V) ∧
    (Sees ρ (x,1) → Sees ρ (1,x) → 2*m ≤ Module.finrank Binary V) := by
  suffices H : ∀ (n : ℕ) {U : Type} [AddCommGroup U] [Module Binary U]
      [FiniteDimensional Binary U] (τ : Representation Binary (T × T) U),
      Module.finrank Binary U = n →
      (Sees τ (x,1) → m ≤ n) ∧ (Sees τ (1,x) → m ≤ n) ∧
      (Sees τ (x,1) → Sees τ (1,x) → 2*m ≤ n) by
    exact H _ ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ _ τ hn
    by_cases hkill : (coreProjection q).ker ≤ τ.ker
    · simpa only [hn] using bounds_of_kills q hq D τ hkill x
    let W := pauliFixed q τ
    let : Nontrivial U := nontrivial_of_not_killed q τ hkill
    have hW := pauliFixed_finrank_pos q hp τ
    have hadd := W.toSubmodule.finrank_quotient_add_finrank
    have hquot : Module.finrank Binary (U ⧸ W.toSubmodule) < n := by
      change 0 < Module.finrank Binary W.toSubmodule at hW
      omega
    have h₁ := bounds_of_kills q hq D W.toRepresentation (pauliFixed_kills q τ) x
    have h₂ := ih _ hquot W.quotient rfl
    have hl (h : Sees τ (x,1)) :=
      sees_sub_or_quot W hk (show (x,(1:T))^k = 1 from Prod.ext hx (one_pow k)) h
    have hr (h : Sees τ (1,x)) :=
      sees_sub_or_quot W hk (show ((1:T),x)^k = 1 from Prod.ext (one_pow k) hx) h
    refine ⟨fun h => ?_, fun h => ?_, fun hₗ hᵣ => ?_⟩
    · rcases hl h with h | h
      · have := h₁.1 h
        omega
      · have := h₂.1 h
        omega
    · rcases hr h with h | h
      · have := h₁.2.1 h
        omega
      · have := h₂.2.1 h
        omega
    · rcases hl hₗ with hₗ | hₗ <;> rcases hr hᵣ with hᵣ | hᵣ
      · have := h₁.2.2 hₗ hᵣ
        omega
      · have := h₁.1 hₗ
        have := h₂.2.1 hᵣ
        omega
      · have := h₂.1 hₗ
        have := h₁.2.1 hᵣ
        omega
      · have := h₂.2.2 hₗ hᵣ
        omega

include hq hp in
theorem kills_at_single_degree {m : ℕ} (D : CoreDegreeBounds S m)
    (x : T) {k : ℕ} (hk : Odd k) (hx : x^k = 1)
    [FiniteDimensional Binary V] (ρ : Representation Binary (T × T) V)
    (hd : Module.finrank Binary V ≤ m) (h : Sees ρ (x,1) ∨ Sees ρ (1,x)) :
    (coreProjection q).ker ≤ ρ.ker := by
  by_contra hkill
  let W := pauliFixed q ρ
  let : Nontrivial V := nontrivial_of_not_killed q ρ hkill
  have hW := pauliFixed_finrank_pos q hp ρ
  have hneq := pauliFixed_not_top q ρ hkill
  have hlt := Submodule.finrank_lt hneq
  have hadd := W.toSubmodule.finrank_quotient_add_finrank
  have h₁ := bounds_of_kills q hq D W.toRepresentation (pauliFixed_kills q ρ) x
  have h₂ := bounds q hq hp D x hk hx W.quotient
  change 0 < Module.finrank Binary W.toSubmodule at hW
  change Module.finrank Binary W.toSubmodule < Module.finrank Binary V at hlt
  rcases h with h | h
  · rcases sees_sub_or_quot W hk (show (x,(1:T))^k = 1 from Prod.ext hx (one_pow k)) h with h | h
    · have := h₁.1 h
      omega
    · have := h₂.1 h
      omega
  · rcases sees_sub_or_quot W hk (show ((1:T),x)^k = 1 from Prod.ext (one_pow k) hx) h with h | h
    · have := h₁.2.1 h
      omega
    · have := h₂.2.1 h
      omega

include hq in
theorem exists_odd_power_witness [Finite T] [Nontrivial S] [Finite S]
    (hc : Subgroup.center S = ⊥) :
    ∃ (x : T) (k : ℕ), Odd k ∧ x^k = 1 ∧ q x ≠ 1 := by
  have hn : ¬ IsPGroup 2 S := by
    intro H
    exact (ne_of_lt H.bot_lt_center) hc.symm
  have hex : ∃ y : S, ∀ r : ℕ, y^(2^r) ≠ 1 := by
    simpa only [isPGroup_iff_pow_pow_eq_one, not_forall, not_exists] using hn
  obtain ⟨y,hy⟩ := hex
  obtain ⟨t,ht⟩ := hq y
  have hfin : orderOf t ≠ 0 := (orderOf_pos t).ne'
  obtain ⟨r,k,hk,he⟩ := Nat.exists_eq_two_pow_mul_odd hfin
  refine ⟨t^(2^r),k,hk,?_,?_⟩
  · rw [← pow_mul, ← he, pow_orderOf_eq_one]
  · rw [map_pow, ht]
    exact hy r

end
end AdditiveDichotomyRebuild.NativePauliTwoBlockModuleBounds
