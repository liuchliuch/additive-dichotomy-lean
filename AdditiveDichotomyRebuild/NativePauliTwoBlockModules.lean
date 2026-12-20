import AdditiveDichotomyRebuild.NativePauliTwoBlockModuleBounds

/-! Two identical nontrivial extensions of a simple group by a normal
two-subgroup cannot act faithfully in twice the minimum core degree. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockModules

open NativeCharacteristicPCore NativePauliTwoBlockModuleBounds Representation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {T S V : Type} [Group T] [Group S] [AddCommGroup V] [Module Binary V]
  [FiniteDimensional Binary V]

omit [FiniteDimensional Binary V] in
private theorem quotient_diff_mem {ρ : Representation Binary (T × T) V}
    (W : Subrepresentation ρ) {g : T × T}
    (h : W.quotient g = 1) (v : V) : ρ g v-v ∈ W.toSubmodule := by
  rw [← Submodule.Quotient.mk_eq_zero (p := W.toSubmodule)]
  change W.toSubmodule.mkQ (ρ g v-v) = 0
  rw [map_sub, sub_eq_zero]
  exact (W.quotient_apply_mk g v).symm.trans (by rw [h]; rfl)

private theorem simple_action_eq_one [IsSimpleGroup S]
    {U : Type} [AddCommGroup U] [Module Binary U]
    (σ : Representation Binary S U) {x : S} (hx : x ≠ 1) (h : σ x = 1) : σ = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal σ.ker with hbot | htop
  · exfalso
    exact hx (Subgroup.mem_bot.mp (hbot ▸ (show x ∈ σ.ker from h)))
  · exact MonoidHom.ker_eq_top_iff.mp htop

private theorem no_left_fixed_at_single_degree (q : T →* S)
    (hq : Function.Surjective q) (hp : IsPGroup 2 (coreProjection q).ker)
    {m : ℕ} (D : CoreDegreeBounds S m)
    (x : T) {k : ℕ} (hk : Odd k) (hx : x^k = 1)
    (τ : Representation Binary (T × T) V) (hvis : Sees τ (x,1))
    (hd : Module.finrank Binary V ≤ m)
    (v : V) (hv : ∀ t : T, τ (t,1) v = v) : v = 0 := by
  let K := (MonoidHom.snd T T).ker
  let F := normalFixedSubrepresentation τ K
  by_contra hn
  have hF : 0 < Module.finrank Binary F.toSubmodule := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hf := Submodule.finrank_eq_zero.mp h0
    have hm : v ∈ F.toSubmodule := by
      intro t
      have ht : t.val.2 = 1 := t.property
      have he : t.val = (t.val.1,1) := Prod.ext rfl ht
      change τ t.val v = v
      rw [he]
      exact hv t.val.1
    rw [hf] at hm
    exact hn hm
  have hnf : ¬ Sees F.toRepresentation (x,1) := by
    apply not_sees_iff.mpr
    ext w
    exact w.property ⟨(x,1),rfl⟩
  have hpow : (x,(1:T))^k = 1 := Prod.ext hx (one_pow k)
  have hqvis := (sees_sub_or_quot F hk hpow hvis).resolve_left hnf
  have hdim := (bounds q hq hp D x hk hx F.quotient).1 hqvis
  have hadd := F.toSubmodule.finrank_quotient_add_finrank
  omega

private theorem no_faithful_of_left_fixed (q : T →* S) [IsSimpleGroup S]
    (hq : Function.Surjective q) (hp : IsPGroup 2 (coreProjection q).ker)
    (hker : q.ker ≠ ⊥) {m : ℕ} (hm : 0 < m) (D : CoreDegreeBounds S m)
    (x : T) {k : ℕ} (hk : Odd k) (hx : x^k = 1) (hxq : q x ≠ 1)
    (ρ : Representation Binary (T × T) V) (hfaith : Function.Injective ρ)
    (hd : Module.finrank Binary V ≤ 2*m)
    (hl : Sees (pauliFixed q ρ).toRepresentation (x,1)) (hr : Sees ρ (1,x)) : False := by
  let W := pauliFixed q ρ
  have hnkill : ¬ (coreProjection q).ker ≤ ρ.ker := by
    intro hkill
    obtain ⟨a,ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hker
    have ha' : q a.val = 1 := a.property
    have h : ρ ((1:T),a.val) = 1 := hkill (by
      change (q 1,q a.val) = 1
      rw [map_one,ha']; rfl)
    have he := congrArg Prod.snd (hfaith (h.trans (map_one ρ).symm))
    exact ha (Subtype.ext he)
  have hWproper := pauliFixed_not_top q ρ hnkill
  have hWlt := Submodule.finrank_lt hWproper
  have hWbound := bounds_of_kills q hq D W.toRepresentation (pauliFixed_kills q ρ) x
  have hWr : ¬ Sees W.toRepresentation (1,x) := by
    intro hh
    have h := hWbound.2.2 hl hh
    change Module.finrank Binary W.toSubmodule < Module.finrank Binary V at hWlt
    omega
  have hqR := Or.resolve_left
    (sees_sub_or_quot W hk (show ((1:T),x)^k = 1 from Prod.ext (one_pow k) hx) hr) hWr
  have hQbound := bounds q hq hp D x hk hx W.quotient
  have hWlower := hWbound.1 hl
  have hQlower := hQbound.2.1 hqR
  have hadd := W.toSubmodule.finrank_quotient_add_finrank
  have hQle : Module.finrank Binary (V ⧸ W.toSubmodule) ≤ m := by omega
  have hWle : Module.finrank Binary W.toSubmodule ≤ m := by omega
  have hQl : ¬ Sees W.quotient (x,1) := by
    intro h
    have := hQbound.2.2 h hqR
    omega
  have hkq := kills_at_single_degree q hq hp D x hk hx W.quotient hQle (Or.inr hqR)
  let σ := descend q hq W.quotient hkq
  have hproj (t : T) : coreProjection q (t,1) = (q t,1) := by
    change (q t,q 1) = _
    rw [map_one]
  have hS : σ.comp (MonoidHom.inl S S) = 1 := by
    apply simple_action_eq_one _ hxq
    change σ (q x,1) = 1
    rw [← hproj, descend_apply]
    exact not_sees_iff.mp hQl
  have hqt (t : T) : W.quotient (t,1) = 1 := by
    rw [← descend_apply q hq W.quotient hkq (t,1), hproj]
    exact congrArg (fun f : Representation Binary S (V ⧸ W.toSubmodule) => f (q t)) hS
  obtain ⟨a,ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hker
  have ha' : q a.val = 1 := a.property
  have hna : ((1:T),a.val) ∈ (coreProjection q).ker := by
    change (q 1,q a.val) = 1
    rw [map_one,ha']
    rfl
  have hqa : W.quotient (1,a.val) = 1 := hkq hna
  have he : ρ ((1:T),a.val) = 1 := by
    ext v
    change ρ (1,a.val) v = v
    let w : W.toSubmodule := ⟨ρ (1,a.val) v-v,quotient_diff_mem W hqa v⟩
    have hfixed (t : T) : W.toRepresentation (t,1) w = w := by
      apply Subtype.ext
      change ρ (t,1) (ρ (1,a.val) v-v) = ρ (1,a.val) v-v
      have hcomm : ρ (t,1) (ρ (1,a.val) v) = ρ (1,a.val) (ρ (t,1) v) := by
        have hprod : (t,(1:T))*((1:T),a.val) = ((1:T),a.val)*(t,(1:T)) := by
          apply Prod.ext <;> simp
        have h := congrArg (fun g : T × T => ρ g v) hprod
        simpa only [map_mul, Module.End.mul_apply] using h
      have hz : ρ (t,1) v-v ∈ W.toSubmodule := quotient_diff_mem W (hqt t) v
      have hzfix : ρ (1,a.val) (ρ (t,1) v-v) = ρ (t,1) v-v := hz ⟨_,hna⟩
      calc
        _ = ρ (1,a.val) (ρ (t,1) v-v) + (ρ (1,a.val) v-v) - (ρ (t,1) v-v) := by
          rw [map_sub, hcomm, map_sub]
          abel
        _ = _ := by rw [hzfix]; abel
    have hzero := no_left_fixed_at_single_degree q hq hp D x hk hx W.toRepresentation
      hl hWle w hfixed
    exact sub_eq_zero.mp (congrArg Subtype.val hzero)
  have he' := congrArg Prod.snd (hfaith (he.trans (map_one ρ).symm))
  exact ha (Subtype.ext he')

/-- Under the actual one- and two-factor bounds on the simple quotient,
two copies of the extension have no faithful binary action in dimension
at most twice the single-factor bound. -/
theorem no_faithful_product (q : T →* S) [IsSimpleGroup S] [Finite T] [Finite S]
    (hq : Function.Surjective q) (hp : IsPGroup 2 q.ker)
    (hK : q.ker ≠ ⊥) (hc : Subgroup.center S = ⊥)
    {m : ℕ} (hm : 0 < m) (D : CoreDegreeBounds S m)
    (ρ : Representation Binary (T × T) V) (hd : Module.finrank Binary V ≤ 2*m) :
    ¬ Function.Injective ρ := by
  intro hfaith
  have hp₂ : IsPGroup 2 (coreProjection q).ker := by
    rw [coreProjection, MonoidHom.ker_prodMap]
    intro g
    obtain ⟨r,hr⟩ := hp ⟨g.val.1,g.property.1⟩
    obtain ⟨s,hs⟩ := hp ⟨g.val.2,g.property.2⟩
    refine ⟨r+s, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change g.val.1^(2^(r+s)) = 1
      rw [pow_add, pow_mul, show g.val.1^(2^r) = 1 from congrArg Subtype.val hr, one_pow]
    · change g.val.2^(2^(r+s)) = 1
      rw [add_comm r s, pow_add, pow_mul, show g.val.2^(2^s) = 1 from congrArg Subtype.val hs,
        one_pow]
  obtain ⟨x,k,hk,hx,hxq⟩ := exists_odd_power_witness q hq hc
  have hl : Sees ρ (x,1) := by
    by_contra h
    have he := hfaith ((not_sees_iff.mp h).trans (map_one ρ).symm)
    exact hxq (by rw [show x = 1 from congrArg Prod.fst he, map_one])
  have hr : Sees ρ (1,x) := by
    by_contra h
    have he := hfaith ((not_sees_iff.mp h).trans (map_one ρ).symm)
    exact hxq (by rw [show x = 1 from congrArg Prod.snd he, map_one])
  let W := pauliFixed q ρ
  by_cases hleft : Sees W.toRepresentation (x,1)
  · exact no_faithful_of_left_fixed q hq hp₂ hK hm D x hk hx hxq ρ hfaith hd hleft hr
  · let : Nontrivial V := by
      obtain ⟨v,hv⟩ := hl
      exact ⟨ρ (x,1) v,v,hv⟩
    have hright : Sees W.toRepresentation (1,x) := by
      by_contra hn
      have hQl := Or.resolve_left
        (sees_sub_or_quot W hk (show (x,(1:T))^k = 1 from Prod.ext hx (one_pow k)) hl) hleft
      have hQr := Or.resolve_left
        (sees_sub_or_quot W hk (show ((1:T),x)^k = 1 from Prod.ext (one_pow k) hx) hr) hn
      have hQ := (bounds q hq hp₂ D x hk hx W.quotient).2.2 hQl hQr
      have hadd := W.toSubmodule.finrank_quotient_add_finrank
      have hpos := pauliFixed_finrank_pos q hp₂ ρ
      change 0 < Module.finrank Binary W.toSubmodule at hpos
      omega
    let e : T × T ≃* T × T := MulEquiv.prodComm
    let ρ' := ρ.comp e.toMonoidHom
    have hfaith' : Function.Injective ρ' := hfaith.comp e.injective
    have hrl : Sees (pauliFixed q ρ').toRepresentation (x,1) := by
      obtain ⟨v,hv⟩ := hright
      have hmem : v.val ∈ (pauliFixed q ρ').toSubmodule := by
        intro g
        have hg : q g.val.1 = 1 ∧ q g.val.2 = 1 := Prod.ext_iff.mp g.property
        have hswap : e g.val ∈ (coreProjection q).ker := Prod.ext hg.2 hg.1
        exact v.property ⟨e g.val,hswap⟩
      refine ⟨⟨v.val,hmem⟩,fun h => hv (Subtype.ext ?_)⟩
      exact congrArg (fun u : (pauliFixed q ρ').toSubmodule => u.val) h
    exact no_faithful_of_left_fixed q hq hp₂ hK hm D x hk hx hxq ρ' hfaith' hd hrl hl

end
end AdditiveDichotomyRebuild.NativePauliTwoBlockModules
