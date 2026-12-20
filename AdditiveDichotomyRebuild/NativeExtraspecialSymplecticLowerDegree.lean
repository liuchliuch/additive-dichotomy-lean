import AdditiveDichotomyRebuild.NativeExtraspecialSymplecticOrbit

/-! Divisibility of the moved part bounds the dimension of the fixed
subspace of the nontrivial central involution in characteristic two. -/
namespace AdditiveDichotomyRebuild.NativeExtraspecialSymplecticOrbit

open CFSG.FeitThompson

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E V : Type*} [Group E]
variable [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] [Finite V]
variable [MulAction E V]

theorem central_fixed_finrank_ge {r : ℕ} (h : IsExtraspecial 2 E)
    (hCard : Nat.card E = 2 ^ (2*r+1))
    {z : E} (hz : Subgroup.zpowers z = Subgroup.center E) (ho : orderOf z = 2)
    (T : V ≃ₗ[ZMod 2] V) (hT : T ≠ 1)
    (hAction : ∀ x : V, z • x = T x) :
    r+1 ≤ Module.finrank (ZMod 2) (LinearMap.ker (T.toLinearMap - LinearMap.id)) := by
  classical
  let F := LinearMap.ker (T.toLinearMap - LinearMap.id)
  let d := Module.finrank (ZMod 2) V
  let k := Module.finrank (ZMod 2) F
  have hF : F ≠ ⊤ := by
    intro hf
    have he : T.toLinearMap - LinearMap.id = 0 := LinearMap.ker_eq_top.mp hf
    apply hT
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun f : V →ₗ[ZMod 2] V => f x) (sub_eq_zero.mp he)
  have hk : k < d := by
    simpa [k,d] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hF)
  let e : {x : V // z • x ≠ x} ≃ ((F : Set V)ᶜ : Set V) :=
    Set.equivOfEq (s := {x : V | z • x ≠ x}) (by
      ext v
      change (z • v ≠ v) ↔ v ∉ F
      rw [hAction]
      change T v ≠ v ↔ ¬ (T v - v = 0)
      rw [sub_eq_zero])
  let : Fintype V := Fintype.ofFinite V
  let : Fintype F := Fintype.ofFinite F
  let : Fintype ((F : Set V)ᶜ : Set V) := Fintype.ofFinite _
  have hc : Nat.card {x : V // z • x ≠ x} = 2^d - 2^k := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_compl_set]
    change Fintype.card V - Fintype.card F = _
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card]
  have hdiv := moved_card_dvd (X := V) h hCard hz ho
  rw [hc] at hdiv
  have hmove : 2^d - 2^k = 2^k * (2^(d-k)-1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hk.le]
  by_contra! hlt
  change k < r+1 at hlt
  have hfac : (2 : ℕ)^(r+1) = 2^k * 2^(r+1-k) := by
    rw [← pow_add, Nat.add_sub_of_le hlt.le]
  rw [hmove,hfac] at hdiv
  have hd := (mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))).mp hdiv
  have h2 : 2 ∣ 2^(d-k)-1 := dvd_trans (by
    simpa only [pow_one] using pow_dvd_pow 2 (show 1 ≤ r+1-k by omega)) hd
  obtain ⟨j,hj⟩ : ∃ j, d-k = j+1 := ⟨d-k-1,by omega⟩
  rw [hj,pow_succ] at h2
  have hpos : 0 < (2 : ℕ)^j := by positivity
  obtain ⟨b,hb⟩ := h2
  omega

theorem finrank_ge_of_central_moves {r : ℕ} (h : IsExtraspecial 2 E)
    (hCard : Nat.card E = 2 ^ (2*r+1))
    {z : E} (hz : Subgroup.zpowers z = Subgroup.center E) (ho : orderOf z = 2)
    (T : V ≃ₗ[ZMod 2] V) (hT : T ≠ 1) (hAction : ∀ x : V, z • x = T x) :
    r+2 ≤ Module.finrank (ZMod 2) V := by
  have hk := central_fixed_finrank_ge h hCard hz ho T hT hAction
  have hF : LinearMap.ker (T.toLinearMap - LinearMap.id) ≠ ⊤ := by
    intro htop
    have he := sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop)
    apply hT
    exact LinearEquiv.ext (fun x => congrArg (fun f : V →ₗ[ZMod 2] V => f x) he)
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hF)
  rw [finrank_top] at hlt
  omega

end
end AdditiveDichotomyRebuild.NativeExtraspecialSymplecticOrbit
