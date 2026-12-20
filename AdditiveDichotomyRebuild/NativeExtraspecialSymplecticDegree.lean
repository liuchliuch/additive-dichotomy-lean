import AdditiveDichotomyRebuild.NativeExtraspecialSymplecticLowerDegree

/-! The equality case of the lower bound for a faithful extraspecial
symplectic action. A stabilizer of a moved vector acts trivially on the
whole moved orbit, which spans the binary space. -/
namespace AdditiveDichotomyRebuild.NativeExtraspecialSymplecticOrbit

open CFSG.FeitThompson FiniteBinarySymplecticBasis Module
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {E V : Type*} [Group E] [Finite E]
  [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

/-- A faithful binary symplectic representation of an extraspecial group
of order `2^(2*r+1)` has dimension at least `r+3`. -/
theorem finrank_ge_of_faithful_symplectic {r : ℕ} (h : IsExtraspecial 2 E)
    (hr : 0 < r) (hCard : Nat.card E = 2 ^ (2*r+1))
    {z : E} (hz : Subgroup.zpowers z = Subgroup.center E) (ho : orderOf z = 2)
    (B : LinearMap.BilinForm (ZMod 2) V) (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (ρ : E →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ)
    (hIsometry : ∀ (g : E) (x y : V), B (ρ g x) (ρ g y) = B x y) :
    r+3 ≤ finrank (ZMod 2) V := by
  classical
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : MulAction E V :=
    { smul := fun g x => ρ g x
      one_smul := fun x => by
        change ρ 1 x = x
        rw [map_one]
        rfl
      mul_smul := fun g a x => by
        change ρ (g*a) x = ρ g (ρ a x)
        rw [map_mul,LinearEquiv.mul_apply] }
  let T := ρ z
  have hz1 : z ≠ 1 := by intro he; simp [he] at ho
  have hT : T ≠ 1 := fun he => hz1 (hρ (he.trans ρ.map_one.symm))
  have hAction (x : V) : z • x = T x := rfl
  have hlo := finrank_ge_of_central_moves h hCard hz ho T hT hAction
  by_contra! hhi
  have hdim : finrank (ZMod 2) V = r+2 := by omega
  let D := T.toLinearMap - LinearMap.id
  have hD : D ≠ 0 := by
    intro he
    apply hT
    exact LinearEquiv.ext (fun x => congrArg (fun f : V →ₗ[ZMod 2] V => f x)
      (sub_eq_zero.mp he))
  obtain ⟨x₀,hx₀⟩ := DFunLike.ne_iff.mp hD
  change D x₀ ≠ 0 at hx₀
  let u := D x₀
  have hu : u ≠ 0 := hx₀
  let uD : D.range := ⟨u,⟨x₀,rfl⟩⟩
  have huD : uD ≠ 0 := fun he => hu (congrArg Subtype.val he)
  let : Nontrivial D.range := ⟨⟨uD,0,huD⟩⟩
  have hpos : 0 < finrank (ZMod 2) D.range := Module.finrank_pos
  have hkerLo := central_fixed_finrank_ge h hCard hz ho T hT hAction
  change r+1 ≤ finrank (ZMod 2) D.ker at hkerLo
  have hsum := D.finrank_range_add_finrank_ker
  have hrank : finrank (ZMod 2) D.range = 1 := by omega
  have hker : finrank (ZMod 2) D.ker = r+1 := by omega
  have hcases (x : V) : D x = 0 ∨ D x = u := by
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' uD huD).mp hrank
      ⟨D x,⟨x,rfl⟩⟩
    have hc' : c • u = D x := congrArg Subtype.val hc
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) c with rfl | rfl
    · left
      simpa only [zero_smul] using hc'.symm
    · right
      simpa only [one_smul] using hc'.symm
  have hshift (x : V) (hx : D x ≠ 0) : T x = x+u := by
    have he := (hcases x).resolve_left hx
    change T x - x = u at he
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
  have hpair : B u x₀ ≠ 0 := by
    intro hzero
    have hzero' : B x₀ u = 0 := (symmetric_of_alternating B hAlt x₀ u).trans hzero
    apply hu (hB.1 u (fun y => ?_))
    have he : B (T x₀) (T y) = B x₀ y := hIsometry z x₀ y
    rw [hshift x₀ hx₀] at he
    by_cases hy : D y = 0
    · change T y - y = 0 at hy
      rw [sub_eq_zero.mp hy,map_add,LinearMap.add_apply] at he
      exact add_left_cancel (he.trans (add_zero _).symm)
    · simp only [hshift y hy,map_add,LinearMap.add_apply,hAlt.self_eq_zero,hzero',add_zero] at he
      exact add_left_cancel (he.trans (add_zero _).symm)
  let M : Set V := (D.ker : Set V)ᶜ
  let O := MulAction.orbit E x₀
  let S := MulAction.stabilizer E x₀
  have hM : Nat.card M = 2^(r+1) := by
    let : Fintype V := Fintype.ofFinite V
    let : Fintype D.ker := Fintype.ofFinite D.ker
    let : Fintype M := Fintype.ofFinite M
    rw [Nat.card_eq_fintype_card,Fintype.card_compl_set]
    change Fintype.card V - Fintype.card D.ker = _
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := D.ker), ZMod.card,hdim,hker,
      show r+2=(r+1)+1 by omega,pow_succ]
    omega
  have hzC : z ∈ Subgroup.center E := hz ▸ Subgroup.mem_zpowers z
  have hOsub : O ⊆ M := by
    intro x hx
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp hx
    change ρ g x₀ = x at hg
    have hzg := ((Subgroup.mem_center_iff.mp hzC) g).symm
    have hcomm : T (ρ g x₀) = ρ g (T x₀) := by
      simpa only [T,map_mul,LinearEquiv.mul_apply] using congrArg (fun a : E => ρ a x₀) hzg
    change T x - x ≠ 0
    rw [← hg,hcomm,← map_sub]
    exact (ρ g).map_ne_zero_iff.mpr hx₀
  have hOcard : Nat.card O = 2^(r+1) := by
    apply le_antisymm
    · rw [← hM]
      exact Nat.card_le_card_of_injective _ (Set.inclusion_injective hOsub)
    · apply Nat.le_of_dvd
      · have : Nonempty O := ⟨⟨x₀,MulAction.mem_orbit_self x₀⟩⟩
        exact Nat.card_pos
      · apply orbit_card_dvd h hCard hz ho
        change T x₀ ≠ x₀
        exact fun he => hx₀ (sub_eq_zero.mpr he)
  have hOM : O = M :=
    (Set.toFinite M).eq_of_subset_of_card_le hOsub ((hM.trans hOcard.symm).le)
  have hScard : Nat.card S = 2^r := by
    have he : Nat.card O * Nat.card S = Nat.card E := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup E x₀)
    rw [hOcard,hCard,show 2*r+1=(r+1)+r by omega,pow_add 2 (r+1) r] at he
    exact mul_left_cancel₀ (by positivity : (2 : ℕ)^(r+1) ≠ 0) he
  let : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hScard]
    exact one_lt_pow' (by decide : 1 < (2:ℕ)) hr.ne')
  obtain ⟨g,hg⟩ := exists_ne (1 : S)
  have hgfix : ρ g.val x₀ = x₀ := g.property
  have hfixMoved (x : V) (hx : D x ≠ 0) : ρ g.val x = x := by
    have hxo : x ∈ O := hOM.symm ▸ (show x ∈ M from hx)
    obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp hxo
    change ρ a x₀ = x at ha
    have hprod : g.val*a = ⁅g.val,a⁆*a*g.val := by rw [commutatorElement_def]; group
    have he : ρ g.val x = ρ ⁅g.val,a⁆ x := by
      calc
        _ = ρ (g.val*a) x₀ := by rw [map_mul,LinearEquiv.mul_apply,ha]
        _ = _ := by rw [hprod,map_mul,map_mul,LinearEquiv.mul_apply,
          LinearEquiv.mul_apply,hgfix,ha]
    rcases center_elem_eq_one_or_generator hz ho (h.commutatorElement_mem_center g.val a) with hc | hc
    · rw [hc,map_one] at he
      exact he
    · have hh : ρ g.val x = x+u := he.trans ((congrArg (fun b : E => ρ b x) hc).trans (hshift x hx))
      have hp := hIsometry g.val x x₀
      rw [hh,hgfix,map_add,LinearMap.add_apply] at hp
      exact (hpair (add_left_cancel (hp.trans (add_zero _).symm))).elim
  have hfix (x : V) : ρ g.val x = x := by
    by_cases hx : D x = 0
    · have hxx : D (x+x₀) ≠ 0 := by rw [map_add,hx,zero_add]; exact hx₀
      have he := hfixMoved (x+x₀) hxx
      rw [map_add,hgfix] at he
      exact add_right_cancel he
    · exact hfixMoved x hx
  apply hg
  apply Subtype.ext
  apply hρ
  change ρ g.val = ρ 1
  rw [map_one]
  exact LinearEquiv.ext hfix

/-- The extraspecial symplectic degree bound with the central generator
provided by the extraspecial group structure. -/
theorem finrank_ge_of_extraspecial_symplectic {r : ℕ} (h : IsExtraspecial 2 E)
    (hr : 0 < r) (hCard : Nat.card E = 2 ^ (2*r+1))
    (B : LinearMap.BilinForm (ZMod 2) V) (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (ρ : E →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ)
    (hIsometry : ∀ (g : E) (x y : V), B (ρ g x) (ρ g y) = B x y) :
    r+3 ≤ finrank (ZMod 2) V := by
  obtain ⟨z,hz,ho⟩ := h.exists_zpowers_eq_center
  exact finrank_ge_of_faithful_symplectic h hr hCard hz ho B hAlt hB ρ hρ hIsometry

end
end AdditiveDichotomyRebuild.NativeExtraspecialSymplecticOrbit
