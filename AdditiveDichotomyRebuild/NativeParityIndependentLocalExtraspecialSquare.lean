import AdditiveDichotomyRebuild.NativeParityIndependentLocalExtraspecial

/-! The simultaneous block action kills the square-class obstruction
through its two nontrivial irreducible binary label modules. -/
namespace AdditiveDichotomyRebuild.NativeParityIndependentLocalExtraspecial

open Representation
open scoped commutatorElement
noncomputable section

variable {H V₁ V₂ : Type*} [Group H]
  [AddCommGroup V₁] [Module (ZMod 2) V₁]
  [AddCommGroup V₂] [Module (ZMod 2) V₂]

private theorem invariant_monoidHom_eq_one {K W : Type*} [Group K]
    [AddCommGroup W] [Module (ZMod 2) W]
    (ρ : Representation (ZMod 2) H W) [IsIrreducible ρ]
    (hρ : ∃ g x, ρ g x ≠ x)
    (χ : Multiplicative W →* K)
    (hχ : ∀ g x, χ (Multiplicative.ofAdd (ρ g x)) = χ (Multiplicative.ofAdd x)) :
    ∀ x : W, χ (Multiplicative.ofAdd x) = 1 := by
  let T : Subrepresentation ρ :=
    { toSubmodule := AddSubgroup.toZModSubmodule 2 χ.ker.toAddSubgroup'
      apply_mem_toSubmodule := by
        intro g x hx
        change χ (Multiplicative.ofAdd (ρ g x)) = 1
        rw [hχ g x]
        exact hx }
  rcases eq_bot_or_eq_top T with he | he
  · have inj : Function.Injective χ := (injective_iff_map_eq_one χ).mpr fun x hx => by
      have hm : x.toAdd ∈ T := hx
      rw [he] at hm
      exact congrArg Multiplicative.ofAdd (show x.toAdd = 0 from hm)
    obtain ⟨g,x,hx⟩ := hρ
    exact (hx (congrArg Multiplicative.toAdd (inj (hχ g x)))).elim
  · intro x
    have hm : x ∈ T := by rw [he]; trivial
    exact hm

/-- A conjugation-invariant character on the direct sum of the two sector
label modules is trivial, with no assumptions on its target group. -/
theorem invariant_monoidHom_prod_eq_one {K : Type*} [Group K]
    (ρ₁ : Representation (ZMod 2) H V₁) (ρ₂ : Representation (ZMod 2) H V₂)
    [IsIrreducible ρ₁] [IsIrreducible ρ₂]
    (hρ₁ : ∃ g x, ρ₁ g x ≠ x) (hρ₂ : ∃ g x, ρ₂ g x ≠ x)
    (χ : Multiplicative (V₁ × V₂) →* K)
    (hχ : ∀ g x y, χ (Multiplicative.ofAdd (ρ₁ g x,ρ₂ g y)) = χ (Multiplicative.ofAdd (x,y))) :
    ∀ v : Multiplicative (V₁ × V₂), χ v = 1 := by
  let f₁ : Multiplicative V₁ →* Multiplicative (V₁ × V₂) :=
    { toFun := fun x => Multiplicative.ofAdd (x.toAdd,0)
      map_one' := rfl
      map_mul' := by
        intro a b
        apply Multiplicative.toAdd.injective
        change (a.toAdd+b.toAdd,(0:V₂)) = (a.toAdd+b.toAdd,0+0)
        simp }
  let f₂ : Multiplicative V₂ →* Multiplicative (V₁ × V₂) :=
    { toFun := fun x => Multiplicative.ofAdd (0,x.toAdd)
      map_one' := rfl
      map_mul' := by
        intro a b
        apply Multiplicative.toAdd.injective
        change ((0:V₁),a.toAdd+b.toAdd) = (0+0,a.toAdd+b.toAdd)
        simp }
  have h₁ := invariant_monoidHom_eq_one ρ₁ hρ₁ (χ.comp f₁) (fun g x => by
    change χ (Multiplicative.ofAdd (ρ₁ g x,(0:V₂))) = χ (Multiplicative.ofAdd (x,(0:V₂)))
    simpa only [map_zero] using hχ g x 0)
  have h₂ := invariant_monoidHom_eq_one ρ₂ hρ₂ (χ.comp f₂) (fun g x => by
    change χ (Multiplicative.ofAdd ((0:V₁),ρ₂ g x)) = χ (Multiplicative.ofAdd ((0:V₁),x))
    simpa only [map_zero] using hχ g 0 x)
  intro v
  have hv : v = f₁ (Multiplicative.ofAdd v.toAdd.1) * f₂ (Multiplicative.ofAdd v.toAdd.2) := by
    apply Multiplicative.toAdd.injective
    change _ = (v.toAdd.1+0,0+v.toAdd.2)
    simp
  rw [hv,map_mul,show χ (f₁ (Multiplicative.ofAdd v.toAdd.1)) = 1 from h₁ v.toAdd.1,
    show χ (f₂ (Multiplicative.ofAdd v.toAdd.2)) = 1 from h₂ v.toAdd.2,mul_one]

variable {F : Type*} [Group F]

/-- In the abelian quotient by the distinguished commutator involution,
the square class of a lift defines an invariant homomorphism on the label
group. The two nontrivial irreducible sector actions kill it, so every
lift can be changed by a kernel element to have its square in the
distinguished central subgroup. -/
theorem square_adjustment_of_irreducible_sector_actions
    (π : F →* Multiplicative (V₁ × V₂)) (hπ : Function.Surjective π)
    (z : F) (hzC : z ∈ Subgroup.center F) (hzπ : π z = 1)
    (hcom : commutator F ≤ Subgroup.zpowers z)
    (α : H →* MulAut F) (ρ₁ : Representation (ZMod 2) H V₁)
    (ρ₂ : Representation (ZMod 2) H V₂) [IsIrreducible ρ₁] [IsIrreducible ρ₂]
    (hρ₁ : ∃ g x, ρ₁ g x ≠ x) (hρ₂ : ∃ g x, ρ₂ g x ≠ x)
    (hαK : ∀ g x, x ∈ π.ker → α g x = x)
    (hαπ : ∀ g x, π (α g x) = Multiplicative.ofAdd
      (ρ₁ g (π x).toAdd.1,ρ₂ g (π x).toAdd.2)) :
    ∀ x : F, ∃ c ∈ π.ker, (x*c)^2 ∈ Subgroup.zpowers z := by
  let J := Subgroup.zpowers z
  let _ : J.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hzC)
  let A := F ⧸ J
  let _ : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := isMulCommutative_iff.mp
        (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcom) }
  let m := QuotientGroup.mk' J
  let f : A →* Multiplicative (V₁ × V₂) :=
    QuotientGroup.lift J π (Subgroup.zpowers_le.mpr hzπ)
  let sq : A →* A := powMonoidHom 2
  let C := f.ker.map sq
  let _ : C.Normal := Subgroup.normal_of_isMulCommutative C
  let q : F →* (A ⧸ C) := (QuotientGroup.mk' C).comp (sq.comp m)
  have hq (x : F) : q x = QuotientGroup.mk' C (m (x^2)) := by
    change QuotientGroup.mk' C ((m x)^2) = _
    exact congrArg (QuotientGroup.mk' C) (map_pow m x 2).symm
  have hk : π.ker ≤ q.ker := by
    intro x hx
    apply (QuotientGroup.eq_one_iff (sq (m x))).mpr
    exact ⟨m x,hx,rfl⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  let χ := (QuotientGroup.lift π.ker q hk).comp e.symm.toMonoidHom
  have hχ (x : F) : χ (π x) = q x := by
    change QuotientGroup.lift π.ker q hk (e.symm (π x)) = q x
    rw [show π x = e (QuotientGroup.mk' π.ker x) from rfl,e.symm_apply_apply]
    rfl
  have hχeq : ∀ g x y, χ (Multiplicative.ofAdd (ρ₁ g x,ρ₂ g y)) =
      χ (Multiplicative.ofAdd (x,y)) := by
    intro g x y
    obtain ⟨a,ha⟩ := hπ (Multiplicative.ofAdd (x,y))
    have hb := hαπ g a
    rw [ha] at hb
    change π (α g a) = Multiplicative.ofAdd (ρ₁ g x,ρ₂ g y) at hb
    rw [← hb,← ha,hχ,hχ,hq,hq,← map_pow]
    have ha2 : a^2 ∈ π.ker := by
      rw [MonoidHom.mem_ker,map_pow,ha]
      change Multiplicative.ofAdd ((2 : ℕ) • (x,y)) = 1
      apply congrArg Multiplicative.ofAdd
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2),show ((2:ℕ) : ZMod 2) = 0 by decide,zero_smul]
    rw [hαK g _ ha2]
  have hχtriv := invariant_monoidHom_prod_eq_one ρ₁ ρ₂ hρ₁ hρ₂ χ hχeq
  intro x
  have hx : q x = 1 := (hχ x).symm.trans (hχtriv (π x))
  obtain ⟨u,hu,hxu⟩ := (QuotientGroup.eq_one_iff (sq (m x))).mp hx
  obtain ⟨c,hc⟩ := QuotientGroup.mk'_surjective J u
  have hcπ : c ∈ π.ker := by
    change f (m c) = 1
    rw [hc]
    exact hu
  refine ⟨c⁻¹,π.ker.inv_mem hcπ,(QuotientGroup.eq_one_iff _).mp ?_⟩
  change m ((x*c⁻¹)^2) = 1
  rw [map_pow,map_mul,map_inv,mul_pow,inv_pow,hc,← show u^2 = (m x)^2 from hxu,
    mul_inv_cancel]

end
end AdditiveDichotomyRebuild.NativeParityIndependentLocalExtraspecial
