import AdditiveDichotomyRebuild.NativeNormalAbelianScalars
import AdditiveDichotomyRebuild.NativeCharacteristicPCore
import Mathlib.RingTheory.IntegralDomain

/-! Characteristic abelian subgroups inside actual normal subgroups are
cyclic scalar groups in faithful finite unitary designs.  All subgroup
maps, scalar characters and p-core centers are the original group objects. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFittingScalars
open NativeNormalAbelianScalars NativeCharacteristicPCore
noncomputable section
set_option maxHeartbeats 1000000

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

omit [Fintype G] in
/-- Faithfulness makes an actual scalar character injective. -/
theorem scalar_character_injective
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (A : Subgroup G) (χ : A →* ℂ)
    (hχ : ∀ a : A, (ρ a.val).val = χ a • (1 : Matrix ι ι ℂ)) :
    Function.Injective χ := by
  intro a b hab
  apply Subtype.ext
  apply hf
  apply Subtype.ext
  rw [hχ a, hχ b, hab]

/-- A finite group of actual complex scalar matrices is cyclic. -/
theorem scalar_subgroup_cyclic
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (A : Subgroup G) (χ : A →* ℂ)
    (hχ : ∀ a : A, (ρ a.val).val = χ a • (1 : Matrix ι ι ℂ)) :
    IsCyclic A :=
  isCyclic_of_injective_ringHom χ (scalar_character_injective ρ hf A χ hχ)

omit [Fintype G] in
private theorem abelian_subtype_image (P : Subgroup G) (H : Subgroup P)
    (hH : ∀ a b : H, a*b=b*a) :
    ∀ a b : H.map P.subtype, a*b=b*a := by
  intro a b
  obtain ⟨x,hx,hax⟩ := a.property
  obtain ⟨y,hy,hby⟩ := b.property
  apply Subtype.ext
  change a.val * b.val = b.val * a.val
  rw [← hax, ← hby]
  exact congrArg (fun z : H => (z.val : G)) (hH ⟨x,hx⟩ ⟨y,hy⟩)

private theorem pull_scalar_character
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (P : Subgroup G) (H : Subgroup P)
    (χ : H.map P.subtype →* ℂ)
    (hχ : ∀ a : H.map P.subtype, (ρ a.val).val = χ a • (1 : Matrix ι ι ℂ)) :
    ∃ ψ : H →* ℂ, Function.Injective ψ ∧
      (∀ h : H, (ρ h.val.val).val = ψ h • (1 : Matrix ι ι ℂ)) ∧
      H.map P.subtype ≤ Subgroup.center G ∧ IsCyclic H := by
  let ψ := χ.comp (P.subtype.subgroupMap H)
  have hψ : Function.Injective ψ :=
    (scalar_character_injective ρ hf _ χ hχ).comp
      (P.subtype.subgroupMap_injective H Subtype.val_injective)
  refine ⟨ψ,hψ,?_,le_center_of_scalar_character ρ hf _ χ hχ,
    isCyclic_of_injective_ringHom ψ hψ⟩
  intro h
  exact hχ (P.subtype.subgroupMap H h)

/-- Every characteristic abelian subgroup of a normal subgroup has a
faithful scalar character, lies in the full ambient center, and is cyclic. -/
theorem moment_two_characteristic_abelian
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] (H : Subgroup P) [H.Characteristic]
    (hH : ∀ a b : H, a*b=b*a) :
    ∃ χ : H →* ℂ, Function.Injective χ ∧
      (∀ h : H, (ρ h.val.val).val = χ h • (1 : Matrix ι ι ℂ)) ∧
      H.map P.subtype ≤ Subgroup.center G ∧ IsCyclic H := by
  obtain ⟨χ,hχ⟩ := moment_two_normal_abelian_scalar ρ hd hm
    (H.map P.subtype) (abelian_subtype_image P H hH)
  exact pull_scalar_character ρ hf P H χ hχ

/-- The same conclusion for an actual preserved form and fourth moment three. -/
theorem moment_three_characteristic_abelian
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] (H : Subgroup P) [H.Characteristic]
    (hH : ∀ a b : H, a*b=b*a) :
    ∃ χ : H →* ℂ, Function.Injective χ ∧
      (∀ h : H, (ρ h.val.val).val = χ h • (1 : Matrix ι ι ℂ)) ∧
      H.map P.subtype ≤ Subgroup.center G ∧ IsCyclic H := by
  obtain ⟨χ,hχ⟩ := moment_three_normal_abelian_scalar ρ hd B hBn hB hm
    (H.map P.subtype) (abelian_subtype_image P H hH)
  exact pull_scalar_character ρ hf P H χ hχ

omit [Fintype G] in
/-- Once the center of a subgroup is central in the ambient group, it is
exactly the intersection with the ambient center, as actual subgroups. -/
theorem center_map_eq_inf (P : Subgroup G)
    (h : (Subgroup.center P).map P.subtype ≤ Subgroup.center G) :
    (Subgroup.center P).map P.subtype = P ⊓ Subgroup.center G := by
  apply le_antisymm
  · intro x hx
    refine ⟨?_,h hx⟩
    obtain ⟨a,ha,rfl⟩ := hx
    exact a.property
  · rintro x ⟨hx,hz⟩
    refine ⟨⟨x,hx⟩,?_,rfl⟩
    change (⟨x,hx⟩ : P) ∈ Subgroup.center P
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp hz y.val

theorem moment_two_normal_center
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (P : Subgroup G) [P.Normal] :
    ∃ χ : Subgroup.center P →* ℂ, Function.Injective χ ∧
      (∀ z : Subgroup.center P, (ρ z.val.val).val = χ z • (1 : Matrix ι ι ℂ)) ∧
      (Subgroup.center P).map P.subtype = P ⊓ Subgroup.center G ∧
      IsCyclic (Subgroup.center P) := by
  obtain ⟨χ,hχ,hs,hz,hc⟩ := moment_two_characteristic_abelian ρ hf hd hm
    P (Subgroup.center P) (fun a b => mul_comm' a b)
  exact ⟨χ,hχ,hs,center_map_eq_inf P hz,hc⟩

theorem moment_three_normal_center
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] :
    ∃ χ : Subgroup.center P →* ℂ, Function.Injective χ ∧
      (∀ z : Subgroup.center P, (ρ z.val.val).val = χ z • (1 : Matrix ι ι ℂ)) ∧
      (Subgroup.center P).map P.subtype = P ⊓ Subgroup.center G ∧
      IsCyclic (Subgroup.center P) := by
  obtain ⟨χ,hχ,hs,hz,hc⟩ := moment_three_characteristic_abelian ρ hf hd B hBn hB hm
    P (Subgroup.center P) (fun a b => mul_comm' a b)
  exact ⟨χ,hχ,hs,center_map_eq_inf P hz,hc⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFittingScalars
