import AdditiveDichotomyRebuild.NativeCyclicWeilClassifiedSector
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUCanonicalOuter
import AdditiveDichotomyRebuild.NativeResidualCFSGOuterIndex
import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeResidualCover

/-! The nonreal charge of a centerless tetrahedral core determines
the actual inner action of the entire physical width group. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open NativeCyclicChargeNormalizer NativeResidualAlmostSimple
open NativeResidualCFSGOuterIndex NativeFiniteFourthMomentAlmostSimple
open NativeDihedralSocleExtraction NativeWeilFusionCapacity
open NativeCyclicWeilFusion
open NativeCFSGUnitaryModularDegrees (StandardSU)
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ F : Type} [Group Γ] [Fintype Γ] [Field F] [Finite F] [CharP F 2]

/-- The actual projective image at a nonreal charge is simple
when the logical rank is coprime to three. -/
theorem cyclic_moment_two_projective_simple_of_coprime {m d : ℕ}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (W : CyclicMomentTwoSocle A m)
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (hm : 16 ≤ m) (hc : Nat.Coprime m 3) :
    IsSimpleGroup (projectivize (MultiplicityBellForms.representation A)).range := by
  let L := A.range
  let B := W.image.projectiveGroup
  letI : Fintype L := A.fintypeRange
  have hd : 2 ≤ Fintype.card (Fin d) := by rw [Fintype.card_fin]; have := W.degree_ge; omega
  have hᵤ := psu_two_moment_two_outer_index_of_lie_model L.subtype Subtype.val_injective
    hd W.moment B (MulEquiv.refl _) W.rank_ge W.lieModel
  have h₂ := index_one_or_two_of_coprime B (MulEquiv.refl _) W.lieModel hm hc
  have hIndex : B.simpleSubgroup.index = 1 := by rcases hᵤ with h | h <;>
    rcases h₂ with h' | h' <;> omega
  have hTop := Subgroup.index_eq_one.mp hIndex
  let ES := (MulEquiv.subgroupCongr hTop).trans (Subgroup.topEquiv (G := L ⧸ Subgroup.center L))
  let EQ := ordinary_dihedral_projective_equiv (MultiplicityBellForms.representation A) A
    (Representation.Equiv.refl _) (by have := W.degree_ge; omega) hM
  exact (ES.trans EQ).isSimpleGroup_congr.mp B.simple

/-- If the whole projective charge image is simple and the actual
residual is faithfully seen there, its conjugation determines the
conjugation of every original width element on the residual. -/
theorem inner_action_of_faithful_simple_charge {P : Type} [Group P]
    {r : ℕ} (hF : Nat.card F = 4) (hr : 5 ≤ r) (p : Γ →* P)
    (C : ClassifiedSector F p r) [IsSimpleGroup p.range]
    [hN : (WidthResidual Γ).Normal] (hInj : Function.Injective C.residualMap)
    (x : Γ) :
    ∃ u : WidthResidual Γ, MulAut.conj u = MulAut.conjNormal (H := WidthResidual Γ) x := by
  letI : C.core.Normal := C.normal
  letI : Group.IsSolvable (p.range ⧸ C.core) := C.solvable
  have hTop : C.core = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal C.core with he | he
    · letI := projectiveSU_simple hF (by omega : 4 ≤ r)
      obtain ⟨a,ha⟩ := exists_ne (1 : BinaryProjectiveSU F r)
      let b := C.unitaryEquiv.symm a
      have hb : b.val = 1 := Subgroup.mem_bot.mp (he ▸ b.property)
      have hb' : C.unitaryEquiv.symm a = 1 := Subtype.ext hb
      exact (ha ((C.unitaryEquiv.apply_symm_apply a).symm.trans (by rw [hb',map_one]))).elim
    · exact he
  let x₀ : C.core := ⟨p.rangeRestrict x,by rw [hTop]; exact Subgroup.mem_top _⟩
  let f := residualProjection p.rangeRestrict C.core
  obtain ⟨u,hu⟩ := C.residualMap_surjective hF hr (C.unitaryEquiv x₀)
  have hpu : p u.val = p x := by
    have he : f u = x₀ := C.unitaryEquiv.injective hu
    exact congrArg (fun a : C.core => a.val.val) he
  refine ⟨u,?_⟩
  apply MulEquiv.ext
  intro y
  apply hInj
  change C.unitaryEquiv (f ((MulAut.conj u) y)) =
    C.unitaryEquiv (f ((MulAut.conjNormal (H := WidthResidual Γ) x) y))
  refine congrArg C.unitaryEquiv ?_
  apply Subtype.ext
  apply Subtype.ext
  change p (u.val * y.val * (u.val)⁻¹) = p (x * y.val * x⁻¹)
  simp only [map_mul,map_inv,hpu]

/-- The actual outer action of the ambient tetrahedral width group on
its standard unitary residual is inner at rank coprime to three. -/
theorem oddCharge_ambient_residual_inner_of_coprime
    (hF : Nat.card F = 4) {r d : ℕ} (hr : 16 ≤ r) (hc : Nat.Coprime r 3)
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (W : CyclicMomentTwoSocle A r)
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (C : ClassifiedSector F (projectivize (MultiplicityBellForms.representation A)) r)
    [hN : (WidthResidual Γ).Normal] (u : StandardSU F r ≃* WidthResidual Γ)
    (E : MulAut (BinaryProjectiveSU F r))
    (he : ∀ a, C.residualMap (u a) = E (binaryUnitaryCover hF r a)) :
    ∀ x : Γ, ∃ b : WidthResidual Γ, MulAut.conj b =
      MulAut.conjNormal (H := WidthResidual Γ) x := by
  letI := cyclic_moment_two_projective_simple_of_coprime A W hM hr hc
  let q : CFSG.Open.StatedSU r 2 F →* BinaryProjectiveSU F r := QuotientGroup.mk' _
  have hQ : Function.Injective q := by
    apply (MonoidHom.ker_eq_bot_iff q).mp
    rw [QuotientGroup.ker_mk',statedSU_scalar_eq_bot hF (by omega) hc.gcd_eq_one]
  have hCover : Function.Injective (binaryUnitaryCover hF r) :=
    hQ.comp (equivStatedSU (p := 2) (f := 1) (by simpa using hF) r).injective
  have hC : Function.Injective C.residualMap := by
    intro x y h
    obtain ⟨a,rfl⟩ := u.surjective x
    obtain ⟨b,rfl⟩ := u.surjective y
    rw [he a,he b] at h
    exact congrArg u (hCover (E.injective h))
  exact inner_action_of_faithful_simple_charge hF (by omega) _ C hC

end
end AdditiveDichotomyRebuild.NativeTetrahedral
