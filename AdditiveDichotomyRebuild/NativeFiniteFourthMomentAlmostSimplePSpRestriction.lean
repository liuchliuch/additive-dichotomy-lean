import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpCover
import AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesLiftProduct

/-! The actual almost-simple constituent on the original vector space
is pulled back along the standard Sp cover. The original source moments
give irreducibility of this ordinary representation. Its central kernel
and its projective projection refer to the same actual perfect layer. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativeResidualTensorFactorsCentral
open NativePrimitiveNormalRestrictionPreimage NativeResidualTensorFactors
open NativeNormalPRestrictionIsotypic NativeResidualMultiTensorCoordinatesLiftProduct
open Representation
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- The literal original unitary matrices, evaluated on the actual lift
of elements of the standard symplectic group. -/
def representedSp {A : AlmostSimpleData (G ⧸ Subgroup.center G)}
    {S : Type*} [Group S] (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (b : S →* socleLift A) : S →* Matrix.unitaryGroup ι ℂ :=
  ρ.comp ((socleLift A).subtype.comp b)

theorem representedSp_ker {A : AlmostSimpleData (G ⧸ Subgroup.center G)}
    {S : Type*} [Group S] (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (b : S →* socleLift A) : (representedSp ρ b).ker = b.ker := by
  ext x
  change ρ (b x).val = 1 ↔ b x = 1
  rw [← map_one ρ, hρ.eq_iff]
  change (b x).val = (1 : socleLift A).val ↔ b x = 1
  exact Subtype.ext_iff.symm

private theorem representedSp_irreducible_of_preimage
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (hi : IsIrreducible (restriction ρ (fullPreimage A.simpleSubgroup)))
    {F : Type} [Field F] {a : ℕ}
    (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
    (b : StatedSp a F →* socleLift A)
    (hb : u.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _) :
    IsIrreducible (MultiplicityBellForms.representation (representedSp ρ b)) := by
  let H := fullPreimage A.simpleSubgroup
  let q := QuotientGroup.mk' (Subgroup.center G)
  let β : StatedSp a F →* H :=
    (Subgroup.inclusion (Subgroup.commutator_le_self (A.simpleSubgroup.comap q))).comp b
  let f := preimageProjection A.simpleSubgroup
  have hβ : Function.Surjective (f.comp β) := by
    intro x
    obtain ⟨s, hs⟩ := QuotientGroup.mk'_surjective
      (SymplecticHigher.spScalars a F) (u x)
    refine ⟨s, u.injective ?_⟩
    change u (socleLiftProjection A (b s)) = u x
    exact (congrArg (fun h : StatedSp a F →* StatedProj (StatedSp a F) => h s) hb).trans hs
  have hgen : β.range ⊔ Subgroup.center H = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨s, hs⟩ := hβ (f x)
    have hz : (β s)⁻¹ * x ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, hs, inv_mul_cancel]
    exact Subgroup.mem_sup_of_normal_right.mpr ⟨β s, ⟨s,rfl⟩, _,
      preimageProjection_ker_central A.simpleSubgroup hz, by simp⟩
  have : IsIrreducible (restriction ρ H) := hi
  have hr := irreducible_comp_of_range_sup_center (restriction ρ H) β hgen
  exact hr

/-- The represented simple socle for p=3 or 5 has an actual ordinary
irreducible pullback to the standard Sp cover under fourth moment two. -/
theorem psp_higher_moment_two_actual_sp_restriction [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = p ∧
      ∃ (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
        (b : StatedSp a F →* socleLift A),
        Function.Surjective b ∧
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _ ∧
        (representedSp ρ b).ker ≤ SymplecticHigher.spScalars a F ∧
        Nat.card (representedSp ρ b).ker ∣ 2 ∧
        IsIrreducible (MultiplicityBellForms.representation (representedSp ρ b)) := by
  have := A.minimalNormal.1
  have hi := moment_two_preimage_restriction_irreducible ρ hρ hd hm A.simpleSubgroup A.nonabelian
  obtain ⟨F,_,_,hF,u,b,hbs,hb,hbk,hcard⟩ := psp_higher_actual_perfect_lift A e ha hp hK
  refine ⟨F,inferInstance,inferInstance,hF,u,b,hbs,hb,?_,?_,
    representedSp_irreducible_of_preimage ρ A hi u b hb⟩
  · simpa only [representedSp_ker ρ hρ] using hbk
  · simpa only [representedSp_ker ρ hρ] using hcard

/-- The same actual pullback is irreducible and preserves the original
form in the fourth-moment-three case. -/
theorem psp_higher_moment_three_actual_sp_restriction [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = p ∧
      ∃ (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
        (b : StatedSp a F →* socleLift A),
        Function.Surjective b ∧
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _ ∧
        (representedSp ρ b).ker ≤ SymplecticHigher.spScalars a F ∧
        Nat.card (representedSp ρ b).ker ∣ 2 ∧
        IsIrreducible (MultiplicityBellForms.representation (representedSp ρ b)) ∧
        ∀ s, (representedSp ρ b s).val * B * (representedSp ρ b s).val.transpose = B := by
  have := A.minimalNormal.1
  have hi := moment_three_preimage_restriction_irreducible ρ hρ hd B hBn hB hm
    A.simpleSubgroup A.nonabelian
  obtain ⟨F,_,_,hF,u,b,hbs,hb,hbk,hcard⟩ := psp_higher_actual_perfect_lift A e ha hp hK
  refine ⟨F,inferInstance,inferInstance,hF,u,b,hbs,hb,?_,?_,
    representedSp_irreducible_of_preimage ρ A hi u b hb,fun s => hB (b s).val⟩
  · simpa only [representedSp_ker ρ hρ] using hbk
  · simpa only [representedSp_ker ρ hρ] using hcard

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
