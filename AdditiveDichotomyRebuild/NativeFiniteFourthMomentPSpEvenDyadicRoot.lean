import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenRootProjection
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentConjugateInvolutionInvariants
import CFSG.RankThree.PartOne.KC.SymplecticFullRankTwo

/-! The actual even long-root group has nontrivial fixed vectors in
every dyadic-degree action over a field of size at least four. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open CFSG.LocalAnalysis.ComponentInitial
open NativeClassTwoOperatorSystemRepresentatives NativeExtraspecialOperatorBasis
open Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem even_root_nontrivial {F : Type} [Field F] {a : ℕ}
    {w : LongRootSpace a F} (hw : w ≠ 0) : spTransvection w 1 ≠ 1 := by
  intro h
  obtain ⟨v,hv⟩ : ∃ v, spForm a F v w ≠ 0 := by
    by_contra! h0
    exact hw (spForm_nondegenerate.2 w h0)
  have hh := congrArg (fun r : StatedSp a F => spEnd r v) h
  rw [spEnd_spTransvection,spEnd_one,Module.End.one_apply,one_mul,add_eq_left] at hh
  exact hw ((smul_eq_zero.mp hh).resolve_left hv)

/-- Literal long-root averages are nonscalar at dyadic degrees, in
every even extension field. Conjugacy is in the actual natural
symplectic model and transported by the given represented lift. -/
theorem even_psp_rootAverage_not_scalar_of_dyadic
    {G ι : Type*} {F : Type} [Group G] [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [CharP F 2]
    {a f j : ℕ} (hf : 2 ≤ f) (hF : Nat.card F = 2^f)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (β : StatedSp a F →* G) (hβ : Function.Injective β)
    (hd : Fintype.card ι = 2^j) {w : LongRootSpace a F} (hw : w ≠ 0) :
    ∀ z : ℂ, rootAverage ρ β w ≠ z • (1 : Mat ι) := by
  classical
  let C := Multiplicative F
  let k := β.comp (longRootHom w)
  let τ := MultiplicityBellForms.representation ρ
  let η : Representation ℂ C (ι → ℂ) := τ.comp k
  have hC : Fintype.card C=2^f := Fintype.card_eq_nat_card.trans hF
  have hC4 : 4 ≤ Fintype.card C := by
    rw [hC]
    exact (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hf)
  have hCodd : Odd (Fintype.card C-1) := by
    rw [hC]
    exact Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.2 ⟨even_two,by omega⟩) odd_one
  have hnd : ¬ (Fintype.card C-1) ∣ finrank ℂ (ι → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card,hd]
    intro h
    have hc : Nat.Coprime (Fintype.card C-1) 2 := Nat.coprime_two_right.mpr hCodd
    have h₁ := Nat.eq_one_of_dvd_coprimes (hc.pow_right j) (dvd_refl _) h
    omega
  have hexp (c : C) : c^2=1 := by
    change 2 • c.toAdd=(0:F)
    rw [←Nat.cast_smul_eq_nsmul F,CharP.cast_eq_zero F 2,zero_smul]
  have hConj₁ (t : F) (ht : t ≠ 0) :
      ∃ g : G, g*k (Multiplicative.ofAdd 1)*g⁻¹=k (Multiplicative.ofAdd t) := by
    obtain ⟨c,hc⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) t
    have hc0 : c ≠ 0 := fun he => ht (by simpa [he] using hc)
    obtain ⟨s,hs⟩ := exists_spEnd_eq hw (smul_ne_zero hc0 hw)
    refine ⟨β s,?_⟩
    change β s * β (spTransvection w 1) * (β s)⁻¹ = β (spTransvection w t)
    rw [←map_inv,←map_mul,←map_mul,CFSG.RankThree.PartOne.CTP.spTransvection_conj,
      hs,CFSG.RankThree.PartOne.CTP.spTransvection_smul,mul_one,←hc]
  have hConj (s t : C) (hs : s ≠ 1) (ht : t ≠ 1) :
      ∃ g : G, g*k s*g⁻¹=k t := by
    obtain ⟨g,hg⟩ := hConj₁ s.toAdd (show s.toAdd ≠ 0 from hs)
    obtain ⟨h,hh⟩ := hConj₁ t.toAdd (show t.toAdd ≠ 0 from ht)
    have hsg : k s=g*k (Multiplicative.ofAdd 1)*g⁻¹ := hg.symm
    have htg : k t=h*k (Multiplicative.ofAdd 1)*h⁻¹ := hh.symm
    refine ⟨h*g⁻¹,?_⟩
    rw [hsg,htg]
    group
  have hnz : η.invariants ≠ ⊥ := invariants_ne_bot_of_conjugate_involutions τ k hexp hConj hnd
  letI : Invertible (Fintype.card C:ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hAvg : Matrix.toLin' (rootAverage ρ β w) = η.averageMap := by
    unfold rootAverage
    rw [map_smul,map_sum]
    rw [show Fintype.card F = Fintype.card C from (Fintype.card_multiplicative F).symm]
    change (Fintype.card C:ℂ)⁻¹ • (∑ t : F, η (Multiplicative.ofAdd t)) = η.averageMap
    have hSum : (∑ t : F, η (Multiplicative.ofAdd t)) = ∑ c : C, η c :=
      (Multiplicative.ofAdd : F ≃ C).bijective.sum_comp _
    rw [hSum]
    simp only [Representation.averageMap,GroupAlgebra.average,map_smul,map_sum,
      Representation.asAlgebraHom_of,invOf_eq_inv]
  intro z hz
  have hη : η.averageMap = z • (1 : Module.End ℂ (ι → ℂ)) := by
    rw [←hAvg,hz,map_smul,Matrix.toLin'_one,Module.End.one_eq_id]
  obtain ⟨x,hx,hx0⟩ := η.invariants.ne_bot_iff.mp hnz
  have hfix := η.averageMap_id x hx
  rw [hη] at hfix
  have hz1 : z=1 := smul_left_injective ℂ hx0 (by simpa using hfix)
  have htop : η.invariants = ⊤ := by
    exact top_unique fun y _ => by
      have h := η.averageMap_invariant y
      rwa [hη,hz1,one_smul,Module.End.one_apply] at h
  have he : η (Multiplicative.ofAdd (1:F)) = 1 := by
    apply LinearMap.ext
    intro y
    have hy : y ∈ η.invariants := htop.symm ▸ Submodule.mem_top
    exact hy _
  apply even_root_nontrivial hw
  apply hβ
  apply hρ
  apply Subtype.ext
  simp only [map_one]
  change (ρ (β (spTransvection w 1))).val = (1 : Mat ι)
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_one,←Module.End.one_eq_id]
  exact he

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
