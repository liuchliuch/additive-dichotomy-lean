import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherOriginal

/-! Arbitrary-field point-radical weights in the original covered unitary group. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeResidualAlmostSimple
open CFSG.Blueprint CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open CFSG.LocalAnalysis.ComponentInitial
open Representation Module
open scoped commutatorElement
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {F : Type} [Field F] [Finite F] {p f m : ℕ} [Fact p.Prime] [CharP F p]
variable (hF : Nat.card F=(p^f)^2)

local notation "σ₀" => unitaryInvolution F p f
local notation "hσ" => unitaryInvolution_involutive hF
local notation "S" => SU σ₀ (m+2)
local notation "R" => radical σ₀ hσ (m := m)
local notation "Z" => center0 σ₀ hσ (m := m)

private theorem unitary_radical_middle_surjective :
    Function.Surjective (fun x : R => qθ σ₀ x.val) := by
  intro w
  let a := aform σ₀ (midExt w) (midExt w)
  have ha : σ₀ (-a)= -a := by rw [map_neg,map_aform σ₀ hσ]
  obtain ⟨c,hc⟩ := (CFSG.ClassicalGroups.Unitary.isUnitaryInvolution_unitaryInvolution hF).trace_surj _ ha
  have hp : IsRadParam σ₀ (midExt w) c := ⟨midExt_zero_apply _,midExt_last _,by
    change c+σ₀ c+a=0
    rw [hc,neg_add_cancel]⟩
  let g := eSU σ₀ hσ hp.2.1 hp.2.2
  have hg := mat_eSU σ₀ hσ hp.2.1 hp.2.2
  refine ⟨⟨g,midExt w,c,hp,hg⟩,?_⟩
  change qθ σ₀ g = w
  rw [qθ_of_eq hp.1 hg]
  funext j
  exact midExt_mid w j

include hF in
private theorem unitary_skew_trace_surjective :
    ∀ c ∈ traceZero σ₀, ∃ t : F, t-σ₀ t=c := by
  intro c hc
  obtain ⟨x,hx⟩ := (CFSG.ClassicalGroups.Unitary.isUnitaryInvolution_unitaryInvolution hF).exists_ne
  let δ := x-σ₀ x
  have hδ₀ : δ≠0 := sub_ne_zero.mpr hx.symm
  have hδ : σ₀ δ= -δ := by
    change σ₀ (x-σ₀ x)= -(x-σ₀ x)
    calc
      σ₀ (x-σ₀ x) = σ₀ x-σ₀ (σ₀ x) := map_sub σ₀ _ _
      _ = σ₀ x-x := congrArg (σ₀ x-·) (hσ x)
      _ = -(x-σ₀ x) := (neg_sub _ _).symm
  have hc' : σ₀ c= -c := by
    rw [mem_traceZero] at hc
    linear_combination hc
  refine ⟨(c/δ)*x,?_⟩
  rw [map_mul,map_div₀,hδ,hc',neg_div_neg_eq,← mul_sub,show x-σ₀ x=δ from rfl,
    div_mul_cancel₀ _ hδ₀]

/-- Restriction to the literal covered long root is faithful in the matrix model. -/
theorem actual_unitary_root_representation_injective
    {G ι : Type*} [Group G] [Finite G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (j : A.simpleSubgroup ≃* StatedProj (StatedSU (m+2) (p^f) F))
    (b : S →* socleLift A)
    (hb : j.toMonoidHom.comp ((socleLiftProjection A).comp b)=standardProjective hF)
    (hf : 1≤f) :
    Function.Injective ((MultiplicityBellForms.representation ρ).comp
      ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z)))) := by
  intro x y he
  have hLift : b x.val=b y.val := by
    apply Subtype.ext
    exact hρ (Subtype.ext (Matrix.toLin'.injective he))
  apply root_projective_injective hF hf
  have h₁ (z : S) := DFunLike.congr_fun hb z
  exact (h₁ x.val).symm.trans
    ((congrArg (fun z => j (socleLiftProjection A z)) hLift).trans (h₁ y.val))

/-- The defining-characteristic point radical gives the original complex
degree lower bound for all field characteristics. -/
theorem actual_unitary_radical_degree
    {G ι : Type*} [Group G] [Finite G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (j : A.simpleSubgroup ≃* StatedProj (StatedSU (m+2) (p^f) F))
    (b : S →* socleLift A)
    (hb : j.toMonoidHom.comp ((socleLiftProjection A).comp b)=standardProjective hF)
    (hf : 1≤f) (hm : 2 ≤ m) :
    (p^f-1)*(p^f)^m≤Fintype.card ι := by
  classical
  let h : UnitaryFieldData p f F := ⟨Fact.out,hf,by
    rw [hF,← pow_mul,Nat.mul_comm f 2]⟩
  obtain ⟨ζ,hζ⟩ := exists_traceZero_ne_zero hF
  letI : Nontrivial (traceZero σ₀) := ⟨⟨ζ,0,fun he => hζ (congrArg Subtype.val he)⟩⟩
  let W := Subgroup.center R
  have hθ := unitary_radical_middle_surjective (m := m) hF
  have hskew := unitary_skew_trace_surjective hF
  let eZ : W ≃* Z := radicalCenterEquivRoot_of_trace hσ hθ hskew
  have heZ (z : W) : (eZ z).val = z.val.val := rfl
  let cZ : Z ≃* Multiplicative h.fixedField :=
    (rootCoordinate hσ).trans (traceZeroEquivFixed h ζ hζ).toMultiplicative
  let eW := eZ.trans cZ
  let τ : Representation ℂ S (ι → ℂ) :=
    (MultiplicityBellForms.representation ρ).comp ((socleLift A).subtype.comp b)
  let T := Multiplicative (Fin m → F)
  let π : R →* T :=
    { toFun := fun x => Multiplicative.ofAdd (qθ σ₀ x.val)
      map_one' := congrArg Multiplicative.ofAdd qθ_one
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (qθ_mul x.property y.property) }
  have hπ : Function.Surjective π := fun y => hθ y.toAdd
  have hπW : π.ker=W := by
    ext x
    change Multiplicative.ofAdd (qθ σ₀ x.val) = Multiplicative.ofAdd 0 ↔ x∈W
    exact Multiplicative.ofAdd.injective.eq_iff.trans
      (mem_center_radical_iff_of_trace hσ hθ hskew x).symm
  have hZ : Nat.card W=p^f := by
    rw [Nat.card_congr eZ.toEquiv,card_center0,card_traceZero hF]
  have hRC : Nat.card R = (p^f)^(1+2*m) := by
    have hi : W.index=Nat.card T := by
      rw [← hπW]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv
    rw [← W.card_mul_index,hZ,hi]
    change p^f*Nat.card (Fin m → F)=(p^f)^(1+2*m)
    rw [Nat.card_fun,Nat.card_fin,hF,← pow_mul,pow_add,pow_one]
  have hComm : ∀ x ∉ W, ∀ z : W, ∃ y : R, ⁅y,x⁆=z.val := by
    intro x hx z
    have hx' : qθ σ₀ x.val≠0 := fun he => hx ((mem_center_radical_iff_of_trace hσ hθ hskew x).mpr he)
    obtain ⟨y,hy⟩ := radical_exists_commutator_eq_of_trace hσ hθ hskew x hx' (eZ z)
    exact ⟨y,Subtype.ext hy⟩
  have hScale (u : h.fixedFieldˣ) : ∃ g : S, ∀ z : W,
      g⁻¹*z.val.val*g=(eW.symm (Multiplicative.ofAdd ((u : h.fixedField)*(eW z).toAdd))).val.val := by
    obtain ⟨g,hg,hc⟩ := exists_levi_fixedField_action h hσ hm u
    refine ⟨g⁻¹,fun z => ?_⟩
    let x : Z := eZ z
    have hnorm : g ∈ Subgroup.normalizer (Z : Set S) := levi_le_normalizer_center0 hg
    let y : Z := ⟨g*x.val*g⁻¹,(Subgroup.mem_normalizer_iff.mp hnorm _).mp x.property⟩
    let w := eW.symm (Multiplicative.ofAdd ((u : h.fixedField) * (eW z).toAdd))
    have hy : cZ y=cZ (eZ w) := by
      change cZ y=eW w
      rw [MulEquiv.apply_symm_apply]
      apply Subtype.ext
      change qc σ₀ y.val/(ζ:F)=(u:h.fixedField).val*(qc σ₀ x.val/(ζ:F))
      rw [show qc σ₀ y.val=(u:h.fixedField).val*qc σ₀ x.val from hc x,mul_div_assoc]
    simpa only [y,x,w,heZ,inv_inv] using congrArg Subtype.val (cZ.injective hy)
  have hη := actual_unitary_root_representation_injective hF ρ hρ A j b hb hf
  have hnon : ∃ z : W, τ z.val.val≠1 := by
    refine ⟨eZ.symm ((rootCoordinate hσ).symm (Multiplicative.ofAdd ζ)),?_⟩
    intro he
    have hz : (rootCoordinate (m := m) hσ).symm (Multiplicative.ofAdd ζ)=1 := hη (by
      simpa [τ,eZ,radicalCenterEquivRoot_of_trace] using he)
    have he' := congrArg (fun z : Z => ((rootCoordinate hσ z).toAdd : F)) hz
    exact hζ (by simpa using he')
  have hd := (odd_psu_radical_weight_data τ R eW hRC hZ hComm hScale hnon).1
  simpa only [finrank_fintype_fun_eq_card] using hd

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
