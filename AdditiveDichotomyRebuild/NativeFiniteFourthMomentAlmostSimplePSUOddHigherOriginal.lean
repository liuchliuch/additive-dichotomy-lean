import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherCover
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherLevi
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherWeights

/-! The radical degree and nonscalar root average of the original represented layer. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeResidualAlmostSimple CFSG.Blueprint CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open CFSG.LocalAnalysis.ComponentInitial
open Module Representation
open scoped commutatorElement
noncomputable section
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false

theorem averageMap_not_scalar {Z V : Type*} [Group Z] [Fintype Z]
    [AddCommGroup V] [Module ℂ V] [Invertible (Fintype.card Z : ℂ)]
    (η : Representation ℂ Z V) (hbot : η.invariants ≠ ⊥) (htop : η.invariants ≠ ⊤) :
    ∀ c : ℂ, η.averageMap ≠ c • (1 : Module.End ℂ V) := by
  intro c hc
  obtain ⟨x,hx,hx0⟩ := η.invariants.ne_bot_iff.mp hbot
  have hfix := η.averageMap_id x hx
  rw [hc] at hfix
  have hc₁ : c = 1 := smul_left_injective ℂ hx0 (by simpa using hfix)
  apply htop
  apply eq_top_iff.mpr
  intro y _
  have hy := η.averageMap_invariant y
  rwa [hc,hc₁,one_smul,Module.End.one_apply] at hy

section Actual

variable {F : Type} [Field F] [Finite F] {p f m : ℕ} [Fact p.Prime] [CharP F p]
variable (hF : Nat.card F = (p^f)^2)

local notation "σ₀" => unitaryInvolution F p f
local notation "S" => SU σ₀ (m+2)
local notation "hσ" => unitaryInvolution_involutive hF
local notation "Z" => center0 σ₀ hσ (m := m)

theorem root_pow_defining_prime (z : Z) : z.val ^ p = 1 := by
  have hpZ : z ^ p = 1 := by
    apply (rootCoordinate hσ).injective
    rw [map_pow,map_one]
    change p • (rootCoordinate hσ z).toAdd = 0
    apply Subtype.ext
    change p • ((rootCoordinate hσ z).toAdd : F) = 0
    rw [← Nat.cast_smul_eq_nsmul F,CharP.cast_eq_zero F p,zero_smul]
  exact congrArg Subtype.val hpZ

theorem root_projective_injective (hf : 1 ≤ f) :
    Function.Injective (fun z : Z => standardProjective hF z.val) := by
  intro z z' he
  dsimp only at he
  have hz : standardProjective hF (z*z'⁻¹ : Z).val = 1 := by
    change (standardProjective hF).comp (Subgroup.subtype Z) (z*z'⁻¹) = 1
    rw [map_mul,map_inv]
    change standardProjective hF z.val * (standardProjective hF z'.val)⁻¹ = 1
    rw [he,mul_inv_cancel]
  have hA := pow_card_units_eq_one_of_projective hF _ hz
  have hB := root_pow_defining_prime hF (z*z'⁻¹)
  have hOne : (z*z'⁻¹ : Z).val = 1 :=
    orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (prime_coprime_card_units hF hf)
      (orderOf_dvd_of_pow_eq_one hB) (orderOf_dvd_of_pow_eq_one hA))
  exact mul_inv_eq_one.mp (Subtype.ext hOne)

def unitaryRootAverage {V : Type*} [AddCommGroup V] [Module ℂ V]
    (η : Representation ℂ Z V) : Module.End ℂ V := by
  classical
  letI : Fintype Z := Fintype.ofFinite Z
  letI : Invertible (Fintype.card Z : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact η.averageMap

open Multiplicative in
/-- The represented root is detected in the original unitary group. Its
actual fixed-point projector is nonscalar in odd or defining-coprime degree. -/
theorem actual_unitary_root_degree_and_average_if {G ι : Type*} [Group G] [Finite G]
    [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (e : A.simpleSubgroup ≃* StatedProj (StatedSU (m+2) (p^f) F))
    (b : S →* socleLift A)
    (hb : e.toMonoidHom.comp ((socleLiftProjection A).comp b) = standardProjective hF)
    (hf : 1 ≤ f) (hp2 : p ≠ 2) (hm : 2 ≤ m) :
    (p^f-1)*(p^f)^m ≤ Fintype.card ι ∧
      ((Odd (Fintype.card ι) ∨ ¬ (p^f)^m ∣ Fintype.card ι) →
        ∀ c : ℂ, unitaryRootAverage hF ((MultiplicityBellForms.representation ρ).comp
        ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z)))) ≠ c • 1 ) := by
  classical
  have hp := (Fact.out : p.Prime)
  let h : UnitaryFieldData p f F := ⟨hp,hf,by rw [hF,←pow_mul,Nat.mul_comm f 2]⟩
  have h2 : (2 : F) ≠ 0 := by
    intro hh
    have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp hh
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left hp.ne_one)
  obtain ⟨ζ,hζ⟩ := exists_traceZero_ne_zero hF
  letI : Nontrivial (traceZero σ₀) := ⟨⟨ζ,0,fun he => hζ (congrArg Subtype.val he)⟩⟩
  let R : Subgroup S := radical σ₀ hσ
  let W := Subgroup.center R
  let eZ : W ≃* Z := radicalCenterEquivRoot hσ h2
  have heZ (z : W) : (eZ z).val=z.val.val := rfl
  have heZsymm (z : Z) : (eZ.symm z).val.val=z.val := rfl
  let cZ : Z ≃* Multiplicative h.fixedField :=
    (rootCoordinate hσ).trans (traceZeroEquivFixed h ζ hζ).toMultiplicative
  let eW := eZ.trans cZ
  let τ : Representation ℂ S (ι → ℂ) :=
    (MultiplicityBellForms.representation ρ).comp ((socleLift A).subtype.comp b)
  have hR : Nat.card R = (p^f)^(1+2*m) := by
    calc
      Nat.card R = Nat.card ((Fin m → F) × traceZero σ₀) :=
        Nat.card_congr (oddRadicalCoordinates hσ h2).symm
      _ = (p^f)^(1+2*m) := by
        rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,hF,card_traceZero hF,← pow_mul,
          pow_add,pow_one,mul_comm]
  have hZ : Nat.card W = p^f := by
    rw [Nat.card_congr eZ.toEquiv,card_center0,card_traceZero hF]
  have hcomm : ∀ x ∉ W, ∀ z : W, ∃ y : R, ⁅y,x⁆ = z.val := by
    intro x hx z
    have hx' : qθ σ₀ x.val ≠ 0 := fun he => hx ((mem_center_radical_iff hσ h2 x).mpr he)
    obtain ⟨y,hy⟩ := radical_exists_commutator_eq hσ h2 x hx' (eZ z)
    exact ⟨y,Subtype.ext hy⟩
  have hscale (u : h.fixedFieldˣ) : ∃ g : S, ∀ z : W,
      g⁻¹ * z.val.val * g =
        (eW.symm (ofAdd ((u : h.fixedField) * (eW z).toAdd))).val.val := by
    obtain ⟨g,hg,hc⟩ := exists_levi_fixedField_action h hσ hm u
    refine ⟨g⁻¹,fun z => ?_⟩
    let x : Z := eZ z
    have hnorm : g ∈ Subgroup.normalizer (Z : Set S) := levi_le_normalizer_center0 hg
    let y : Z := ⟨g*x.val*g⁻¹,(Subgroup.mem_normalizer_iff.mp hnorm _).mp x.property⟩
    let w := eW.symm (ofAdd ((u : h.fixedField) * (eW z).toAdd))
    have hy : cZ y = cZ (eZ w) := by
      change cZ y = eW w
      rw [MulEquiv.apply_symm_apply]
      apply Subtype.ext
      change qc σ₀ y.val / (ζ : F) = (u : h.fixedField).val *
        (qc σ₀ x.val / (ζ : F))
      rw [show qc σ₀ y.val = (u : h.fixedField).val * qc σ₀ x.val from hc x, mul_div_assoc]
    simpa only [y,x,w,heZ,inv_inv] using congrArg Subtype.val (cZ.injective hy)
  have hη : Function.Injective (τ.comp (Subgroup.subtype Z)) := by
    intro z z' hz
    have hbb : b z.val = b z'.val := by
      apply Subtype.ext
      exact hρ (Subtype.ext (Matrix.toLin'.injective hz))
    apply root_projective_injective hF hf
    have he (x : S) := DFunLike.congr_fun hb x
    exact (he _).symm.trans ((congrArg (fun x => e (socleLiftProjection A x)) hbb).trans (he _))
  have hnon : ∃ z : W, τ z.val.val ≠ 1 := by
    refine ⟨eZ.symm ((rootCoordinate hσ).symm (ofAdd ζ)), ?_⟩
    intro hbad
    have hz : (rootCoordinate (m := m) hσ).symm (ofAdd ζ) = 1 := hη (by
      change τ ((rootCoordinate (m := m) hσ).symm (ofAdd ζ)).val=τ (1 : S)
      rw [map_one]
      simpa only [heZsymm] using hbad)
    have he := congrArg (fun z : Z => ((rootCoordinate hσ z).toAdd : F)) hz
    exact hζ (by simpa using he)
  obtain ⟨hdeg,k,hk,hkdiv,hkdim⟩ := odd_psu_radical_weight_data τ R eW hR hZ hcomm hscale hnon
  refine ⟨by simpa only [finrank_fintype_fun_eq_card] using hdeg,?_⟩
  intro hd
  have hfix := odd_psu_center_invariants_ne_bot_of_weight_data τ R hkdiv hkdim
    (by
      rw [finrank_fintype_fun_eq_card]
      exact hd.imp (fun hι => ⟨(hp.odd_of_ne_two hp2).pow,hι⟩) id)
  let η : Representation ℂ Z (ι → ℂ) := τ.comp (Subgroup.subtype Z)
  have heq : Representation.invariants η =
      Representation.invariants ((τ.comp R.subtype).comp W.subtype) := by
    ext v
    constructor
    · intro hv z
      have hv' : τ (eZ z).val v=v := hv (eZ z)
      rw [heZ] at hv'
      exact hv'
    · intro hv z
      have hv' : τ (eZ.symm z).val.val v=v := hv (eZ.symm z)
      rw [heZsymm] at hv'
      exact hv'
  have htop : η.invariants ≠ ⊤ := by
    intro he
    obtain ⟨z,hz⟩ := hnon
    apply hz
    apply LinearMap.ext
    intro v
    exact (he.symm ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ (ι → ℂ))) :
      v ∈ η.invariants) (eZ z)
  letI : Fintype Z := Fintype.ofFinite Z
  letI : Invertible (Fintype.card Z : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact averageMap_not_scalar η (heq.symm ▸ hfix) htop

/-- The ordinary root average in its original odd or defining-coprime degree range. -/
theorem actual_unitary_root_degree_and_average {G ι : Type*} [Group G] [Finite G]
    [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (e : A.simpleSubgroup ≃* StatedProj (StatedSU (m+2) (p^f) F))
    (b : S →* socleLift A)
    (hb : e.toMonoidHom.comp ((socleLiftProjection A).comp b) = standardProjective hF)
    (hf : 1 ≤ f) (hp2 : p ≠ 2) (hm : 2 ≤ m)
    (hd : Odd (Fintype.card ι) ∨ ¬ (p^f)^m ∣ Fintype.card ι) :
    (p^f-1)*(p^f)^m ≤ Fintype.card ι ∧
      ∀ c : ℂ, unitaryRootAverage hF ((MultiplicityBellForms.representation ρ).comp
        ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z)))) ≠ c • 1 := by
  obtain ⟨hdeg,havg⟩ := actual_unitary_root_degree_and_average_if hF ρ hρ A e b hb hf hp2 hm
  exact ⟨hdeg,havg hd⟩

end Actual
end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
