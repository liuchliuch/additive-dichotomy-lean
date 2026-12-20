import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUQuadraticRootTransport
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherOrbit

/-! The weighted geometric roots lift canonically into the original finite group. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeResidualAlmostSimple NativeCoprimeCentralRootLift
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open scoped Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {p f r ε : ℕ} {F : Type} [Field F] (h : UnitaryFieldData p f F)
local notation "K" => h.fixedField
local notation "I" => hypIsotropicLines h r ε
local notation "V" => (HypIndex r ε → F)
local notation "B" => hypForm h r ε

/-- The actual canonical root maps have the same scalar and field
transport as the geometric transvections. -/
theorem exists_actual_unitary_semilinear_root_family {G : Type*} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (u : A.simpleSubgroup ≃* hypPSU h r ε)
    (hc : Nat.Coprime p (Nat.card (socleLiftProjection A).ker))
    (hp₂ : p≠2) (hr : 1≤r) (hε : ε≤1) (hn : 3≤2*r+ε)
    (v : I → V) (hv₀ : ∀ L, v L≠0) (hv : ∀ L, B (v L) (v L)=0)
    (hvL : ∀ L : I, (L : Submodule F V)=F ∙ v L)
    (ζ : h.traceZero) (hζ : (ζ:F)≠0) :
    ∃ (η : G →* Equiv.Perm I) (β : I → Multiplicative K →* socleLift A),
      (∀ L, Function.Injective (β L)) ∧
      (∀ L x, (β L x)^p=1 ∧
        u (socleLiftProjection A (β L x))=unitaryProjectiveRoot h (hv L) ζ hζ x) ∧
      ∀ g L, ∃ (a : Kˣ) (φ : K ≃+* K), ∀ x : K,
        g*(β L (Multiplicative.ofAdd x)).val*g⁻¹ =
          (β (η g L) (Multiplicative.ofAdd ((a:K)*φ x))).val := by
  classical
  let E := socleLift A
  let π := socleLiftProjection A
  letI : A.simpleSubgroup.Normal := A.minimalNormal.1
  letI : E.Normal := inferInstance
  let α := (conjugationModel A.simpleSubgroup u).comp (QuotientGroup.mk' (Subgroup.center G))
  let η := (linePerm h hr hε).comp α
  let q (L : I) := unitaryProjectiveRoot h (hv L) ζ hζ
  let i (L : I) := u.symm.toMonoidHom.comp (q L)
  have hpow (x : Multiplicative K) : x^p=1 := by
    letI : CharP F p := h.charP
    change p • x.toAdd=0
    apply Subtype.ext
    change p • ((x.toAdd : K):F)=0
    rw [← Nat.cast_smul_eq_nsmul F,CharP.cast_eq_zero F p,zero_smul]
  let β (L : I) := liftRootHom (socleLiftProjection_surjective A) (socleLiftProjection_ker_central A)
    h.prime hc (i L) hpow
  have hβ (L : I) (x : Multiplicative K) : π (β L x)=i L x ∧ (β L x)^p=1 :=
    liftRootHom_spec (socleLiftProjection_surjective A) (socleLiftProjection_ker_central A)
      h.prime hc (i L) hpow x
  have hpj (L : I) (x : Multiplicative K) : u (π (β L x))=q L x := by
    rw [(hβ L x).1]
    exact u.apply_symm_apply _
  refine ⟨η,β,?_,fun L x => ⟨(hβ L x).2,hpj L x⟩,?_⟩
  · intro L x y he
    apply unitaryProjectiveRoot_injective h (hv₀ L) (hv L) ζ hζ
    rw [← hpj L x,← hpj L y,he]
  · intro g L
    obtain ⟨a,φ,hα⟩ :=
      unitaryProjectiveRoot_semilinear h hp₂ hr hε hn v hv₀ hv hvL ζ hζ (α g) L
    refine ⟨a,φ,fun x => ?_⟩
    let s := Multiplicative.ofAdd x
    let s' := Multiplicative.ofAdd ((a:K)*φ x)
    let z := MulAut.conjNormal (H := E) g (β L s)
    have hz : z^p=1 := by dsimp only [z]; rw [← map_pow,(hβ L s).2,map_one]
    have he : u (π z)=α g (q L s) := by
      rw [← hpj L s]
      simp only [z,α,MonoidHom.comp_apply,conjugationModel,MonoidHom.coe_mk,OneHom.coe_mk,
        MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
      congr 1
    have hπ : π z=π (β (η g L) s') := u.injective
      (he.trans ((hα x).trans (hpj (η g L) s').symm))
    exact congrArg Subtype.val
      (unique_pow_lift (socleLiftProjection_ker_central A) hc hπ hz (hβ (η g L) s').2)

section BaseRoot

variable [Finite F] [Fact p.Prime] [CharP F p] {m : ℕ} (hF : Nat.card F=(p^f)^2)
local notation "σ" => unitaryInvolution F p f
local notation "hσ" => unitaryInvolution_involutive hF
local notation "Z" => center0 σ hσ (m := m)

include h in
/-- The special-unitary Levi conjugates any two nonidentity elements
of the standard root center. -/
theorem standard_unitary_root_nonidentity_conjugate (hm : 2 ≤ m)
    (x y : Z) (hx : x≠1) (hy : y≠1) :
    ∃ g : SU σ (m+2), g*x.val*g⁻¹=y.val := by
  obtain ⟨ζ,hζ⟩ := exists_traceZero_ne_zero hF
  let c : Z ≃* Multiplicative K :=
    (rootCoordinate hσ).trans (traceZeroEquivFixed h ζ hζ).toMultiplicative
  have hcx : (c x).toAdd≠0 := fun he => hx (c.injective (by
    rw [map_one]
    exact congrArg Multiplicative.ofAdd he))
  have hcy : (c y).toAdd≠0 := fun he => hy (c.injective (by
    rw [map_one]
    exact congrArg Multiplicative.ofAdd he))
  let a : Kˣ := Units.mk0 ((c y).toAdd/(c x).toAdd) (div_ne_zero hcy hcx)
  obtain ⟨g,hg,hscale⟩ := exists_levi_fixedField_action h hσ hm a
  have hnorm : g ∈ Subgroup.normalizer (Z : Set (SU σ (m+2))) :=
    levi_le_normalizer_center0 hg
  let z : Z := ⟨g*x.val*g⁻¹,(Subgroup.mem_normalizer_iff.mp hnorm _).mp x.property⟩
  have hz : c z=c y := by
    apply Subtype.ext
    change qc σ z.val / (ζ:F) = qc σ y.val / (ζ:F)
    rw [show qc σ z.val=(a:K).val*qc σ x.val from hscale x,mul_div_assoc]
    change (((c y).toAdd : F)/((c x).toAdd : F))*((c x).toAdd : F)=((c y).toAdd : F)
    exact div_mul_cancel₀ _ (fun he => hcx (Subtype.ext he))
  exact ⟨g,congrArg Subtype.val (c.injective hz)⟩

end BaseRoot
end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
