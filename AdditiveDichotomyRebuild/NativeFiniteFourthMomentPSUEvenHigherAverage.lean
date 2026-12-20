import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUEvenRootCharacter
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUEvenHigherRadical
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherOrbit
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherStabilizerIndex

/-! Every represented long-root subgroup has fixed vectors in even characteristic. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUEvenHigher

open NativeResidualAlmostSimple NativeCoprimeCentralRootLift PSUOddHigher
open CFSG.Blueprint CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open Representation Matrix Module
open scoped Matrix Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {F : Type} [Field F] [Finite F] {f m r ε : ℕ} [Fact (Nat.Prime 2)] [CharP F 2]
variable (hF : Nat.card F=(2^f)^2) (h : UnitaryFieldData 2 f F)

local notation "σ₀" => unitaryInvolution F 2 f
local notation "S" => SU σ₀ (m+2)
local notation "Z" => center0 σ₀ (unitaryInvolution_involutive hF) (m := m)
local notation "H" => hypSU h r ε
local notation "I" => hypIsotropicLines h r ε
local notation "E" => (HypIndex r ε → F)

private theorem hypUnitaryRoot_sq {v : E} (hv : hypForm h r ε v v=0) (t : h.traceZero) :
    hypUnitaryRoot h hv t ^ 2=1 := by
  have ht : t+t=0 := by
    apply Subtype.ext
    change (t:F)+(t:F)=0
    rw [← two_mul,show (2:F)=0 from CharP.cast_eq_zero F 2,zero_mul]
  rw [pow_two,hypUnitaryRoot_mul,ht,hypUnitaryRoot_zero]

private theorem exists_fixed_vector_of_even_standard_root
    {G ι : Type*} [Group G] [Finite G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (j : A.simpleSubgroup ≃* StatedProj (StatedSU (m+2) (2^f) F))
    (b : S →* socleLift A)
    (hb : j.toMonoidHom.comp ((socleLiftProjection A).comp b)=standardProjective hF)
    (hc : Nat.Coprime 2 (Nat.card (socleLiftProjection A).ker))
    (u : StatedProj (StatedSU (m+2) (2^f) F) ≃* hypPSU h r ε)
    (ℓ : S ≃* H) (hℓ : ∀ g, u (standardProjective hF g)=hypProj h r ε (ℓ g))
    (L : I) (hbase : Set.range (fun z : Z => u (standardProjective hF z.val))=lineRootElements h L)
    (hr : 2≤r) :
    Representation.invariants ((MultiplicityBellForms.representation ρ).comp
      ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z)))) ≠ ⊥ := by
  classical
  let B := b.comp ℓ.symm.toMonoidHom
  let τ : Representation ℂ H (ι → ℂ) :=
    (MultiplicityBellForms.representation ρ).comp ((socleLift A).subtype.comp B)
  let P := standardHermitianRootPlane (ε := ε) h hr
  let R := Multiplicative (HermitianRootCoordinates h)
  let η : Representation ℂ R (ι → ℂ) := τ.comp (hermitianPlaneHom h P)
  let W (χ : R →* ℂˣ) := CFSG.FeitThompson.Representation.characterSpace η χ
  have hC : DirectSum.IsInternal W := CFSG.FeitThompson.Representation.directSum_characterSpace η
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨χ,hχ⟩ : ∃ χ, W χ≠⊥ := by
    by_contra! he
    have htop : (⊤ : Submodule ℂ (ι → ℂ)) ≤ ⊥ := by
      rw [← hC.submodule_iSup_eq_top]
      exact iSup_le (fun χ => le_of_eq (he χ))
    exact top_ne_bot (le_antisymm htop bot_le)
  obtain ⟨x,hx,hx₀⟩ := (W χ).ne_bot_iff.mp hχ
  obtain ⟨a,ha,hχa⟩ := exists_hermitianPlane_character_trivial_on_long_root h P χ
  let v := P.embedding a
  have hv : hypForm h r ε v v=0 := P.orthogonal a a
  have hfix (t : h.traceZero) : τ (hypUnitaryRoot h hv t) x=x := by
    obtain ⟨c,hc,hχc⟩ := hχa t
    have he := (CFSG.FeitThompson.Representation.mem_characterSpace_iff (ρ:=η)).mp
      hx (Multiplicative.ofAdd c)
    change τ (hermitianPlaneHom h P (Multiplicative.ofAdd c)) x= _ at he
    rwa [hc,hχc,Units.val_one,one_smul] at he
  let T : I := ⟨F ∙ v,span_mem_hypIsotropicLines h ha hv⟩
  obtain ⟨k,hk⟩ := hypSU_exists_smul_eq h (lineOrth_self h T) (lineOrth_self h L)
    ((mem_hypIsotropicLines.mp T.property).1.trans (mem_hypIsotropicLines.mp L.property).1.symm)
  have hkv₀ : k • v≠0 := by
    intro hk
    have he := congrArg (fun y : E => k⁻¹ • y) hk
    exact ha (by simpa only [inv_smul_smul,smul_zero] using he)
  have hkv : hypForm h r ε (k • v) (k • v)=0 := by rw [hypForm_smul_smul,hv]
  have hkL : (L : Submodule F E)=F ∙ (k • v) := by
    rw [← hk]
    exact gl_smul_span k.val v
  let y := τ k x
  have hy₀ : y≠0 := by
    intro he
    apply hx₀
    have he' := congrArg (fun v => τ k⁻¹ v) he
    rw [show τ k⁻¹ y=τ (k⁻¹*k) x by rw [map_mul]; rfl,
      inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at he'
    exact he'
  have hProj (a : H) : (j.trans u) (socleLiftProjection A (B a))=hypProj h r ε a := by
    have he := DFunLike.congr_fun hb (ℓ.symm a)
    change j (socleLiftProjection A (B a))=standardProjective hF (ℓ.symm a) at he
    rw [MulEquiv.trans_apply,he,hℓ,MulEquiv.apply_symm_apply]
  have hInvariant (z : Z) :
      ((MultiplicityBellForms.representation ρ).comp
        ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z)))) z y=y := by
    have hz : u (standardProjective hF z.val)∈lineRootElements h L := by
      rw [← hbase]
      exact ⟨z,rfl⟩
    rw [← range_hypProjectiveUnitaryRoot h hkv₀ hkv hkL] at hz
    obtain ⟨c,hc'⟩ := hz
    let w := hypUnitaryRoot h hv c
    have hw : k*w*k⁻¹=hypUnitaryRoot h hkv c := hypUnitaryRoot_conjugation h hv k c
    have he : socleLiftProjection A (B (k*w*k⁻¹))=socleLiftProjection A (b z.val) := by
      apply (j.trans u).injective
      have hz' := DFunLike.congr_fun hb z.val
      change j (socleLiftProjection A (b z.val))=standardProjective hF z.val at hz'
      rw [hProj,hw, MulEquiv.trans_apply,hz']
      exact hc'
    have hW₂ : (B (k*w*k⁻¹))^2=1 := by rw [hw,← map_pow,hypUnitaryRoot_sq h hkv c,map_one]
    have hz₂ : (b z.val)^2=1 := by rw [← map_pow,root_pow_defining_prime hF z,map_one]
    have hLift := unique_pow_lift (socleLiftProjection_ker_central A) hc he hW₂ hz₂
    change (MultiplicityBellForms.representation ρ) (b z.val).val y=y
    rw [← hLift]
    change τ (k*w*k⁻¹) (τ k x)=τ k x
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,Module.End.mul_apply,hfix c]
  intro he
  have hm : y ∈ Representation.invariants ((MultiplicityBellForms.representation ρ).comp
      ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z)))) := hInvariant
  rw [he] at hm
  exact hy₀ hm

/-- The original special-unitary root average is nonscalar, including when the
degree is divisible by the defining-characteristic radical degree. -/
theorem actual_even_unitary_root_average_not_scalar
    {G ι : Type*} [Group G] [Finite G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (j : A.simpleSubgroup ≃* StatedProj (StatedSU (m+2) (2^f) F))
    (b : S →* socleLift A)
    (hb : j.toMonoidHom.comp ((socleLiftProjection A).comp b)=standardProjective hF)
    (hc : Nat.Coprime 2 (Nat.card (socleLiftProjection A).ker))
    (u : StatedProj (StatedSU (m+2) (2^f) F) ≃* hypPSU h r ε)
    (ℓ : S ≃* H) (hℓ : ∀ g, u (standardProjective hF g)=hypProj h r ε (ℓ g))
    (L : I) (hbase : Set.range (fun z : Z => u (standardProjective hF z.val))=lineRootElements h L)
    (hr : 2≤r) :
    ∀ c : ℂ, unitaryRootAverage hF ((MultiplicityBellForms.representation ρ).comp
      ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z)))) ≠ c • 1 := by
  classical
  let η : Representation ℂ Z (ι → ℂ) :=
    (MultiplicityBellForms.representation ρ).comp ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z)))
  letI : Fintype Z := Fintype.ofFinite _
  letI : Invertible (Fintype.card Z : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hη := actual_unitary_root_representation_injective hF ρ hρ A j b hb h.one_le
  have hbot := exists_fixed_vector_of_even_standard_root hF h ρ A j b hb hc u ℓ hℓ L hbase hr
  have htop : η.invariants≠⊤ := by
    intro he
    obtain ⟨ζ,hζ⟩ := exists_traceZero_ne_zero hF
    let z : Z := (rootCoordinate (unitaryInvolution_involutive hF)).symm (Multiplicative.ofAdd ζ)
    have hz : η z=1 := by
      apply LinearMap.ext
      intro v
      exact (he.symm ▸ (Submodule.mem_top : v∈(⊤ : Submodule ℂ (ι → ℂ))) :
        v∈η.invariants) z
    have hz' : z=1 := hη (hz.trans (map_one η).symm)
    have he' := congrArg (fun x : Z => ((rootCoordinate (unitaryInvolution_involutive hF) x).toAdd:F)) hz'
    exact hζ (by simpa [z] using he')
  exact averageMap_not_scalar η hbot htop

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUEvenHigher
