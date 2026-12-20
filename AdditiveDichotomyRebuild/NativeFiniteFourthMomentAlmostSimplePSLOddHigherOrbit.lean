import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSLOddHigherOriginal
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormSpectrum
import CFSG.LocalAnalysis.ComponentInitial.LinearHigherExtremalParabolics
import CFSG.LocalAnalysis.ComponentInitial.LinearModelOuterTwoPart

/-! The orbit of the actual line-radical average is bounded by the
projective line index and the available outer automorphisms. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.SpecialLinear
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Module Representation Matrix
open scoped Matrix MatrixGroups BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] {m : ℕ}

def slRowAverageMat (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : SL(m+2,F) →* G) : Mat ι :=
  (Fintype.card (LineRow m F) : ℂ)⁻¹ •
    ∑ v : LineRow m F, (ρ (β (slRowTranslation v))).val

private theorem slRowTranslation_inv (v : LineRow m F) :
    (slRowTranslation v)⁻¹ = slRowTranslation (-v) :=
  (slRowTranslationHom (m := m) (F := F)).map_inv (Multiplicative.ofAdd v) |>.symm

private theorem slRowTranslationPerm {s : SL(m+2,F)}
    (hs : s ∈ Subgroup.normalizer (firstRowRadical m F : Set SL(m+2,F))) :
    ∃ e : Equiv.Perm (LineRow m F), ∀ v,
      s * slRowTranslation v * s⁻¹ = slRowTranslation (e v) := by
  classical
  let R := firstRowRadical m F
  let φ : Multiplicative (LineRow m F) →* R :=
    slRowTranslationHom.codRestrict R (fun v => slRowTranslation_mem_firstRowRadical v.toAdd)
  have hφinj : Function.Injective φ := by
    intro x y h
    exact congrArg Multiplicative.ofAdd
      (slRowTranslation_injective (congrArg Subtype.val h))
  have hφsurj : Function.Surjective φ := by
    intro x
    have hx : x.val ∈ slRowTranslationHom.range :=
      (slRowTranslation_range_eq_firstRowRadical (m := m) (F := F)).symm ▸ x.property
    obtain ⟨v,hv⟩ := hx
    exact ⟨v,Subtype.ext hv⟩
  let θ := MulEquiv.ofBijective φ ⟨hφinj,hφsurj⟩
  let α := R.normalizerMonoidHom ⟨s,hs⟩
  let e : Equiv.Perm (LineRow m F) :=
    θ.toEquiv.trans (α.toEquiv.trans θ.symm.toEquiv)
  refine ⟨e, fun v => ?_⟩
  have he := congrArg Subtype.val (θ.apply_symm_apply (α (θ (Multiplicative.ofAdd v))))
  exact he.symm

private theorem slRowAverageMat_conjugates
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : SL(m+2,F) →* G) (g : G)
    (e : Equiv.Perm (LineRow m F))
    (he : ∀ v, g * β (slRowTranslation v) * g⁻¹ = β (slRowTranslation (e v))) :
    conjugationRepresentation (matrixUnitHom ρ) g (slRowAverageMat ρ β) =
      slRowAverageMat ρ β := by
  let a := matrixUnitHom ρ
  have ht (v : LineRow m F) :
      conjugationRepresentation a g (ρ (β (slRowTranslation v))).val =
        (ρ (β (slRowTranslation (e v)))).val := by
    change (a g : Mat ι) * (a (β (slRowTranslation v)) : Mat ι) * (↑(a g)⁻¹ : Mat ι) = _
    rw [← Units.val_mul,← Units.val_mul,← map_inv,← map_mul,← map_mul,he]
    rfl
  unfold slRowAverageMat
  change conjugationRepresentation a g _ = _
  simp only [map_smul,map_sum,ht]
  exact congrArg ((Fintype.card (LineRow m F) : ℂ)⁻¹ • ·)
    (e.bijective.sum_comp (fun v : LineRow m F => (ρ (β (slRowTranslation v))).val))

theorem slRowAverageMat_formAdjoint_fixed (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : SL(m+2,F) →* G) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι)) :
    formAdjoint B (slRowAverageMat ρ β) = slRowAverageMat ρ β := by
  let u := matrixUnitHom ρ
  have ht (v : LineRow m F) : formAdjoint B (ρ (β (slRowTranslation v))).val =
      (ρ (β (slRowTranslation (-v)))).val := by
    change formAdjoint B (u (β (slRowTranslation v)) : Mat ι) =
      (u (β (slRowTranslation (-v))) : Mat ι)
    rw [formAdjoint_representation u B hB,← map_inv β,slRowTranslation_inv]
  unfold slRowAverageMat
  simp only [map_smul,map_sum,ht]
  exact congrArg ((Fintype.card (LineRow m F) : ℂ)⁻¹ • ·)
    ((Equiv.neg (LineRow m F)).bijective.sum_comp
      (fun v : LineRow m F => (ρ (β (slRowTranslation v))).val))

section Model

variable {G : Type} [Group G]

/-- Calculate the dimension bound of the actual conjugation constituent
from one nonscalar represented line-radical average. -/
theorem psl_original_component_bound_of_row_average [Fintype G] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hm : 1 ≤ m) (hK : LieModel A.simpleSubgroup .PSL (m+2) p f)
    (hF : Nat.card F = p^f)
    (u : A.simpleSubgroup ≃* LinearFlag.projectiveSL (m+2) F)
    (b : SL(m+2,F) →* socleLift A)
    (hb : u.toMonoidHom.comp ((socleLiftProjection A).comp b) = LinearFlag.proj (m+2) F)
    (hAvg : ∀ c : ℂ, slRowAverage ((MultiplicityBellForms.representation ρ).comp
        ((socleLift A).subtype.comp b)) ≠ c • (1 : Module.End ℂ (ι → ℂ)))
    (hmem : (traceFree (slRowAverageMat ρ ((socleLift A).subtype.comp b))).val ∈ W.toSubmodule) :
    ∃ N : ℕ, (N : ℚ) = (((p^f : ℕ) : ℚ)^(m+2)-1)/(((p^f : ℕ) : ℚ)-1) ∧
      finrank ℂ W.toSubmodule ≤ (2*f*Nat.gcd (m+2) (p^f-1))*N := by
  classical
  let β := (socleLift A).subtype.comp b
  let q := QuotientGroup.mk' (Subgroup.center G)
  let P := LinearFlag.projStabilizer (slFirstLine m F)
  let J₀ := P.comap u.toMonoidHom
  let J := (J₀.map A.simpleSubgroup.subtype).comap q
  let M := slRowAverageMat ρ β
  let v : W.toSubmodule := ⟨(traceFree M).val,hmem⟩
  let σ := W.toRepresentation
  have hv : v ≠ 0 := by
    intro h
    have he : (traceFree M).val = 0 := congrArg Subtype.val h
    have hMs : M = (Matrix.trace M / (Fintype.card ι : ℂ)) • 1 := sub_eq_zero.mp he
    apply hAvg (Matrix.trace M / (Fintype.card ι : ℂ))
    have hh := congrArg Matrix.toLin' hMs
    have htoLin (g : G) : MultiplicityBellForms.representation ρ g =
        Matrix.toLin' (ρ g).val := rfl
    simpa only [M,slRowAverageMat,slRowAverage,β,MonoidHom.comp_apply,
      htoLin,map_smul,map_sum,Matrix.toLin'_one,
      Module.End.one_eq_id] using hh
  have hfix (g : G) (hg : g ∈ J) : σ g v = v := by
    obtain ⟨h,hh,hg'⟩ := (Subgroup.mem_map.mp (show q g ∈ J₀.map A.simpleSubgroup.subtype from hg))
    obtain ⟨s,hs,hu⟩ := (Subgroup.mem_map.mp (show u h ∈ P from hh))
    have hbs : socleLiftProjection A (b s) = h := by
      apply u.injective
      exact (DFunLike.congr_fun hb s).trans hu
    have hq : q (β s) = q g := (congrArg Subtype.val hbs).trans hg'
    let z := (β s)⁻¹*g
    have hz : z ∈ Subgroup.center G := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q ((β s)⁻¹*g) = 1
      rw [map_mul,map_inv,hq,inv_mul_cancel]
    have hgdec : g = β s * z := by dsimp [z]; group
    obtain ⟨e,he⟩ := slRowTranslationPerm (slFirstRow_normalized_by_stabilizer hs)
    have hconj (w : LineRow m F) :
        g * β (slRowTranslation w) * g⁻¹ = β (slRowTranslation (e w)) := by
      let u' := β (slRowTranslation w)
      have hzU : z*u' = u'*z := (Subgroup.mem_center_iff.mp hz u').symm
      change g*u'*g⁻¹ = _
      calc
        g*u'*g⁻¹ = β s*(z*u'*z⁻¹)*(β s)⁻¹ := by rw [hgdec]; group
        _ = β s*u'*(β s)⁻¹ := by rw [hzU,mul_assoc u',mul_inv_cancel,mul_one]
        _ = β (slRowTranslation (e w)) := by
          dsimp only [u']
          rw [← map_inv,← map_mul,← map_mul,he]
    apply Subtype.ext
    change conjugationRepresentation (matrixUnitHom ρ) g (traceFree M).val = _
    rw [traceFree_conjugation,slRowAverageMat_conjugates ρ β g e hconj]
  let l : (G ⧸ J) → W.toSubmodule :=
    Quotient.lift (fun g : G => σ g v) (fun g g' h => by
      have hh : g⁻¹*g' ∈ J := (QuotientGroup.leftRel_apply).mp h
      calc
        σ g v = σ g (σ (g⁻¹*g') v) := by rw [hfix _ hh]
        _ = σ (g*(g⁻¹*g')) v :=
          (congrArg (fun T : Module.End ℂ W.toSubmodule => T v)
            (map_mul σ g (g⁻¹*g'))).symm
        _ = σ g' v := by rw [mul_inv_cancel_left])
  have hspan : Submodule.span ℂ (Set.range l) = ⊤ :=
    span_eq_top_of_irreducible_orbit σ hv l (fun g => ⟨QuotientGroup.mk g,rfl⟩)
  let : Fintype (G ⧸ J) := Fintype.ofFinite _
  have hsurj : Function.Surjective (Fintype.linearCombination ℂ l) := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination,hspan]
  have hdim := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_eq_nat_card] at hdim
  change finrank ℂ W.toSubmodule ≤ J.index at hdim
  have hJ : J.index = P.index * A.simpleSubgroup.index := by
    dsimp only [J,J₀]
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _),
      Subgroup.index_map_subtype,Subgroup.index_comap_of_surjective _ u.surjective]
  have hP : (P.index : ℚ) = (((p^f : ℕ) : ℚ)^(m+2)-1)/(((p^f : ℕ) : ℚ)-1) := by
    dsimp only [P]
    rw [LinearFlag.index_projStabilizer,slFirstLine_finrank,
      LinearFlag.gaussianCoeff_one,hF]
  obtain ⟨-, -, -, -, hout⟩ := linear_model_outer_two_part_bound A.simpleSubgroup (m+2) p f
    (hK.statedClassicalModel (by decide))
  have hf : 0 < f := hK.admissible.2.1
  have hGcd : 0 < Nat.gcd (m+2) (p^f-1) :=
    Nat.gcd_pos_of_pos_left _ (by omega)
  have hBound : 0 < 2*f*Nat.gcd (m+2) (p^f-1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) hf) hGcd
  have hi := Nat.le_of_dvd hBound
    ((index_dvd_card_outer A).trans (hout (by omega)))
  refine ⟨P.index,hP,?_⟩
  rw [hJ] at hdim
  exact hdim.trans ((Nat.mul_le_mul_left P.index hi).trans_eq (Nat.mul_comm _ _))

/-- On the original odd-degree representation, a nontrivial component
containing the trace-free line average has the actual projective index bound. -/
theorem psl_higher_odd_original_component_bound [Fintype G] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ) (hd : Odd (Fintype.card ι))
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 1 ≤ m) (hp2 : p ≠ 2) (hsmall : p^f = 3 → 4 ≤ m+2)
    (hK : LieModel A.simpleSubgroup .PSL (m+2) p f)
    (hmem : ∀ {F : Type} [Field F] [Fintype F] (β : SL(m+2,F) →* G),
      (traceFree (slRowAverageMat ρ β)).val ∈ W.toSubmodule) :
    (p^f)^(m+1)-1 ≤ Fintype.card ι ∧
      ∃ N : ℕ, (N : ℚ) = (((p^f : ℕ) : ℚ)^(m+2)-1)/(((p^f : ℕ) : ℚ)-1) ∧
        finrank ℂ W.toSubmodule ≤ (2*f*Nat.gcd (m+2) (p^f-1))*N := by
  obtain ⟨hdegree,F,_,_,hF,u,b,hb,hAvg⟩ :=
    psl_higher_odd_original_row_average ρ hρ hd A (MulEquiv.refl _) hm hp2 hsmall hK
  exact ⟨hdegree, psl_original_component_bound_of_row_average ρ W A hm hK hF u b hb hAvg
    (hmem ((socleLift A).subtype.comp b))⟩

end Model

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
