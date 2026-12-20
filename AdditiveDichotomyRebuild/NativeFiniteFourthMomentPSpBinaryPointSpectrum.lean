import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenCover
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRootBound

/-! For the actual binary symplectic group, one literal long-root
involution on each natural point generates the unsigned point orbit. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativeClassTwoOperatorSystemRepresentatives
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private theorem binary_field_sum {F M : Type*} [Field F] [Fintype F] [AddCommMonoid M]
    (hF : Nat.card F = 2) (R : F → M) : (∑ t : F, R t) = R 0 + R 1 := by
  classical
  have hU : (Finset.univ : Finset F) = {0,1} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,← Nat.card_eq_fintype_card,hF]
    simp [zero_ne_one]
  rw [hU,Finset.sum_insert (by simp [zero_ne_one]),Finset.sum_singleton]

private theorem root_transvection_ne_one {F : Type} [Field F] {a : ℕ}
    {v : LongRootSpace a F} (hv : v ≠ 0) : spTransvection v 1 ≠ 1 := by
  intro h
  obtain ⟨y,hy⟩ : ∃ y, spForm a F y v ≠ 0 := by
    by_contra! h0
    exact hv (spForm_nondegenerate.2 v h0)
  have ht := congrArg (fun z : StatedSp a F => spEnd z y) h
  change spEnd (spTransvection v 1) y = _ at ht
  rw [spEnd_spTransvection,spEnd_one,Module.End.one_apply,one_mul,add_eq_left] at ht
  exact hv ((smul_eq_zero.mp ht).resolve_left hy)

private theorem rootAverage_binary_not_scalar {G ι : Type*} {F : Type}
    [Group G] [Fintype ι] [DecidableEq ι] [Field F] [Fintype F]
    {a : ℕ} (hF : Nat.card F = 2)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (β : StatedSp a F →* G) (v : LongRootSpace a F)
    (hne : β (spTransvection v 1) ∉ Subgroup.center G) :
    ∀ c : ℂ, rootAverage ρ β v ≠ c • (1 : Mat ι) := by
  intro c he
  let x := β (spTransvection v 1)
  have hz : spTransvection v 0 = 1 := (longRootHom v).map_one
  unfold rootAverage at he
  rw [binary_field_sum hF,hz,map_one,map_one,←Nat.card_eq_fintype_card,hF] at he
  change (2:ℂ)⁻¹ • ((1 : Mat ι) + (ρ x).val) = c • 1 at he
  have hs : (ρ x).val = (2*c-1) • (1 : Mat ι) := by
    have h := congrArg (fun T : Mat ι => (2:ℂ) • T) he
    simp only [smul_smul,show (2:ℂ)*2⁻¹=1 by norm_num,one_smul] at h
    rw [sub_smul,one_smul,← h]
    abel
  apply hne
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply hρ
  rw [map_mul,map_mul]
  apply Subtype.ext
  change (ρ g).val * (ρ x).val = (ρ x).val * (ρ g).val
  rw [hs,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

/-- Every irreducible constituent containing the actual traceless
binary long-root averages has a rank-three point degree. -/
theorem psp_binary_point_trace_cases_of_component {G : Type} {ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation] (hW : 1 < finrank ℂ W.toSubmodule)
    (hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a : ℕ} (ha : 4 ≤ a) (hK : LieModel K .PSp a 2 1) :
    let x := (2 : ℂ)^a
    let N := x^2-1
    let D := (finrank ℂ W.toSubmodule : ℂ)
    D=N-1 ∨ 2*D=N-1+x ∨ 2*D=N-1-x := by
  classical
  have hQ := psp_binary_actual_projective_eq_socle A e (by omega) hK
  obtain ⟨F,_,_,hF,u,b,hb,hqinj⟩ :=
    psp_even_actual_perfect_lift A e (by omega) le_rfl (by omega) hK
  rw [pow_one] at hF
  let : Fintype F := Fintype.ofFinite F
  let X := SpPoint a F
  let : Fintype X := Fintype.ofFinite X
  let β := (socleLift A).subtype.comp b.toMonoidHom
  let π : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' _
  have hproj (s : StatedSp a F) : (socleLiftProjection A (b s)).val = π (β s) := rfl
  have hfor (g : G) : ∃ s : StatedSp a F, π (β s) = π g := by
    have hg : π g ∈ A.simpleSubgroup := hQ.symm ▸ Subgroup.mem_top _
    obtain ⟨y,hy⟩ := socleLiftProjection_surjective A ⟨π g,hg⟩
    obtain ⟨s,rfl⟩ := b.surjective y
    exact ⟨s,(hproj s).symm.trans (congrArg Subtype.val hy)⟩
  have hconj (g : G) (s : StatedSp a F) (h : π (β s) = π g) (x : StatedSp a F) :
      g * β x * g⁻¹ = β s * β x * (β s)⁻¹ := by
    let z := (β s)⁻¹ * g
    have hz : z ∈ Subgroup.center G := (QuotientGroup.eq_one_iff _).mp (by
      change π ((β s)⁻¹ * g) = 1
      rw [map_mul,map_inv,h,inv_mul_cancel])
    have he : g = β s * z := by dsimp [z]; group
    have hz' : z * β x = β x * z := (Subgroup.mem_center_iff.mp hz (β x)).symm
    rw [he,mul_inv_rev,mul_assoc (β s) z (β x),hz']
    group
  let i : Fin a ⊕ Fin a := Sum.inl ⟨0,by omega⟩
  let v : LongRootSpace a F := Pi.single i 1
  have hv : v ≠ 0 := by
    intro h
    exact one_ne_zero (by simpa only [v,Pi.single_eq_same,Pi.zero_apply] using congrFun h i)
  have hroot : β (spTransvection v 1) ∉ Subgroup.center G := by
    intro h
    have hpj : socleLiftProjection A (b (spTransvection v 1)) = 1 := by
      apply Subtype.ext
      rw [hproj]
      exact (QuotientGroup.eq_one_iff _).mpr h
    have hquot : (QuotientGroup.mk' (spScalars a F)) (spTransvection v 1) = 1 := by
      rw [← hb]
      change u (socleLiftProjection A (b (spTransvection v 1))) = 1
      rw [hpj,map_one]
    exact root_transvection_ne_one hv (hqinj (hquot.trans (map_one _).symm))
  let σ := W.toRepresentation
  let avg (w : LongRootSpace a F) : W.toSubmodule :=
    ⟨(traceFree (rootAverage ρ β w)).val, hmem β w⟩
  let L : X → W.toSubmodule := fun z => avg (Classical.choose z.exists_ofVec)
  have hL (w : LongRootSpace a F) (hw : w ≠ 0) :
      L (SpPoint.ofVec w hw) = avg w := by
    let z := Classical.choose (SpPoint.ofVec w hw).exists_ofVec
    obtain ⟨hz,hzw⟩ := Classical.choose_spec (SpPoint.ofVec w hw).exists_ofVec
    have hmem : z ∈ Submodule.span F {w} := by
      change z ∈ (SpPoint.ofVec w hw).line
      rw [hzw]
      exact Submodule.mem_span_singleton_self z
    obtain ⟨k,hkw⟩ := Submodule.mem_span_singleton.mp hmem
    have hk : k ≠ 0 := by rintro rfl; exact hz (hkw.symm.trans (zero_smul F w))
    apply Subtype.ext
    change (traceFree (rootAverage ρ β z)).val = (traceFree (rootAverage ρ β w)).val
    rw [← hkw,rootAverage_smul ρ β w hk]
  have hne : L (SpPoint.ofVec v hv) ≠ 0 := by
    rw [hL]
    intro h
    have he : rootAverage ρ β v = (Matrix.trace (rootAverage ρ β v) / (Fintype.card ι : ℂ)) • 1 :=
      sub_eq_zero.mp (congrArg Subtype.val h)
    exact rootAverage_binary_not_scalar hF ρ hρ β v hroot _ he
  have haction (g : G) (s : StatedSp a F) (hg : π (β s) = π g) (x : X) :
      σ g (L x) = L (s • x) := by
    obtain ⟨w,hw,rfl⟩ := x.exists_ofVec
    rw [smul_ofVec,hL,hL]
    apply Subtype.ext
    change conjugationRepresentation (matrixUnitHom ρ) g (traceFree (rootAverage ρ β w)).val =
      (traceFree (rootAverage ρ β (spAct s w))).val
    rw [traceFree_conjugation ρ g (rootAverage ρ β w)]
    have hA := rootAverage_conjugates_permutation ρ β g w (spAct s w) (Equiv.refl F) (by
      intro t
      change g * β (spTransvection w t) * g⁻¹ = β (spTransvection (spEnd s w) t)
      rw [hconj g s hg,← map_inv,← map_mul,← map_mul,
        CFSG.RankThree.PartOne.CTP.spTransvection_conj])
    rw [hA]
  have hspan : Submodule.span ℂ (Set.range L) = ⊤ :=
    span_eq_top_of_irreducible_orbit σ hne L (by
      intro g
      obtain ⟨s,hs⟩ := hfor g
      exact ⟨s • SpPoint.ofVec v hv,(haction g s hs _).symm⟩)
  have hsum : ∑ x : X, L x = 0 := invariant_eq_zero_of_irreducible σ hW _ (by
    intro g
    obtain ⟨s,hs⟩ := hfor g
    rw [map_sum]
    simp only [haction g s hs]
    exact (MulAction.toPerm s).bijective.sum_comp L)
  have hS (s : StatedSp a F) (x : X) : L (s • x) = σ (β s) (L x) :=
    (haction (β s) s rfl x).symm
  have hc := psp_point_trace_cases_of_spanning_orbit (by omega : 2 ≤ a) (σ.comp β) L hS
    hspan hsum (Nat.zero_lt_of_lt hW)
  dsimp only at hc ⊢
  simpa only [hF,Nat.cast_ofNat,show (2:ℂ)-1=1 by norm_num,div_one] using hc

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
