import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenDyadicRoot
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpFourEvenRadical
import AdditiveDichotomyRebuild.NativeIndexTwoInvariantSpan
import CFSG.LocalAnalysis.ComponentInitial.SymplecticPerfectCoverOuterPrime

/-! The actual rank-two action preserves the long-root point family
inside its type-preserving subgroup of index at most two. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativeClassTwoOperatorSystemRepresentatives
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis Representation Module
open scoped Matrix BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

private theorem rankTwoCoordLineFinrank {F : Type} [Field F] {a : ℕ}
    (τ : F ≃+* F) (x : SpPoint a F) :
    finrank F (spCoordImage τ x.line) = 1 := by
  obtain ⟨w,hw,rfl⟩ := x.exists_ofVec
  rw [line_ofVec,spCoordImage_span_singleton]
  exact finrank_span_singleton (coord_ne_zero τ hw)

private def rankTwoFieldPointPermutation {F : Type} [Field F] {a : ℕ}
    (τ : F ≃+* F) : Equiv.Perm (SpPoint a F) where
  toFun x := ⟨spCoordImage τ x.line,rankTwoCoordLineFinrank τ x⟩
  invFun x := ⟨spCoordImage τ.symm x.line,rankTwoCoordLineFinrank τ.symm x⟩
  left_inv x := SpPoint.ext (spCoordImage_symm τ x.line)
  right_inv x := SpPoint.ext
    (by simpa only [RingEquiv.symm_symm] using spCoordImage_symm τ.symm x.line)

private theorem rankTwoFieldPointPermutation_ofVec {F : Type} [Field F] {a : ℕ}
    (τ : F ≃+* F) (w : LongRootSpace a F) (hw : w ≠ 0) :
    rankTwoFieldPointPermutation τ (SpPoint.ofVec w hw) =
      SpPoint.ofVec (τ ∘ w) (coord_ne_zero τ hw) := by
  apply SpPoint.ext
  change spCoordImage τ (SpPoint.ofVec w hw).line =
    (SpPoint.ofVec (τ ∘ w) (coord_ne_zero τ hw)).line
  simp only [line_ofVec,spCoordImage_span_singleton,Function.comp_def]

private theorem psp_four_even_actual_root_conjugation {G : Type*} {F : Type} [Group G] [Field F] [Finite F]
    [Fintype F] [CharP F 2]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (u : A.simpleSubgroup ≃* StatedProj (StatedSp 2 F))
    (b : StatedSp 2 F ≃* socleLift A)
    (hb : u.toMonoidHom.comp ((socleLiftProjection A).comp b.toMonoidHom) =
      QuotientGroup.mk' _)
    (hqinj : Function.Injective (QuotientGroup.mk' (spScalars 2 F)))
    (g : G) (hg :
      letI : A.simpleSubgroup.Normal := A.minimalNormal.1
      u.symm.trans ((MulAut.conjNormal (H:=A.simpleSubgroup)
        (QuotientGroup.mk' (Subgroup.center G) g)).trans u) ∈ spSemilinearAutGroup 2 F) :
    let β := (socleLift A).subtype.comp b.toMonoidHom
    ∃ (s : StatedSp 2 F) (τ : F ≃+* F), ∀ v : LongRootSpace 2 F, ∀ t : F,
      g * β (spTransvection v t) * g⁻¹ =
        β (spTransvection (spAct s (τ ∘ v)) (τ t)) := by
  have : NeZero (2 : ℕ) := ⟨by decide⟩
  have : A.simpleSubgroup.Normal := A.minimalNormal.1
  let E := socleLift A
  have : E.Normal := inferInstanceAs ((socleLift A).Normal)
  let π := QuotientGroup.mk' (Subgroup.center G)
  let q : StatedSp 2 F →* StatedProj (StatedSp 2 F) := QuotientGroup.mk' _
  let P := socleLiftProjection A
  let α := u.symm.trans ((MulAut.conjNormal (H := A.simpleSubgroup) (π g)).trans u)
  have hProj (s : StatedSp 2 F) : u (P (b s)) = q s :=
    congrArg (fun f : StatedSp 2 F →* StatedProj (StatedSp 2 F) => f s) hb
  have hInj : Function.Injective (fun x : E => u (P x)) := by
    intro x y h
    obtain ⟨s,rfl⟩ := b.surjective x
    obtain ⟨t,rfl⟩ := b.surjective y
    change u (P (b s)) = u (P (b t)) at h
    rw [hProj,hProj] at h
    exact congrArg b (hqinj h)
  have hForm := (CFSG.ComponentClassification.CatalogueBSymplecticTwo.kernel_generation (K:=F))
  obtain ⟨D,τ,hα⟩ := hForm.2.1 α (by rw [hForm.1]; exact hg)
  have hInn := conjAut_mem_inner_of_isSquare (A:=D)
    (FiniteField.isSquare_of_char_two (ringChar.eq F 2) (multiplier 2 F D : F))
  obtain ⟨r,hr⟩ := hInn
  have hr' : MulAut.conj r = conjAut 2 F D := hr
  obtain ⟨s,hs⟩ := QuotientGroup.mk'_surjective (spScalars 2 F) r
  have hact (x : E) : u (P (MulAut.conjNormal (H:=E) g x)) = α (u (P x)) := by
    simp only [α,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
    congr 1
  refine ⟨s,τ,?_⟩
  intro v t
  have hroot : MulAut.conjNormal (H:=E) g (b (spTransvection v t)) =
      b (spTransvection (spAct s (τ ∘ v)) (τ t)) := by
    apply hInj
    change u (P (MulAut.conjNormal (H:=E) g (b (spTransvection v t)))) =
      u (P (b (spTransvection (spAct s (τ ∘ v)) (τ t))))
    rw [hact,hProj,hProj,hα,←hr',←hs,MulAut.mul_apply]
    have hfield : fieldAut 2 F τ (q (spTransvection v t)) =
        q (fieldSp 2 F τ (spTransvection v t)) := rfl
    rw [hfield,fieldSp_spTransvection_semilinear]
    change q s * q (spTransvection (τ ∘ v) (τ t)) * (q s)⁻¹ =
      q (spTransvection (spAct s (τ ∘ v)) (τ t))
    rw [←map_inv,←map_mul,←map_mul,CFSG.RankThree.PartOne.CTP.spTransvection_conj]
    rfl
  exact congrArg (fun x : E => (x : G)) hroot

/-- The actual constituent is one or two translates of the unsigned
rank-two point spectrum, according to its actual graph action. -/
theorem psp_four_even_point_trace_cases_of_component_at_odd_or_dyadic_degree {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hDegree : Odd (Fintype.card ι) ∨ ∃ j : ℕ, Fintype.card ι = 2^j)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation] (hW : 2 < finrank ℂ W.toSubmodule)
    (hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {f : ℕ} (hf : 2 ≤ f)
    (hK : LieModel K .PSp 2 2 f) :
    let q := (2 : ℂ)^f
    let x := q^2
    let N := (x^2-1)/(q-1)
    let D := (finrank ℂ W.toSubmodule : ℂ)
    ∃ b : ℕ, (b=1 ∨ b=2) ∧
      (D=(b:ℂ)*(N-1) ∨ 2*D=(b:ℂ)*(N-1+x) ∨ 2*D=(b:ℂ)*(N-1-x)) := by
  classical
  obtain ⟨F,_,_,hF,u,b,hb,hqinj⟩ :=
    psp_even_actual_perfect_lift A e (by omega) (by omega) (fun _ => hf) hK
  let : Fintype F := Fintype.ofFinite F
  have : CharP F 2 := finite_field_prime_power_characteristic Nat.prime_two (by omega) hF
  let X := SpPoint 2 F
  let : Fintype X := Fintype.ofFinite X
  let β := (socleLift A).subtype.comp b.toMonoidHom
  have hβ : Function.Injective β := Subtype.val_injective.comp b.injective
  have h4 : 4 ≤ Fintype.card F := by
    rw [←Nat.card_eq_fintype_card,hF]
    exact (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hf)
  have hnonscalar : ∃ w : LongRootSpace 2 F, w ≠ 0 ∧
      ∀ z : ℂ, rootAverage ρ β w ≠ z • (1 : Mat ι) := by
    rcases hDegree with hOdd | ⟨j,hj⟩
    · exact exists_psp_four_even_rootAverage_not_scalar h4 ρ hρ β hβ hOdd
    · let i : Fin 2 ⊕ Fin 2 := Sum.inl ⟨0,by decide⟩
      let w : LongRootSpace 2 F := Pi.single i 1
      have hw : w ≠ 0 := by
        intro h
        exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [w] using congrFun h i)
      exact ⟨w,hw,even_psp_rootAverage_not_scalar_of_dyadic hf hF ρ hρ β hβ hj hw⟩
  obtain ⟨v,hv,hneAvg⟩ := hnonscalar
  letI : A.simpleSubgroup.Normal := A.minimalNormal.1
  let π := QuotientGroup.mk' (Subgroup.center G)
  let α := (MulAut.congr u).toMonoidHom.comp
    ((MulAut.conjNormal (H:=A.simpleSubgroup)).comp π)
  let J := spSemilinearAutGroup 2 F
  let H := J.comap α
  have hJ := (CFSG.ComponentClassification.CatalogueBSymplecticTwo.kernel_generation (K:=F)).2.2
  letI : J.Normal := hJ.1
  letI : H.Normal := Subgroup.Normal.comap hJ.1 α
  have hJ₂ : J.index ∣ 2 := by
    have hp : 0 < J.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hl : J.index ≤ 2 := hJ.2
    have he : J.index=1 ∨ J.index=2 := by omega
    rcases he with he|he <;> simp [he]
  have hH₂ : H.index ∣ 2 := by
    rw [show H=J.comap α from rfl,Subgroup.index_comap]
    exact (Subgroup.relIndex_dvd_index_of_normal J α.range).trans hJ₂
  let σ := W.toRepresentation
  let avg (w : LongRootSpace 2 F) : W.toSubmodule :=
    ⟨(traceFree (rootAverage ρ β w)).val,hmem β w⟩
  let L : X → W.toSubmodule := fun z => avg (Classical.choose z.exists_ofVec)
  have hL (w : LongRootSpace 2 F) (hw : w ≠ 0) :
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
    exact hneAvg _ he
  have hG (g : G) (hg : g ∈ H) : ∃ p : Equiv.Perm X, ∀ x : X, σ g (L x) = L (p x) := by
    obtain ⟨s,τ,h⟩ := psp_four_even_actual_root_conjugation A u b hb hqinj g hg
    refine ⟨(rankTwoFieldPointPermutation τ).trans (MulAction.toPerm s),?_⟩
    intro x
    obtain ⟨w,hw,rfl⟩ := x.exists_ofVec
    rw [Equiv.trans_apply,rankTwoFieldPointPermutation_ofVec,show (MulAction.toPerm s)
      (SpPoint.ofVec (τ ∘ w) (coord_ne_zero τ hw)) =
      s • SpPoint.ofVec (τ ∘ w) (coord_ne_zero τ hw) from rfl,smul_ofVec,hL,hL]
    apply Subtype.ext
    change conjugationRepresentation (matrixUnitHom ρ) g (traceFree (rootAverage ρ β w)).val =
      (traceFree (rootAverage ρ β (spAct s (τ ∘ w)))).val
    rw [traceFree_conjugation ρ g (rootAverage ρ β w),
      rootAverage_conjugates_permutation ρ β g w (spAct s (τ ∘ w)) τ.toEquiv (h w)]
  let S := Submodule.span ℂ (Set.range L)
  have hS0 : S ≠ ⊥ := by
    intro h
    apply hne
    have he : L (SpPoint.ofVec v hv) ∈ S := Submodule.subset_span ⟨_,rfl⟩
    rwa [h,Submodule.mem_bot] at he
  have hS0Stable : ∀ g ∈ H, ∀ z ∈ S, σ g z ∈ S := by
    intro g hg z hz
    obtain ⟨p,hp⟩ := hG g hg
    refine Submodule.span_induction (p:=fun z _ => σ g z ∈ S) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ => by simpa only [map_add] using S.add_mem h₁ h₂)
      (fun t _ _ h => by simpa only [map_smul] using S.smul_mem t h) hz
    rintro _ ⟨x,rfl⟩
    rw [hp]
    exact Submodule.subset_span ⟨_,rfl⟩
  have hdim := finrank_eq_one_or_two_mul_invariant_at_index_two σ H hH₂ S hS0 hS0Stable
  have hsum : ∑ x : X, L x = 0 := by
    let z := ∑ x : X, L x
    change z=0
    by_contra hneZ
    let C := Submodule.span ℂ {z}
    have hCdim : finrank ℂ C = 1 := finrank_span_singleton hneZ
    have hCne : C ≠ ⊥ := by
      intro he
      rw [he,finrank_bot] at hCdim
      omega
    have hCStable : ∀ g ∈ H, ∀ y ∈ C, σ g y ∈ C := by
      intro g hg y hy
      obtain ⟨p,hp⟩ := hG g hg
      have hz : σ g z=z := by
        dsimp only [z]
        rw [map_sum]
        simp only [hp]
        exact p.bijective.sum_comp L
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul,hz]
      exact C.smul_mem c (Submodule.mem_span_singleton_self z)
    have hcontra := finrank_eq_one_or_two_mul_invariant_at_index_two σ H hH₂ C hCne hCStable
    rw [hCdim] at hcontra
    omega
  have hS (s : StatedSp 2 F) (x : X) : L (s • x) = σ (β s) (L x) := by
    obtain ⟨w,hw,rfl⟩ := x.exists_ofVec
    rw [smul_ofVec,hL,hL]
    apply Subtype.ext
    change (traceFree (rootAverage ρ β (spAct s w))).val =
      conjugationRepresentation (matrixUnitHom ρ) (β s) (traceFree (rootAverage ρ β w)).val
    rw [traceFree_conjugation ρ (β s) (rootAverage ρ β w),
      rootAverage_conjugates_permutation ρ β (β s) w (spAct s w) (Equiv.refl F) (by
        intro t
        change β s * β (spTransvection w t) * (β s)⁻¹ = β (spTransvection (spEnd s w) t)
        rw [←map_inv,←map_mul,←map_mul,CFSG.RankThree.PartOne.CTP.spTransvection_conj])]
  let W₀ : Subrepresentation (σ.comp β) := ⟨S,by
    intro g z hz
    refine Submodule.span_induction (p:=fun z _ => (σ.comp β) g z ∈ S) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ => by simpa only [map_add] using S.add_mem h₁ h₂)
      (fun t _ _ h => by simpa only [map_smul] using S.smul_mem t h) hz
    rintro _ ⟨x,rfl⟩
    change σ (β g) (L x) ∈ S
    rw [←hS]
    exact Submodule.subset_span ⟨_,rfl⟩⟩
  let L₀ (x : X) : W₀.toSubmodule := ⟨L x,Submodule.subset_span ⟨x,rfl⟩⟩
  have hL₀ (s : StatedSp 2 F) (x : X) : L₀ (s • x)=W₀.toRepresentation s (L₀ x) :=
    Subtype.ext (hS s x)
  have hSpan₀ : Submodule.span ℂ (Set.range L₀)=⊤ :=
    (Submodule.span_range_subtype_eq_top_iff S
      (fun x => show L x ∈ S from Submodule.subset_span ⟨x,rfl⟩)).mpr rfl
  have hSum₀ : ∑ x, L₀ x=0 := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum,Submodule.coe_zero] using hsum
  have hPos : 0 < finrank ℂ W₀.toSubmodule :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨L₀ (SpPoint.ofVec v hv),
      fun h => hne (congrArg Subtype.val h)⟩
  have hc := psp_point_trace_cases_of_spanning_orbit (by decide : 2 ≤ 2)
    W₀.toRepresentation L₀ hL₀ hSpan₀ hSum₀ hPos
  dsimp only at hc ⊢
  rw [hF,Nat.cast_pow,Nat.cast_ofNat] at hc
  have ⟨b,hb,hbcd⟩ : ∃ b : ℕ, (b=1 ∨ b=2) ∧
      finrank ℂ W.toSubmodule = b * finrank ℂ W₀.toSubmodule := by
    rcases hdim with h|h
    · exact ⟨1,Or.inl rfl,by simpa only [one_mul] using h⟩
    · exact ⟨2,Or.inr rfl,h⟩
  refine ⟨b,hb,?_⟩
  have he : (finrank ℂ W.toSubmodule:ℂ) = (b:ℂ)*(finrank ℂ W₀.toSubmodule:ℂ) := by
    exact_mod_cast hbcd
  rw [he]
  rcases hc with hc|hc|hc
  · left
    rw [hc]
  · right; left
    linear_combination (b:ℂ)*hc
  · right; right
    linear_combination (b:ℂ)*hc

/-- Original odd-degree specialization. -/
theorem psp_four_even_point_trace_cases_of_component {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hOdd : Odd (Fintype.card ι))
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation] (hW : 2 < finrank ℂ W.toSubmodule)
    (hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {f : ℕ} (hf : 2 ≤ f)
    (hK : LieModel K .PSp 2 2 f) :
    let q := (2 : ℂ)^f
    let x := q^2
    let N := (x^2-1)/(q-1)
    let D := (finrank ℂ W.toSubmodule : ℂ)
    ∃ b : ℕ, (b=1 ∨ b=2) ∧
      (D=(b:ℂ)*(N-1) ∨ 2*D=(b:ℂ)*(N-1+x) ∨ 2*D=(b:ℂ)*(N-1-x)) :=
  psp_four_even_point_trace_cases_of_component_at_odd_or_dyadic_degree ρ hρ (Or.inl hOdd) W hW hmem A e hf hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
