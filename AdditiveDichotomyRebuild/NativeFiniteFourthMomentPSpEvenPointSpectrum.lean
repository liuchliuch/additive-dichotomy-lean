import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenDyadicRoot
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenRootProjection
import CFSG.LocalAnalysis.ComponentInitial.SymplecticPerfectCoverOuterPrime

/-! The actual lifted extension-field PSp action permutes the natural
long-root projectors by its inner and field automorphisms. -/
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

private theorem coord_line_finrank {F : Type} [Field F] {a : ℕ}
    (τ : F ≃+* F) (x : SpPoint a F) :
    finrank F (spCoordImage τ x.line) = 1 := by
  obtain ⟨w,hw,rfl⟩ := x.exists_ofVec
  rw [line_ofVec,spCoordImage_span_singleton]
  exact finrank_span_singleton (coord_ne_zero τ hw)

private def fieldPointPermutation {F : Type} [Field F] {a : ℕ}
    (τ : F ≃+* F) : Equiv.Perm (SpPoint a F) where
  toFun x := ⟨spCoordImage τ x.line,coord_line_finrank τ x⟩
  invFun x := ⟨spCoordImage τ.symm x.line,coord_line_finrank τ.symm x⟩
  left_inv x := SpPoint.ext (spCoordImage_symm τ x.line)
  right_inv x := SpPoint.ext
    (by simpa only [RingEquiv.symm_symm] using spCoordImage_symm τ.symm x.line)

private theorem fieldPointPermutation_ofVec {F : Type} [Field F] {a : ℕ}
    (τ : F ≃+* F) (w : LongRootSpace a F) (hw : w ≠ 0) :
    fieldPointPermutation τ (SpPoint.ofVec w hw) =
      SpPoint.ofVec (τ ∘ w) (coord_ne_zero τ hw) := by
  apply SpPoint.ext
  change spCoordImage τ (SpPoint.ofVec w hw).line =
    (SpPoint.ofVec (τ ∘ w) (coord_ne_zero τ hw)).line
  simp only [line_ofVec,spCoordImage_span_singleton,Function.comp_def]

private theorem even_actual_root_conjugation {G : Type*} {F : Type} [Group G] [Field F] [Finite F]
    [Fintype F] [CharP F 2] {a : ℕ} (ha : 3 ≤ a)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
    (b : StatedSp a F ≃* socleLift A)
    (hb : u.toMonoidHom.comp ((socleLiftProjection A).comp b.toMonoidHom) =
      QuotientGroup.mk' _)
    (hqinj : Function.Injective (QuotientGroup.mk' (spScalars a F)))
    (g : G) :
    let β := (socleLift A).subtype.comp b.toMonoidHom
    ∃ (s : StatedSp a F) (τ : F ≃+* F), ∀ v : LongRootSpace a F, ∀ t : F,
      g * β (spTransvection v t) * g⁻¹ =
        β (spTransvection (spAct s (τ ∘ v)) (τ t)) := by
  have : NeZero a := ⟨by omega⟩
  have : A.simpleSubgroup.Normal := A.minimalNormal.1
  let E := socleLift A
  have : E.Normal := inferInstanceAs ((socleLift A).Normal)
  let π := QuotientGroup.mk' (Subgroup.center G)
  let q : StatedSp a F →* StatedProj (StatedSp a F) := QuotientGroup.mk' _
  let P := socleLiftProjection A
  let α := u.symm.trans ((MulAut.conjNormal (H := A.simpleSubgroup) (π g)).trans u)
  have hProj (s : StatedSp a F) : u (P (b s)) = q s :=
    congrArg (fun f : StatedSp a F →* StatedProj (StatedSp a F) => f s) hb
  have hInj : Function.Injective (fun x : E => u (P x)) := by
    intro x y h
    obtain ⟨s,rfl⟩ := b.surjective x
    obtain ⟨t,rfl⟩ := b.surjective y
    change u (P (b s)) = u (P (b t)) at h
    rw [hProj,hProj] at h
    exact congrArg b (hqinj h)
  obtain ⟨D,τ,hα⟩ := (automorphism_generation (K:=F) ha).2 α
  have hInn := conjAut_mem_inner_of_isSquare (A:=D)
    (FiniteField.isSquare_of_char_two (ringChar.eq F 2) (multiplier a F D : F))
  obtain ⟨r,hr⟩ := hInn
  have hr' : MulAut.conj r = conjAut a F D := hr
  obtain ⟨s,hs⟩ := QuotientGroup.mk'_surjective (spScalars a F) r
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
    have hfield : fieldAut a F τ (q (spTransvection v t)) =
        q (fieldSp a F τ (spTransvection v t)) := rfl
    rw [hfield,fieldSp_spTransvection_semilinear]
    change q s * q (spTransvection (τ ∘ v) (τ t)) * (q s)⁻¹ =
      q (spTransvection (spAct s (τ ∘ v)) (τ t))
    rw [←map_inv,←map_mul,←map_mul,CFSG.RankThree.PartOne.CTP.spTransvection_conj]
    rfl
  exact congrArg (fun x : E => (x : G)) hroot

/-- Actual long-root averages in an irreducible constituent of an odd
dimensional action have one of the three unsigned symplectic point
degrees over every even extension field in rank at least three. -/
theorem psp_even_extension_point_trace_cases_of_component_at_odd_or_dyadic_degree {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hDegree : Odd (Fintype.card ι) ∨ ∃ j : ℕ, Fintype.card ι = 2^j)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation] (hW : 1 < finrank ℂ W.toSubmodule)
    (hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a f : ℕ} (ha : 3 ≤ a) (hf : 2 ≤ f)
    (hK : LieModel K .PSp a 2 f) :
    let q := (2 : ℂ)^f
    let x := q^a
    let N := (x^2-1)/(q-1)
    let D := (finrank ℂ W.toSubmodule : ℂ)
    D=N-1 ∨ 2*D=N-1+x ∨ 2*D=N-1-x := by
  classical
  obtain ⟨F,_,_,hF,u,b,hb,hqinj⟩ :=
    psp_even_actual_perfect_lift A e (by omega) (by omega) (fun _ => hf) hK
  let : Fintype F := Fintype.ofFinite F
  have : CharP F 2 := finite_field_prime_power_characteristic Nat.prime_two (by omega) hF
  let X := SpPoint a F
  let : Fintype X := Fintype.ofFinite X
  let β := (socleLift A).subtype.comp b.toMonoidHom
  have hβ : Function.Injective β := Subtype.val_injective.comp b.injective
  have hnonscalar : ∃ w : LongRootSpace a F, w ≠ 0 ∧
      ∀ z : ℂ, rootAverage ρ β w ≠ z • (1 : Mat ι) := by
    rcases hDegree with hOdd | ⟨j,hj⟩
    · exact exists_even_psp_rootAverage_not_scalar ha ρ hρ β hβ hOdd
    · let i : Fin a ⊕ Fin a := Sum.inl ⟨0,by omega⟩
      let w : LongRootSpace a F := Pi.single i 1
      have hw : w ≠ 0 := by
        intro h
        exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [w] using congrFun h i)
      exact ⟨w,hw,even_psp_rootAverage_not_scalar_of_dyadic hf hF ρ hρ β hβ hj hw⟩
  obtain ⟨v,hv,hneAvg⟩ := hnonscalar
  let σ := W.toRepresentation
  let avg (w : LongRootSpace a F) : W.toSubmodule :=
    ⟨(traceFree (rootAverage ρ β w)).val,hmem β w⟩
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
    exact hneAvg _ he
  have hG (g : G) : ∃ p : Equiv.Perm X, ∀ x : X, σ g (L x) = L (p x) := by
    obtain ⟨s,τ,h⟩ := even_actual_root_conjugation ha A u b hb hqinj g
    refine ⟨(fieldPointPermutation τ).trans (MulAction.toPerm s),?_⟩
    intro x
    obtain ⟨w,hw,rfl⟩ := x.exists_ofVec
    rw [Equiv.trans_apply,fieldPointPermutation_ofVec,show (MulAction.toPerm s)
      (SpPoint.ofVec (τ ∘ w) (coord_ne_zero τ hw)) =
      s • SpPoint.ofVec (τ ∘ w) (coord_ne_zero τ hw) from rfl,smul_ofVec,hL,hL]
    apply Subtype.ext
    change conjugationRepresentation (matrixUnitHom ρ) g (traceFree (rootAverage ρ β w)).val =
      (traceFree (rootAverage ρ β (spAct s (τ ∘ w)))).val
    rw [traceFree_conjugation ρ g (rootAverage ρ β w),
      rootAverage_conjugates_permutation ρ β g w (spAct s (τ ∘ w)) τ.toEquiv (h w)]
  have hspan : Submodule.span ℂ (Set.range L) = ⊤ :=
    span_eq_top_of_irreducible_orbit σ hne L (by
      intro g
      obtain ⟨p,hp⟩ := hG g
      exact ⟨p (SpPoint.ofVec v hv),(hp _).symm⟩)
  have hsum : ∑ x : X, L x = 0 := invariant_eq_zero_of_irreducible σ hW _ (by
    intro g
    obtain ⟨p,hp⟩ := hG g
    rw [map_sum]
    simp only [hp]
    exact p.bijective.sum_comp L)
  have hS (s : StatedSp a F) (x : X) : L (s • x) = σ (β s) (L x) := by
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
  have hc := psp_point_trace_cases_of_spanning_orbit (by omega : 2 ≤ a) (σ.comp β)
    L hS hspan hsum (Nat.zero_lt_of_lt hW)
  dsimp only at hc ⊢
  rwa [hF,Nat.cast_pow,Nat.cast_ofNat] at hc

/-- Original odd-degree specialization. -/
theorem psp_even_extension_point_trace_cases_of_component {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hOdd : Odd (Fintype.card ι))
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation] (hW : 1 < finrank ℂ W.toSubmodule)
    (hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a f : ℕ} (ha : 3 ≤ a) (hf : 2 ≤ f)
    (hK : LieModel K .PSp a 2 f) :
    let q := (2 : ℂ)^f
    let x := q^a
    let N := (x^2-1)/(q-1)
    let D := (finrank ℂ W.toSubmodule : ℂ)
    D=N-1 ∨ 2*D=N-1+x ∨ 2*D=N-1-x :=
  psp_even_extension_point_trace_cases_of_component_at_odd_or_dyadic_degree ρ hρ (Or.inl hOdd) W hW hmem A e ha hf hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
