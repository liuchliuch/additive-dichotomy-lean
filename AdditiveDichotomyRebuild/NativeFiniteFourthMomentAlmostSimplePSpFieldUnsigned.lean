import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRootBound
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFieldCenterWeights
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSignedIncidence

/-! The unsigned projective-point spectrum survives the full semilinear
action of the original almost-simple group. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives
open Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 5900000
set_option backward.isDefEq.respectTransparency false

private theorem coordinate_ne_zero {F : Type} [Field F] {a : ℕ}
    (τ : F ≃+* F) {v : LongRootSpace a F} (hv : v ≠ 0) : τ ∘ v ≠ 0 := by
  intro h
  apply hv
  ext j
  apply τ.injective
  simpa only [Function.comp_apply,Pi.zero_apply,map_zero] using congrFun h j

private def coefficientPointMap {F : Type} [Field F] {a : ℕ}
    (τ : F ≃+* F) (x : SpPoint a F) : SpPoint a F :=
  SpPoint.ofVec (τ ∘ pointRep x) (coordinate_ne_zero τ (pointRep_ne_zero x))

private theorem coefficientPointMap_ofVec {F : Type} [Field F] {a : ℕ}
    (τ : F ≃+* F) (v : LongRootSpace a F) (hv : v ≠ 0) :
    coefficientPointMap τ (SpPoint.ofVec v hv) =
      SpPoint.ofVec (τ ∘ v) (coordinate_ne_zero τ hv) := by
  let x := SpPoint.ofVec v hv
  have hrep : pointRep x ∈ Submodule.span F {v} := by
    rw [← line_ofVec v hv]
    exact pointRep_mem_line x
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hrep
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact pointRep_ne_zero x (hc.symm.trans (zero_smul F v))
  have he : τ ∘ pointRep x = τ c • (τ ∘ v) := by
    rw [← hc]
    ext j
    exact map_mul τ c (v j)
  apply SpPoint.ext
  change (SpPoint.ofVec (τ ∘ pointRep x) (coordinate_ne_zero τ (pointRep_ne_zero x))).line =
    (SpPoint.ofVec (τ ∘ v) (coordinate_ne_zero τ hv)).line
  rw [line_ofVec,line_ofVec,he]
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ((map_ne_zero τ).mpr hc0)) _

private def coefficientPointPermutation {F : Type} [Field F] {a : ℕ}
    (τ : F ≃+* F) : Equiv.Perm (SpPoint a F) where
  toFun := coefficientPointMap τ
  invFun := coefficientPointMap τ.symm
  left_inv x := by
    obtain ⟨w,hw,rfl⟩ := x.exists_ofVec
    rw [coefficientPointMap_ofVec,coefficientPointMap_ofVec]
    have he : τ.symm ∘ (τ ∘ w) = w := by ext j; exact τ.symm_apply_apply (w j)
    apply SpPoint.ext
    rw [line_ofVec,line_ofVec,he]
  right_inv x := by
    obtain ⟨w,hw,rfl⟩ := x.exists_ofVec
    rw [coefficientPointMap_ofVec,coefficientPointMap_ofVec]
    have he : τ ∘ (τ.symm ∘ w) = w := by ext j; exact τ.apply_symm_apply (w j)
    apply SpPoint.ext
    rw [line_ofVec,line_ofVec,he]

/-- Every nontrivial irreducible component reached by the represented
root averages has one of the three unsigned point dimensions. -/
theorem psp_odd_field_point_trace_cases_of_component {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation] (hW : 1 < finrank ℂ W.toSubmodule)
    (hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p f : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : 1 ≤ f) (hsmall : p^f = 3 → 3 ≤ a) (hK : LieModel K .PSp a p f)
    (hnd : ¬ (p^f)^(a-1) ∣ Fintype.card ι) :
    let x := (((p^f : ℕ) : ℂ) ^ a)
    let N := (x ^ 2 - 1) / (((p^f : ℕ) : ℂ) - 1)
    let D := (finrank ℂ W.toSubmodule : ℂ)
    D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero a := ⟨by omega⟩
  obtain ⟨F, _, _, hF, u, b, -, -, -, hb, htr⟩ :=
    psp_odd_field_original_long_root_transport_with_action A e ha hp hp2 hf hsmall hK
  let : Fintype F := Fintype.ofFinite F
  let X := SpPoint a F
  let : Fintype X := Fintype.ofFinite X
  let i : Fin a ⊕ Fin a := Sum.inl ⟨0, by omega⟩
  let v : LongRootSpace a F := Pi.single i 1
  have hv : v ≠ 0 := by
    intro h
    have he : v i = (0 : F) := congrFun h i
    exact one_ne_zero (by simpa only [v, Pi.single_eq_same] using he)
  have : Nonempty X := ⟨SpPoint.ofVec v hv⟩
  obtain ⟨P, _, _, hP, hPcard, hZ, hcomm, ιP, c, hιP, hc, hvc⟩ :=
    statedSp_odd_field_point_radical ha hp hp2 hf hF hv
  let β := (socleLift A).subtype.comp b
  let σ := W.toRepresentation
  let avg (v : LongRootSpace a F) : W.toSubmodule :=
    ⟨(traceFree (rootAverage ρ β v)).val, hmem β v⟩
  let L : X → W.toSubmodule := fun z => avg (Classical.choose z.exists_ofVec)
  have hL (w : LongRootSpace a F) (hw : w ≠ 0) :
      L (SpPoint.ofVec w hw) = avg w := by
    let z := Classical.choose (SpPoint.ofVec w hw).exists_ofVec
    obtain ⟨hz, hzw⟩ := Classical.choose_spec (SpPoint.ofVec w hw).exists_ofVec
    have hmem : z ∈ Submodule.span F {w} := by
      change z ∈ (SpPoint.ofVec w hw).line
      rw [hzw]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨k, hkw⟩ := Submodule.mem_span_singleton.mp hmem
    have hk : k ≠ 0 := by rintro rfl; exact hz (hkw.symm.trans (zero_smul F w))
    apply Subtype.ext
    change (traceFree (rootAverage ρ β z)).val = (traceFree (rootAverage ρ β w)).val
    rw [← hkw, rootAverage_smul ρ β w hk]
  have hZpos : 1 < Nat.card (Subgroup.center P) := by
    rw [hZ]
    exact one_lt_pow₀ hp.one_lt (by omega)
  have hne : L (SpPoint.ofVec v hv) ≠ 0 := by
    rw [hL]
    intro h
    have he : rootAverage ρ β v = (Matrix.trace (rootAverage ρ β v) / (Fintype.card ι : ℂ)) • 1 :=
      sub_eq_zero.mp (congrArg Subtype.val h)
    refine rootAverage_not_scalar_of_center_invariants hp2 hP hZpos ρ hρ b hb ιP hιP c hc v hvc ?_ _ he
    apply radical_invariants_ne_bot_of_pow_not_dvd hPcard hZ hcomm
    simpa only [Module.finrank_fintype_fun_eq_card] using hnd
  have hG (g : G) : ∃ u : Equiv.Perm X, ∀ x : X, σ g (L x) = L (u x) := by
    obtain ⟨D,τ,_,hD⟩ := htr g
    refine ⟨(coefficientPointPermutation τ).trans (linearPointPermutation (gspNatural D)), ?_⟩
    intro x
    obtain ⟨w, hw, rfl⟩ := x.exists_ofVec
    change σ g (L (SpPoint.ofVec w hw)) =
      L (linearPointPermutation (gspNatural D) (coefficientPointMap τ (SpPoint.ofVec w hw)))
    rw [coefficientPointMap_ofVec, linearPointPermutation_ofVec, hL, hL]
    apply Subtype.ext
    change conjugationRepresentation (matrixUnitHom ρ) g
      (traceFree (rootAverage ρ β w)).val =
        (traceFree (rootAverage ρ β (gspNatural D (τ ∘ w)))).val
    rw [traceFree_conjugation ρ g (rootAverage ρ β w)]
    let c := (multiplier a F D)⁻¹
    rw [rootAverage_conjugates_permutation ρ β g w (gspNatural D (τ ∘ w))
      (τ.toEquiv.trans (Equiv.mulLeft₀ (c : F) c.ne_zero)) (hD w)]
  have hspan : Submodule.span ℂ (Set.range L) = ⊤ := span_eq_top_of_irreducible_orbit σ hne L (by
    intro g
    obtain ⟨u, hu⟩ := hG g
    exact ⟨u (SpPoint.ofVec v hv), (hu _).symm⟩)
  have hsum : ∑ x : X, L x = 0 := invariant_eq_zero_of_irreducible σ hW _ (by
    intro g
    obtain ⟨u,hu⟩ := hG g
    rw [map_sum]
    simp only [hu]
    exact u.bijective.sum_comp L)
  have hS (s : StatedSp a F) (x : X) : L (s • x) = σ (β s) (L x) := by
    obtain ⟨w,hw,rfl⟩ := x.exists_ofVec
    rw [smul_ofVec, hL, hL]
    apply Subtype.ext
    change (traceFree (rootAverage ρ β (spAct s w))).val =
      conjugationRepresentation (matrixUnitHom ρ) (β s) (traceFree (rootAverage ρ β w)).val
    rw [traceFree_conjugation ρ (β s) (rootAverage ρ β w)]
    have ht (t : F) : β s * β (spTransvection w t) * (β s)⁻¹ =
        β (spTransvection (spEnd s w) ((Equiv.refl F) t)) := by
      have h := congrArg β (CFSG.RankThree.PartOne.CTP.spTransvection_conj s w t)
      simpa only [map_mul, map_inv, Equiv.refl_apply] using h
    rw [rootAverage_conjugates_permutation ρ β (β s) w (spEnd s w) (Equiv.refl F) ht]
    rw [show spAct s w = spEnd s w from rfl]
  have hc := psp_point_trace_cases_of_spanning_orbit (by omega : 2 ≤ a) (σ.comp β) L hS
    hspan hsum (Nat.zero_lt_of_lt hW)
  dsimp only at hc ⊢
  rwa [hF] at hc

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
