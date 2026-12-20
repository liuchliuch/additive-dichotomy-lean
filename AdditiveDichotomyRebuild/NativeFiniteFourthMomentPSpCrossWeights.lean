import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPrimitivePointCommute
import CFSG.RankThree.PartOne.KC.SymplecticFullRankTwo

/-! Two different point weights can pair only when their line
characters are equal or reciprocal. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open SymplecticHigher SymplecticFlag CFSG.RankThree.PartOne.KCSpFull
open scoped Matrix

noncomputable section
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

private theorem cross_weight_nonorthogonal_pair_scales {a : ℕ} {F : Type} [Field F]
    {x y : SpPoint a F} {u v : Fin a ⊕ Fin a → F}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : x = SpPoint.ofVec u hu) (hy : y = SpPoint.ofVec v hv)
    (horth : ¬ SpOrth x y) (s : Fˣ) :
    ∃ g : StatedSp a F, g • x = x ∧ g • y = y ∧
      spAct g u = (s : F) • u ∧ spAct g v = (↑s⁻¹ : F) • v := by
  have huv : pairedSympForm F a u v ≠ 0 :=
    fun h => horth (hx.symm ▸ hy.symm ▸ (spOrth_ofVec_iff hu hv).mpr h)
  let z := (pairedSympForm F a u v)⁻¹
  have hz : z ≠ 0 := inv_ne_zero huv
  have hpair : pairedSympForm F a u (z • v) = 1 := by
    rw [map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ huv
  have hpair' : pairedSympForm F a ((s : F) • u) ((↑s⁻¹ : F) • (z • v)) = 1 := by
    have hl : pairedSympForm F a ((s : F) • u) =
        (s : F) • pairedSympForm F a u := map_smul (pairedSympForm F a) (s : F) u
    rw [hl, LinearMap.smul_apply, map_smul, hpair]
    simp only [smul_eq_mul, mul_one]
    exact s.val_inv
  obtain ⟨m,b,hb,hb₁,hb₂⟩ := exists_isSymplecticBasis_pair
    SymplecticFlag.pairedSympForm_isAlt SymplecticFlag.pairedSympForm_nondegenerate hpair
  obtain ⟨m',b',hb',hb₁',hb₂'⟩ := exists_isSymplecticBasis_pair
    SymplecticFlag.pairedSympForm_isAlt SymplecticFlag.pairedSympForm_nondegenerate hpair'
  have hm : m + 1 = a := by
    have h := Module.finrank_eq_card_basis b
    simp only [finrank_standard, Fintype.card_sum, Fintype.card_fin] at h
    omega
  have hm' : m' = m := by
    have h := Module.finrank_eq_card_basis b'
    simp only [finrank_standard, Fintype.card_sum, Fintype.card_fin] at h
    omega
  subst hm hm'
  obtain ⟨g,hg⟩ := exists_smul_eq_of_bases hb hb'
  have hgu : spAct g u = (s : F) • u :=
    (congrArg (spAct g) hb₁.symm).trans ((hg _).trans hb₁')
  have hgw : spAct g (z • v) = (↑s⁻¹ : F) • (z • v) :=
    (congrArg (spAct g) hb₂.symm).trans ((hg _).trans hb₂')
  have hgv : spAct g v = (↑s⁻¹ : F) • v := by
    apply smul_right_injective _ hz
    simpa only [map_smul, smul_comm (↑s⁻¹ : F) z v] using hgw
  refine ⟨g, ?_, ?_, hgu, hgv⟩
  · rw [hx, smul_ofVec]
    apply SpPoint.ext
    rw [line_ofVec, line_ofVec, hgu]
    exact Submodule.span_singleton_smul_eq s.isUnit u
  · rw [hy, smul_ofVec]
    apply SpPoint.ext
    rw [line_ofVec, line_ofVec, hgv]
    exact Submodule.span_singleton_smul_eq (s⁻¹).isUnit v

/-- The literal matrix pairing between different, nonreciprocal
weighted point representations vanishes. -/
theorem spPoint_cross_weight_matrix_eq_zero {a : ℕ} {F : Type} [Field F]
    (ψ φ : Fˣ →* ℂˣ) (hψ : ψ ≠ 1) (hEq : ψ ≠ φ) (hInv : ψ ≠ φ⁻¹)
    (c : StatedSp a F → SpPoint a F → Fˣ)
    (hc : ∀ g x, spAct g (pointRep x)=(c g x:F) • pointRep (g • x))
    (M : Matrix (SpPoint a F) (SpPoint a F) ℂ)
    (hM : ∀ g x y, M (g • x) (g • y)=
      (ψ (c g x):ℂ)*(φ (c g y):ℂ)⁻¹*M x y) :
    M = 0 := by
  classical
  have hscale (g : StatedSp a F) (x : SpPoint a F) (s : Fˣ)
      (hx : g • x=x) (hg : spAct g (pointRep x)=(s:F) • pointRep x) :
      c g x=s := by
    apply Units.ext
    apply smul_left_injective F (pointRep_ne_zero x)
    simpa only [hx,hg] using (hc g x).symm
  have hNE : ∃ s : Fˣ, (ψ s:ℂ)*(φ s:ℂ)⁻¹ ≠ 1 := by
    by_contra! h
    apply hEq
    apply MonoidHom.ext
    intro s
    apply Units.ext
    exact (mul_inv_eq_one₀ (φ s).ne_zero).mp (h s)
  have hNInv : ∃ s : Fˣ, (ψ s:ℂ)*(φ s:ℂ) ≠ 1 := by
    by_contra! h
    apply hInv
    apply MonoidHom.ext
    intro s
    apply Units.ext
    rw [MonoidHom.inv_apply,Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_left (h s)
  have hN1 : ∃ s : Fˣ, (ψ s:ℂ) ≠ 1 := by
    by_contra! h
    apply hψ
    apply MonoidHom.ext
    intro s
    exact Units.ext (h s)
  ext x y
  change M x y=0
  by_contra hne
  have hcancel (z : ℂ) (h : M x y=z*M x y) : z=1 :=
    mul_right_cancel₀ hne (by simpa only [one_mul] using h.symm)
  by_cases hxy : x=y
  · subst y
    obtain ⟨s,hs⟩ := hNE
    obtain ⟨g,hg⟩ := exists_spEnd_eq (pointRep_ne_zero x)
      (smul_ne_zero s.ne_zero (pointRep_ne_zero x))
    have hg' : spAct g (pointRep x)=(s:F) • pointRep x := hg
    have hx : g • x=x := by
      rw [pointRep_ofVec x,smul_ofVec]
      apply SpPoint.ext
      rw [line_ofVec,line_ofVec,hg']
      exact Submodule.span_singleton_smul_eq s.isUnit _
    have hc' := hscale g x s hx hg'
    have he := hM g x x
    rw [hx,hc'] at he
    exact hs (hcancel _ he)
  by_cases hO : SpOrth x y
  · obtain ⟨s,hs⟩ := hN1
    obtain ⟨g,hgx,hgy,hgu,hgv⟩ := spPoint_stabilizer_scale_orthogonal_pair
      (pointRep_ne_zero x) (pointRep_ne_zero y) (pointRep_ofVec x) (pointRep_ofVec y) hxy hO s
    have hx := hscale g x s hgx hgu
    have hy := hscale g y 1 hgy (by simpa only [Units.val_one,one_smul] using hgv)
    have he := hM g x y
    rw [hgx,hgy,hx,hy,map_one,Units.val_one,inv_one,mul_one] at he
    exact hs (hcancel _ he)
  · obtain ⟨s,hs⟩ := hNInv
    obtain ⟨g,hgx,hgy,hgu,hgv⟩ := cross_weight_nonorthogonal_pair_scales
      (pointRep_ne_zero x) (pointRep_ne_zero y) (pointRep_ofVec x) (pointRep_ofVec y) hO s
    have hx := hscale g x s hgx hgu
    have hy := hscale g y s⁻¹ hgy hgv
    have he := hM g x y
    rw [hgx,hgy,hx,hy,map_inv,Units.val_inv_eq_inv_val,inv_inv] at he
    exact hs (hcancel _ he)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
