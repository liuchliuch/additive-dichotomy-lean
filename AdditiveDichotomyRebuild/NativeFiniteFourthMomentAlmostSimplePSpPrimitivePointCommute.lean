import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSignedCommute

/-! The commutant of the symplectic projective-point action weighted by a
character whose square is nontrivial. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open SymplecticHigher SymplecticFlag
open scoped Matrix

noncomputable section
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

private theorem spPoint_stabilizer_scale_nonorthogonal_pair {a : ℕ} {F : Type} [Field F]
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

/-- A weighted invariant matrix is scalar if the character on line
scales has nontrivial square. Orthogonal point pairs allow a scale in
one coordinate, and nonorthogonal pairs allow reciprocal scales. -/
theorem spPoint_primitive_matrix_scalar {a : ℕ} {F : Type} [Field F]
    [DecidableEq (SpPoint a F)] (ha : 2 ≤ a)
    (ψ : Fˣ →* ℂˣ) (hψ : ∃ s : Fˣ, (ψ s)^2 ≠ 1)
    (c : StatedSp a F → SpPoint a F → Fˣ)
    (hc : ∀ g x, spAct g (pointRep x) = (c g x : F) • pointRep (g • x))
    (M : Matrix (SpPoint a F) (SpPoint a F) ℂ)
    (hM : ∀ g x y, M (g • x) (g • y) =
      (ψ (c g x) : ℂ) * (ψ (c g y) : ℂ)⁻¹ * M x y) :
    ∃ u : ℂ, M = u • 1 := by
  classical
  obtain ⟨s,hs⟩ := hψ
  have hs₂ : (ψ s : ℂ)^2 ≠ 1 := by
    intro h
    apply hs
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h
  have hs₁ : (ψ s : ℂ) ≠ 1 := by
    intro h
    exact hs₂ (by rw [h,one_pow])
  have hscale (g : StatedSp a F) (x : SpPoint a F) (k : Fˣ)
      (hx : g • x = x) (hv : spAct g (pointRep x) = (k : F) • pointRep x) :
      c g x = k := by
    apply Units.ext
    apply smul_left_injective F (pointRep_ne_zero x)
    simpa only [hx,hv] using (hc g x).symm
  have hoff (x y : SpPoint a F) (hxy : x ≠ y) : M x y = 0 := by
    by_contra hne
    have hcancel (t : ℂ) (he : M x y = t * M x y) : t = 1 :=
      mul_right_cancel₀ hne (by simpa only [one_mul] using he.symm)
    by_cases horth : SpOrth x y
    · obtain ⟨g,hgx,hgy,hgu,hgv⟩ := spPoint_stabilizer_scale_orthogonal_pair
        (pointRep_ne_zero x) (pointRep_ne_zero y) (pointRep_ofVec x) (pointRep_ofVec y) hxy horth s
      have hc₁ := hscale g x s hgx hgu
      have hc₂ := hscale g y 1 hgy (by simpa only [Units.val_one,one_smul] using hgv)
      have he := hM g x y
      rw [hgx,hgy,hc₁,hc₂,map_one,Units.val_one,inv_one,mul_one] at he
      exact hs₁ (hcancel _ he)
    · obtain ⟨g,hgx,hgy,hgu,hgv⟩ := spPoint_stabilizer_scale_nonorthogonal_pair
        (pointRep_ne_zero x) (pointRep_ne_zero y) (pointRep_ofVec x) (pointRep_ofVec y) horth s
      have hc₁ := hscale g x s hgx hgu
      have hc₂ := hscale g y s⁻¹ hgy hgv
      have he := hM g x y
      rw [hgx,hgy,hc₁,hc₂,map_inv,Units.val_inv_eq_inv_val,inv_inv,← pow_two] at he
      exact hs₂ (hcancel _ he)
  obtain ⟨⟨x₀,_,_,_⟩,_⟩ := (symplectic_projective_orbits (r := a) (K := F)).2.2.2 ha
  refine ⟨M x₀ x₀, ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst y
    obtain ⟨g,hg⟩ := exists_smul_eq_point x₀ x
    have he := hM g x₀ x₀
    rw [hg,mul_inv_cancel₀ (ψ (c g x₀)).ne_zero,one_mul] at he
    simpa only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using he
  · rw [hoff x y hxy,Matrix.smul_apply,Matrix.one_apply_ne hxy,smul_zero]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
