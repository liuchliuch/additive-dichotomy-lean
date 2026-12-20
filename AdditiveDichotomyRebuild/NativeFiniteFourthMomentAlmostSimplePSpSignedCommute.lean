import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSignedIncidence

namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open SymplecticHigher SymplecticFlag

attribute [local instance] Classical.propDecidable

/-- A stabilizer of distinct orthogonal projective points can scale the first
representative by any nonzero factor while fixing the second representative. -/
theorem spPoint_stabilizer_scale_orthogonal_pair {a : ℕ} {F : Type} [Field F]
    {x y : SpPoint a F} {u v : Fin a ⊕ Fin a → F}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : x = SpPoint.ofVec u hu) (hy : y = SpPoint.ofVec v hv)
    (hxy : x ≠ y) (horth : SpOrth x y) (s : Fˣ) :
    ∃ g : StatedSp a F, g • x = x ∧ g • y = y ∧
      spAct g u = (s : F) • u ∧ spAct g v = v := by
  have huv := (spOrth_ofVec_iff hu hv).mp (hx ▸ hy ▸ horth)
  have hne : SpPoint.ofVec u hu ≠ SpPoint.ofVec v hv := hx ▸ hy ▸ hxy
  have hsu : (s : F) • u ≠ 0 := smul_ne_zero s.ne_zero hu
  have heq := ofVec_smul_eq hu s.ne_zero hsu
  have hli := linearIndependent_of_ofVec_ne hu hv hne
  have hli' := linearIndependent_of_ofVec_ne hsu hv (by rwa [heq])
  have hsuv : pairedSympForm F a ((s : F) • u) v = 0 := by
    rw [map_smul, LinearMap.smul_apply, huv, smul_zero]
  obtain ⟨m, b, hb, hb₁, hb₂, hdim⟩ := alternating_isotropic_pair_extension
    SymplecticFlag.pairedSympForm_isAlt SymplecticFlag.pairedSympForm_nondegenerate hli huv
  obtain ⟨m', b', hb', hb₁', hb₂', hdim'⟩ := alternating_isotropic_pair_extension
    SymplecticFlag.pairedSympForm_isAlt SymplecticFlag.pairedSympForm_nondegenerate hli' hsuv
  have hm : m + 2 = a := by rw [finrank_standard] at hdim; omega
  have hm' : m' = m := by rw [finrank_standard] at hdim'; omega
  subst hm hm'
  obtain ⟨g, hg⟩ := exists_smul_eq_of_bases hb hb'
  have hgu : spAct g u = (s : F) • u :=
    (congrArg (spAct g) hb₁.symm).trans ((hg _).trans hb₁')
  have hgv : spAct g v = v :=
    (congrArg (spAct g) hb₂.symm).trans ((hg _).trans hb₂')
  refine ⟨g, ?_, ?_, hgu, hgv⟩
  · rw [hx, smul_ofVec]
    apply SpPoint.ext
    rw [line_ofVec, line_ofVec, hgu]
    exact Submodule.span_singleton_smul_eq s.isUnit u
  · rw [hy, smul_ofVec]
    exact SpPoint.ext (by rw [line_ofVec, line_ofVec, hgv])

section SignedMatrices

variable {a : ℕ} {F : Type} [Field F] [Fintype F]

omit [Fintype F] in
private theorem pairing_of_pointRepresentatives_eq_zero_iff
    (v : SpPoint a F → Fin a ⊕ Fin a → F) (hv : ∀ x, v x ≠ 0)
    (hrep : ∀ x, x = SpPoint.ofVec (v x) (hv x)) (x y : SpPoint a F) :
    pairedSympForm F a (v x) (v y) = 0 ↔ SpOrth x y :=
  (spOrth_ofVec_iff (hv x) (hv y)).symm.trans (by
    exact iff_of_eq (congrArg₂ SpOrth (hrep x).symm (hrep y).symm))

/-- In odd characteristic, the simultaneous symplectic action with the two
quadratic-character factors has invariant matrices spanned by the identity
and the signed pairing matrix. Representatives can be chosen arbitrarily. -/
theorem spPoint_signed_matrix_coefficients_of_representatives (ha : 2 ≤ a)
    (hchar : ringChar F ≠ 2)
    (v : SpPoint a F → Fin a ⊕ Fin a → F) (hv : ∀ x, v x ≠ 0)
    (hrep : ∀ x, x = SpPoint.ofVec (v x) (hv x))
    (c : StatedSp a F → SpPoint a F → F)
    (hc : ∀ g x, spAct g (v x) = c g x • v (g • x))
    (M : Matrix (SpPoint a F) (SpPoint a F) ℂ)
    (hM : ∀ g x y, M (g • x) (g • y) =
      (quadraticChar F (c g x) : ℂ) * (quadraticChar F (c g y) : ℂ) * M x y) :
    ∃ α β : ℂ, ∀ x y, M x y = α * (if x = y then 1 else 0) +
      β * (quadraticChar F (pairedSympForm F a (v x) (v y)) : ℂ) := by
  classical
  let A (x y : SpPoint a F) : ℂ := quadraticChar F (pairedSympForm F a (v x) (v y))
  let χ (g : StatedSp a F) (x : SpPoint a F) : ℂ := quadraticChar F (c g x)
  have hsign (g : StatedSp a F) (x : SpPoint a F) : χ g x * χ g x = 1 := by
    have hcn : c g x ≠ 0 := by
      intro h
      apply hv x
      apply spAct_injective g
      rw [hc, h, zero_smul, map_zero]
    change (quadraticChar F (c g x) : ℂ) * (quadraticChar F (c g x) : ℂ) = 1
    rcases quadraticChar_dichotomy hcn with h | h <;> rw [h] <;> norm_num
  have hA (g : StatedSp a F) (x y : SpPoint a F) :
      A (g • x) (g • y) = χ g x * χ g y * A x y := by
    have hform := pairedSympForm_mulVec g (v x) (v y)
    change pairedSympForm F a (spAct g (v x)) (spAct g (v y)) = _ at hform
    have hform' : c g x * (c g y * pairedSympForm F a (v (g • x)) (v (g • y))) =
        pairedSympForm F a (v x) (v y) := by
      simpa only [hc g x, hc g y, map_smul, LinearMap.smul_apply, smul_eq_mul,
        mul_comm, mul_left_comm, mul_assoc] using hform
    have h := congrArg (fun t : F => (quadraticChar F t : ℂ)) hform'
    simp only [map_mul, Int.cast_mul] at h
    change χ g x * (χ g y * A (g • x) (g • y)) = A x y at h
    rw [← mul_assoc] at h
    rw [← h, ← mul_assoc, mul_mul_mul_comm (χ g x) (χ g y), hsign, hsign, one_mul, one_mul]
  have hAorth (x y : SpPoint a F) (h : SpOrth x y) : A x y = 0 := by
    simp [A, (pairing_of_pointRepresentatives_eq_zero_iff v hv hrep x y).mpr h]
  obtain ⟨x₀, y₀, hxy₀, hnonorth₀⟩ := (symplectic_projective_orbits (r := a) (K := F)).2.2.2 ha |>.2
  have hA₀ : A x₀ y₀ ≠ 0 := by
    intro h
    change (quadraticChar F (pairedSympForm F a (v x₀) (v y₀)) : ℂ) = 0 at h
    apply hnonorth₀
    apply (pairing_of_pointRepresentatives_eq_zero_iff v hv hrep x₀ y₀).mp
    apply quadraticChar_eq_zero_iff.mp
    exact_mod_cast h
  let β := M x₀ y₀ / A x₀ y₀
  have hβ : β * A x₀ y₀ = M x₀ y₀ := div_mul_cancel₀ _ hA₀
  refine ⟨M x₀ x₀, β, ?_⟩
  intro x y
  change M x y = M x₀ x₀ * (if x = y then 1 else 0) + β * A x y
  by_cases hxy : x = y
  · subst y
    obtain ⟨g, hg⟩ := exists_smul_eq_point x₀ x
    have hd := hM g x₀ x₀
    change M (g • x₀) (g • x₀) = χ g x₀ * χ g x₀ * M x₀ x₀ at hd
    rw [hg, hsign, one_mul] at hd
    rw [hd, ite_eq_left rfl, hAorth x x (spOrth_self x), mul_one, mul_zero, add_zero]
  · rw [ite_eq_right hxy, mul_zero, zero_add]
    by_cases horth : SpOrth x y
    · obtain ⟨s, hs⟩ := quadraticChar_exists_neg_one' hchar
      obtain ⟨g, hgx, hgy, hgu, hgv⟩ := spPoint_stabilizer_scale_orthogonal_pair
        (hv x) (hv y) (hrep x) (hrep y) hxy horth s
      have hc₁ : c g x = (s : F) := by
        apply smul_left_injective F (hv x)
        simpa only [hgx, hgu] using (hc g x).symm
      have hc₂ : c g y = 1 := by
        apply smul_left_injective F (hv y)
        simpa only [hgy, hgv, one_smul] using (hc g y).symm
      have hzero := hM g x y
      rw [hgx, hgy, hc₁, hc₂, hs, map_one] at hzero
      simp only [Int.cast_neg, Int.cast_one, mul_one, neg_one_mul] at hzero
      rw [hAorth x y horth, mul_zero]
      linear_combination (1 / 2 : ℂ) * hzero
    · obtain ⟨g, hgx, hgy⟩ := (exists_smul_pair_iff hxy₀ hxy).mpr
        ⟨fun h => (hnonorth₀ h).elim, fun h => (horth h).elim⟩
      have hAg := hA g x₀ y₀
      rw [hgx, hgy] at hAg
      have hMg := hM g x₀ y₀
      change M (g • x₀) (g • y₀) = χ g x₀ * χ g y₀ * M x₀ y₀ at hMg
      rw [hgx, hgy] at hMg
      rw [hMg, hAg, ← hβ]
      ring

/-- The two matrix generators for the chosen projective representatives. -/
theorem spPoint_signed_matrix_coefficients (ha : 2 ≤ a) (hchar : ringChar F ≠ 2)
    (c : StatedSp a F → SpPoint a F → F)
    (hc : ∀ g x, spAct g (pointRep x) = c g x • pointRep (g • x))
    (M : Matrix (SpPoint a F) (SpPoint a F) ℂ)
    (hM : ∀ g x y, M (g • x) (g • y) =
      (quadraticChar F (c g x) : ℂ) * (quadraticChar F (c g y) : ℂ) * M x y) :
    ∃ α β : ℂ, ∀ x y, M x y = α * (if x = y then 1 else 0) +
      β * pointSignedIncidence a F x y := by
  classical
  simpa only [pointSignedIncidence_apply] using
    spPoint_signed_matrix_coefficients_of_representatives ha hchar pointRep
      pointRep_ne_zero pointRep_ofVec c hc M hM

theorem pointSignedIncidence_ne_zero (ha : 2 ≤ a) : pointSignedIncidence a F ≠ 0 := by
  classical
  obtain ⟨x, y, -, hnonorth⟩ := (symplectic_projective_orbits (r := a) (K := F)).2.2.2 ha |>.2
  intro h
  have hxy := congrFun (congrFun h x) y
  change pointSignedIncidence a F x y = 0 at hxy
  rw [pointSignedIncidence_apply] at hxy
  apply hnonorth
  apply (pairing_of_pointRepresentatives_eq_zero_iff pointRep pointRep_ne_zero pointRep_ofVec x y).mp
  apply quadraticChar_eq_zero_iff.mp
  exact_mod_cast hxy

end SignedMatrices

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
