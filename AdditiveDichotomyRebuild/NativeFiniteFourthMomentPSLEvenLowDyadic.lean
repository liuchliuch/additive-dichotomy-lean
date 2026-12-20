import AdditiveDichotomyRebuild.NativeCFSGLinearAffineNormOne
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSLOddHigherWeights
import CFSG.LieType.SemisimpleCentralizers.HeldLangCoverLift

/-! The low-rank even-field PSL cover and its full row-weight bound in
the original dyadic second-moment representation. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.SemisimpleCentralizers.HeldLang CFSG.LieType.Steinberg.CentralExt.SLClosed
open CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open NativeResidualAlmostSimple NativeResidualTensorFactors Module Matrix
open scoped MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The actual perfect layer is a quotient of the standard special linear
group for the even fields under consideration. Axiom's separating root
relations cover rank two from field order eight and rank three from four. -/
theorem psl_even_actual_cover (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m f : ℕ} (hm : 3 ≤ m) (hf : 2 ≤ f) (hne : ¬ (m = 3 ∧ f = 2))
    (hM : LieModel A.simpleSubgroup .PSL m 2 f) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 2^f ∧
      ∃ (e : A.simpleSubgroup ≃* LinearFlag.projectiveSL m F)
        (b : SL(m,F) →* socleLift A),
        e.toMonoidHom.comp ((socleLiftProjection A).comp b) = LinearFlag.proj m F := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = k+1 := ⟨m-1,by omega⟩
  obtain ⟨F,_,_,hF,⟨e⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel hM
  let : Fintype F := Fintype.ofFinite F
  let φ := e.toMonoidHom.comp (socleLiftProjection A)
  have hφ : Function.Surjective φ := e.surjective.comp (socleLiftProjection_surjective A)
  have hφker : φ.ker = (socleLiftProjection A).ker := by
    ext x
    exact e.map_eq_one_iff
  have hφc : φ.ker ≤ Subgroup.center (socleLift A) := by
    rw [hφker]
    exact socleLiftProjection_ker_central A
  have hFour : 4 ≤ Nat.card F := by
    rw [hF]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hf
  have hExc : ¬ (k = 2 ∧ Nat.card F = 4) := by
    rintro ⟨hk,hcard⟩
    apply hne
    refine ⟨by omega,?_⟩
    apply Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))
    exact hF.symm.trans hcard
  let q := LinearFlag.proj (k+1) F
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  obtain ⟨b,hb,_⟩ := exists_surjective_lift q φ hq hφ hφc (socleLift_perfect A)
    (fun _ _ _ π hπ hπc => sl_exists_section_of_separating (by omega)
      (separating_of_card (by omega) (by omega) hExc (by omega)) hπ hπc)
  exact ⟨F,inferInstance,inferInstance,hF,e,b,MonoidHom.ext hb⟩

/-- Choose an actual cover and a nontrivial represented line radical. -/
theorem psl_even_actual_row_cover
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {k f : ℕ} (hk : 1 ≤ k) (hf : 2 ≤ f) (hne : ¬ (k+2 = 3 ∧ f = 2))
    (hM : LieModel A.simpleSubgroup .PSL (k+2) 2 f) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Nat.card F = 2^f ∧
      ∃ (u : A.simpleSubgroup ≃* LinearFlag.projectiveSL (k+2) F)
        (b : SL(k+2,F) →* socleLift A),
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = LinearFlag.proj (k+2) F ∧
        ∃ t : LineRow k F, ((MultiplicityBellForms.representation ρ).comp
          ((socleLift A).subtype.comp b)) (slRowTranslation t) ≠ 1 := by
  obtain ⟨F,_,_,hF,u,b,hb⟩ := psl_even_actual_cover A (by omega) hf hne hM
  let : Fintype F := Fintype.ofFinite F
  let σ := (MultiplicityBellForms.representation ρ).comp ((socleLift A).subtype.comp b)
  let i : Fin (k+1) := ⟨0,by omega⟩
  let t : LineRow k F := Pi.single i 1
  have ht : t ≠ 0 := by
    intro he
    have h := congrFun he i
    simp [t] at h
  have hσ : σ (slRowTranslation t) ≠ 1 := by
    intro he
    have hρb : ρ (b (slRowTranslation t)).val = ρ 1 := by
      apply Subtype.ext
      apply Matrix.toLin'.injective
      change σ (slRowTranslation t) = (MultiplicityBellForms.representation ρ) 1
      rw [he,map_one]
    have hb1 : b (slRowTranslation t) = 1 := Subtype.ext (hρ hρb)
    have h := DFunLike.congr_fun hb (slRowTranslation t)
    change u (socleLiftProjection A (b (slRowTranslation t))) = _ at h
    rw [hb1,map_one,map_one] at h
    exact projective_slRowTranslation_ne_one ht h.symm
  exact ⟨F,inferInstance,inferInstance,hF,u,b,hb,t,hσ⟩

/-- The full row-weight lower bound is retained on the given faithful
complex representation of the actual central extension. -/
theorem degree_lower_even_linear_row
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m f : ℕ} (hm : 3 ≤ m) (hf : 2 ≤ f) (hne : ¬ (m = 3 ∧ f = 2))
    (hM : LieModel A.simpleSubgroup .PSL m 2 f) :
    2^(f*(m-1))-1 ≤ Fintype.card ι := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = k+2 := ⟨m-2,by omega⟩
  obtain ⟨F,_,_,hF,_,b,_,hn⟩ := psl_even_actual_row_cover ρ hρ A (by omega) hf hne hM
  have hFc : Fintype.card F = 2^f := Fintype.card_eq_nat_card.trans hF
  let σ := (MultiplicityBellForms.representation ρ).comp ((socleLift A).subtype.comp b)
  have hlo := slRow_degree_lower (by omega : 1 ≤ k) σ hn
  rw [hFc,← pow_mul,Module.finrank_fintype_fun_eq_card] at hlo
  simpa only [show k+2-1 = k+1 by omega] using hlo

private theorem exponent_le_of_sub_one_pow_le {j b : ℕ} (hj : 0 < j)
    (h : (2:ℕ)^b-1 ≤ 2^j) : b ≤ j := by
  by_contra! hlt
  have hle : (2:ℕ)^(j+1) ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hle
  have hp := Nat.one_lt_two_pow hj.ne'
  omega

/-- In the actual original dyadic unitary moment, the primitive period
and the full row-weight degree exclude PSL₃ and PSL₄ over nonbinary
even fields. The exceptional cover of PSL₃(4) is unnecessary because its
projective order has no such primitive period. -/
theorem no_even_linear_low_socle_of_dyadic_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m f j : ℕ} (hm : 3 ≤ m) (hf : 2 ≤ f) (hj : 4 ≤ j)
    (hd : Fintype.card ι = 2^j) (hM : LieModel A.simpleSubgroup .PSL m 2 f) : False := by
  have hd₂ : 2 ≤ Fintype.card ι := by rw [hd]; exact Nat.one_lt_two_pow (by omega)
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*j) (by omega) (by omega)
  have hrd : r ∣ Fintype.card ι^2-1 := by
    rw [hd,← pow_mul,mul_comm j 2]
    exact hr.dvd
  have hp := primitive_even_linear_socle_rank A hm (by omega) (by omega : 0 < 2*j)
    hM hr (hrd.trans (degree_sq_sub_one_dvd_projective_order ρ hd₂ hmom))
  have hne : ¬ (m = 3 ∧ f = 2) := by
    rintro ⟨rfl,rfl⟩
    omega
  have hLow := degree_lower_even_linear_row ρ hρ A hm hf hne hM
  rw [hd] at hLow
  have he := exponent_le_of_sub_one_pow_le (by omega) hLow
  have h₁ : f*(m-1)+f = f*m := by
    calc
      f*(m-1)+f = f*((m-1)+1) := by simp only [Nat.mul_add,Nat.mul_one]
      _ = f*m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have h₂ : f < f*(m-1) := by
    have := Nat.mul_lt_mul_of_pos_left (show 1 < m-1 by omega) (show 0 < f by omega)
    simpa only [mul_one] using this
  omega

/-- The same low-rank exclusion applies to the actual normalized
fourth-moment-three representation for either sign of the form. -/
theorem no_even_linear_low_socle_of_dyadic_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (B : Matrix ι ι ℂ) (hB : B ≠ 0)
    (hpres : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m f j : ℕ} (hm : 3 ≤ m) (hf : 2 ≤ f) (hj : 5 ≤ j)
    (hd : Fintype.card ι = 2^j) (hM : LieModel A.simpleSubgroup .PSL m 2 f) : False := by
  obtain ⟨k,hk,r,hr,hrQ⟩ :=
    dyadic_form_moment_three_projective_period ρ B hB hpres hmom hj hd
  have hp := primitive_even_linear_socle_rank A hm (by omega) (by omega : 0 < k) hM hr hrQ
  have hne : ¬ (m = 3 ∧ f = 2) := by
    rintro ⟨rfl,rfl⟩
    omega
  have hLow := degree_lower_even_linear_row ρ hρ A hm hf hne hM
  rw [hd] at hLow
  have he := exponent_le_of_sub_one_pow_le (by omega) hLow
  have h₁ : f*(m-1)+f = f*m := by
    calc
      f*(m-1)+f = f*((m-1)+1) := by simp only [Nat.mul_add,Nat.mul_one]
      _ = f*m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have h₂ : f*(m-1) ≥ f+3 := by
    have hS : f*(m-2)+f = f*(m-1) := by
      calc
        f*(m-2)+f = f*((m-2)+1) := by simp only [Nat.mul_add,Nat.mul_one]
        _ = f*(m-1) := by rw [show m-2+1 = m-1 by omega]
    have hThree : 3 ≤ f*(m-2) := by
      by_cases h3 : m = 3
      · subst m
        simp only [Nat.reduceSub,mul_one]
        exact by omega
      · have h :=
          Nat.mul_le_mul hf (show 2 ≤ m-2 by omega)
        omega
    omega
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
