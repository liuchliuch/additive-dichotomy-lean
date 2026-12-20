import AdditiveDichotomyRebuild.NativeAlternatingSpinOrbit
import AdditiveDichotomyRebuild.NativeAlternatingSpinDegree

/-! The actual alternating double-cover orbit bounds the fourth-moment
constituent polynomially, contradicting its exponential spin degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv Module Representation FiniteMomentCommutant
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open CFSG.ComponentClassification.CatalogueSchreierAlternating
open CFSG.GH74.Uniqueness.SU.SU13.TA

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option exponentiation.threshold 512

private theorem finrank_le_of_signed_spinOrbit {G W : Type} [Group G] [AddCommGroup W]
    [Module ℂ W] {n : ℕ}
    (σ : Representation ℂ G W) [IsIrreducible σ]
    (F : SpinTuple n → W) (a : SpinTuple n) (ha : F a ≠ 0)
    (hF : ∀ g, ∃ b, σ g (F a) = F b ∨ σ g (F a) = -F b) :
    Module.finrank ℂ W ≤ 2*n^4 := by
  classical
  let FF : Bool × SpinTuple n → W := fun i => if i.1 then F i.2 else -F i.2
  have hspan := span_eq_top_of_irreducible_orbit σ ha FF (fun g => by
    obtain ⟨b,hb | hb⟩ := hF g
    · exact ⟨(true,b), (by simpa [FF] using hb.symm)⟩
    · exact ⟨(false,b), (by simpa [FF] using hb.symm)⟩)
  let : Fintype (SpinTuple n) := Fintype.ofFinite _
  have hdim := finrank_range_le_card (R := ℂ) FF
  change Module.finrank ℂ (Submodule.span ℂ (Set.range FF)) ≤ _ at hdim
  rw [hspan,finrank_top,Fintype.card_prod,Fintype.card_bool] at hdim
  apply hdim.trans (Nat.mul_le_mul_left 2 ?_)
  have hcard := Fintype.card_le_of_injective (fun v : SpinTuple n => v.val) Subtype.val_injective
  simpa [Fintype.card_fin] using hcard

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]

private def spinTraceless : Mat ι →ₗ[ℂ] TraceZero ι where
  toFun M := ⟨M - (Matrix.trace M / (Fintype.card ι : ℂ)) • (1 : Mat ι), by
    change Matrix.trace (_ - _ • (1 : Mat ι)) = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]⟩
  map_add' M N := Subtype.ext (by
    change M+N - (Matrix.trace (M+N) / (Fintype.card ι:ℂ)) • (1:Mat ι) =
      (M - (Matrix.trace M / (Fintype.card ι:ℂ)) • 1) +
        (N - (Matrix.trace N / (Fintype.card ι:ℂ)) • 1)
    rw [Matrix.trace_add,add_div,add_smul]
    abel)
  map_smul' c M := Subtype.ext (by
    change c • M - (Matrix.trace (c • M) / (Fintype.card ι:ℂ)) • (1:Mat ι) =
      c • (M - (Matrix.trace M / (Fintype.card ι:ℂ)) • 1)
    rw [Matrix.trace_smul,smul_eq_mul,mul_div_assoc,smul_sub,smul_smul])

theorem alternating_spin_traceZero_upper
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {n : ℕ} (hn : 8 ≤ n)
    (e : A.simpleSubgroup ≃* AltGroup n) (s : SpinOrbitSource ρ A n e) :
    Fintype.card ι ^ 2 - 1 ≤ 2*n^4 := by
  let u := matrixUnitHom ρ
  let σ := (traceZeroSubrepresentation u).toRepresentation
  let : IsIrreducible σ := traceZero_irreducible ρ hd hm
  let F : SpinTuple n → TraceZero ι := fun a => spinTraceless (s.vector a)
  let a : SpinTuple n := ⟨Fin.castLEEmb (by omega : 4 ≤ n), (Fin.castLEEmb _).injective⟩
  have ha : F a ≠ 0 := by
    intro h
    apply s.vector_ne_scalar a (Matrix.trace (s.vector a) / (Fintype.card ι : ℂ))
    exact sub_eq_zero.mp (congrArg Subtype.val h)
  have hC (g : G) (M : Mat ι) :
      σ g (spinTraceless M) = spinTraceless (conjugationRepresentation u g M) := by
    apply Subtype.ext
    let P := conjugationRepresentation u g
    change P (M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1) =
      P M - (Matrix.trace (P M) / (Fintype.card ι : ℂ)) • 1
    have hP : P (1 : Mat ι) = 1 := by
      change (u g : Mat ι) * 1 * (↑(u g)⁻¹ : Mat ι) = 1
      rw [mul_one]
      exact (u g).val_inv
    have ht : Matrix.trace (P M) = Matrix.trace M := by
      change Matrix.trace ((u g : Mat ι)*M*(↑(u g)⁻¹ : Mat ι)) = _
      exact Matrix.trace_units_conj _ _
    rw [map_sub,map_smul,hP,ht]
  have h := finrank_le_of_signed_spinOrbit σ F a ha (fun g => by
    obtain ⟨b, hb | hb⟩ := s.signed_conjugation g a
    · exact ⟨b,Or.inl (by change σ g (spinTraceless (s.vector a)) = _; rw [hC,hb])⟩
    · exact ⟨b,Or.inr (by change σ g (spinTraceless (s.vector a)) = _; rw [hC,hb,map_neg])⟩)
  change finrank ℂ (TraceZero ι) ≤ _ at h
  rwa [finrank_traceZero] at h

omit [Nonempty ι] in
theorem alternating_spin_formAntiFixed_upper
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (B : MatUnit ι) {t : ℝ} (hts : t=1 ∨ t=-1)
    (ht : (B : Mat ι).transpose = (t:ℂ) • (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {n : ℕ} (hn : 8 ≤ n)
    (e : A.simpleSubgroup ≃* AltGroup n) (s : SpinOrbitSource ρ A n e) :
    (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)-t)/2 ≤ 2*(n:ℝ)^4 := by
  let σ := (formAntiFixedSubrep (matrixUnitHom ρ) B hB).toRepresentation
  have htc : (t:ℂ) = 1 ∨ (t:ℂ) = -1 := by rcases hts with rfl | rfl <;> simp
  let : IsIrreducible σ := formAntiFixed_irreducible_of_moment_three ρ hd B htc ht hB hm
  let F (a : SpinTuple n) : formAntiFixed B :=
    ⟨s.vector a, (mem_formAntiFixed _ _).mpr (s.inverse_neg B hB a)⟩
  let a : SpinTuple n := ⟨Fin.castLEEmb (by omega : 4 ≤ n), (Fin.castLEEmb _).injective⟩
  have hD := finrank_le_of_signed_spinOrbit σ F a (fun h => s.vector_ne_zero _ (congrArg Subtype.val h))
    (fun g => by
      obtain ⟨b, hb | hb⟩ := s.signed_conjugation g a
      · exact ⟨b,Or.inl (Subtype.ext hb)⟩
      · exact ⟨b,Or.inr (Subtype.ext hb)⟩)
  have hR : (Module.finrank ℂ (formAntiFixed B) : ℝ) ≤ 2*(n:ℝ)^4 := by exact_mod_cast hD
  have hd := congrArg Complex.re (finrank_formAntiFixed B (s := (t:ℂ)) (by
    rcases htc with h | h <;> rw [h] <;> norm_num) ht)
  simp only [Complex.natCast_re,Complex.ofReal_re,Complex.sub_re,Complex.mul_re,
    Complex.div_re,Complex.natCast_im] at hd
  norm_num at hd
  linarith

private theorem polynomial_le_spin_power {k : ℕ} (hk : 16 ≤ k) :
    3*(4*k+5)^2 ≤ (2:ℕ)^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hf : 3*(4*(k+1)+5)^2 ≤ 2*(3*(4*k+5)^2) := by
      have hkr : (16:ℤ) ≤ (k:ℤ) := by exact_mod_cast hk
      exact_mod_cast (show (3:ℤ)*(4*((k:ℤ)+1)+5)^2 ≤ 2*(3*(4*(k:ℤ)+5)^2) by nlinarith)
    exact hf.trans (by simpa only [pow_succ'] using Nat.mul_le_mul_left 2 ih)

private theorem n_ge_sixty_six_of_large_moment_alternating
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : (2 : ℕ)^78 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (e : A.simpleSubgroup ≃* AltGroup n) : 66 ≤ n := by
  have hn : 8 ≤ n := by
    by_contra! h
    exact no_small_alternating_socle_of_small_fourth_moment ρ hm (by omega) A (by omega) e
  by_contra! h
  let Q := G ⧸ Subgroup.center G
  have hout := outer_card_dvd_two_of_equiv_outside_six (Or.inr (by omega : 7 ≤ n)) e
  have hidx := Nat.le_of_dvd (by decide : 0 < 2) ((index_dvd_card_outer A).trans hout)
  have hS : Nat.card A.simpleSubgroup ≤ Nat.factorial 66 := by
    let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    rw [Nat.card_congr e.toEquiv,nat_card_alternatingGroup,Nat.card_fin]
    exact (Nat.div_le_self _ _).trans (Nat.factorial_le (by omega))
  have hQ : Nat.card Q ≤ Nat.factorial 66*2 := by
    rw [← A.simpleSubgroup.card_mul_index]
    exact Nat.mul_le_mul hS hidx
  have hstrict : Fintype.card ι ^ 4 < 4 * Nat.card Q := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hm).trans_lt
      (mul_lt_mul_of_pos_right hm (Nat.cast_pos.mpr (Nat.card_pos (α := Q))))
  have hnat : 4 * Nat.card Q ≤ (2 : ℕ)^312 :=
    (Nat.mul_le_mul_left 4 hQ).trans (by decide)
  have hpow : (2 : ℕ)^312 ≤ Fintype.card ι^4 := by
    rw [show 312 = 78*4 by decide, pow_mul]
    exact Nat.pow_le_pow_left hd _
  exact (not_lt_of_ge (hnat.trans hpow)) hstrict

private theorem alternating_spin_degree_dominates_orbit (n d : ℕ) (hn : 66 ≤ n)
    (hD : 2^((n-2)/4) ≤ d) :
    (2 : ℝ)*(n:ℝ)^4 < (d:ℝ)*((d:ℝ)-1)/2 := by
  have hN : n ≤ 4*((n-2)/4)+5 := by omega
  have hK : 16 ≤ (n-2)/4 := by omega
  have h : 3*n^2 ≤ d := (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hN 2)).trans
    ((polynomial_le_spin_power hK).trans hD)
  have hd : (3:ℝ)*(n:ℝ)^2 ≤ d := by exact_mod_cast h
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hh : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hr : 2*(n:ℝ)^2 ≤ (d:ℝ)-1 := by nlinarith
  have hp := mul_le_mul hd hr (by positivity : 0 ≤ 2*(n:ℝ)^2) (by positivity : 0 ≤ (d:ℝ))
  nlinarith [show 0 < (n:ℝ)^4 by positivity]

theorem no_alternating_socle_of_large_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hd : (2 : ℕ)^78 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (e : A.simpleSubgroup ≃* AltGroup n) : False := by
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hm]; norm_num
  have hn := n_ge_sixty_six_of_large_moment_alternating ρ hlt hd A e
  have hp := alternating_twoCover_of_moment_two ρ hf hm (by omega) A e
  obtain ⟨s⟩ := nonempty_spinOrbitSource ρ hf hlt A (by omega) e hp
  have hlo := alternating_spin_degree_lower ρ hf hlt A (by omega)
    (k := (n-2)/4) (by omega) e hp
  have hbig := alternating_spin_degree_dominates_orbit n (Fintype.card ι) hn hlo
  have hup := alternating_spin_traceZero_upper ρ (by omega) hm A (by omega) e s
  have hupr : (Fintype.card ι : ℝ)^2-1 ≤ 2*(n:ℝ)^4 := by
    have ht : 1 ≤ Fintype.card ι ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hcast : ((Fintype.card ι ^ 2-1 : ℕ) : ℝ) ≤ 2*(n:ℝ)^4 := by exact_mod_cast hup
    simpa only [Nat.cast_sub ht, Nat.cast_pow, Nat.cast_one] using hcast
  have hdR : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast (show 2 ≤ Fintype.card ι by omega)
  nlinarith [sq_nonneg ((Fintype.card ι : ℝ)-2)]

theorem no_alternating_socle_of_large_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (hd : (2 : ℕ)^78 ≤ Fintype.card ι)
    (B : MatUnit ι) {t : ℝ} (hts : t=1 ∨ t=-1)
    (ht : (B : Mat ι).transpose = (t:ℂ) • (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (e : A.simpleSubgroup ≃* AltGroup n) : False := by
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hm]; norm_num
  have hn := n_ge_sixty_six_of_large_moment_alternating ρ hlt hd A e
  have hp := alternating_twoCover_of_moment_three ρ hf hm (by omega) B hts ht hB A e
  obtain ⟨s⟩ := nonempty_spinOrbitSource ρ hf hlt A (by omega) e hp
  have hlo := alternating_spin_degree_lower ρ hf hlt A (by omega)
    (k := (n-2)/4) (by omega) e hp
  have hbig := alternating_spin_degree_dominates_orbit n (Fintype.card ι) hn hlo
  have hup := alternating_spin_formAntiFixed_upper ρ (by omega) hm B hts ht hB A (by omega) e s
  rcases hts with rfl | rfl
  · linarith
  · have hdR : (0:ℝ) ≤ Fintype.card ι := by positivity
    nlinarith

/-- In the normalized form action it suffices to supply the preserved,
nonzero tensor. Its sign and invertibility follow from the fourth moment. -/
theorem no_alternating_socle_of_large_moment_three_of_tensor
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (hd : (2 : ℕ)^78 ≤ Fintype.card ι)
    (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (e : A.simpleSubgroup ≃* AltGroup n) : False := by
  obtain ⟨hU, ht⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB hm
  let U := hU.unit
  have hUB : (U : Mat ι) = B := hU.unit_spec
  have hPres : ∀ g, (ρ g).val * (U : Mat ι) * (ρ g).val.transpose = (U : Mat ι) := by
    simpa only [hUB] using hB
  rcases ht with ht | ht
  · exact no_alternating_socle_of_large_moment_three ρ hf hm hd U (t := 1)
      (Or.inl rfl) (by simpa [hUB] using ht) hPres A e
  · exact no_alternating_socle_of_large_moment_three ρ hf hm hd U (t := -1)
      (Or.inr rfl) (by simpa [hUB] using ht) hPres A e

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
