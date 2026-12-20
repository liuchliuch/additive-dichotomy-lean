import AdditiveDichotomyRebuild.NativePauliTransitiveCoreLargeRee
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSuzuki
import CFSG.LocalAnalysis.ComponentClassification.CatLeafInputs
import CFSG.ClassicalInvolution.Orders.Classical
import CFSG.ClassicalInvolution.Orders.Twisted
import CFSG.ClassicalInvolution.Orders.Ree
import CFSG.Timmesfeld.Orders.Classical
import CFSG.Timmesfeld.Orders.Exceptional
import CFSG.LocalAnalysis.ComponentInitial.SymplecticModelOuterTwoPart
import CFSG.LocalAnalysis.ComponentInitial.LinearModelOuterTwoPart

/-! The arithmetic of the pinned Axiom order formulas, using the
already isolated components of the concrete order proofs. The common
arithmetic is from CFSG's CatLeafProofLieOrderArith (Apache 2.0). -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore.DyadicLieOrders

open CFSG CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.Open
open CFSG.ComponentClassification.CatLeaf CFSG.LocalAnalysis.ComponentInitial
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

@[expose] def lieOrderCofactor : StatedLieTag → ℕ → ℕ → ℕ
  | .PSL, n, q => ∏ i ∈ Finset.Icc 2 n, (q ^ i - 1)
  | .PSU, n, q => ∏ i ∈ Finset.Icc 2 n, (if Even i then q ^ i - 1 else q ^ i + 1)
  | .PSp, n, q => ∏ i ∈ Finset.Icc 1 n, (q ^ (2 * i) - 1)
  | .POmegaOdd, n, q => ∏ i ∈ Finset.Icc 1 n, (q ^ (2 * i) - 1)
  | .POmegaPlus, n, q => (q ^ n - 1) * ∏ i ∈ Finset.Icc 1 (n - 1), (q ^ (2 * i) - 1)
  | .POmegaMinus, n, q => (q ^ n + 1) * ∏ i ∈ Finset.Icc 1 (n - 1), (q ^ (2 * i) - 1)
  | .G2, _, q => (q ^ 6 - 1) * (q ^ 2 - 1)
  | .F4, _, q => (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1)
  | .E6, _, q => (q ^ 12 - 1) * (q ^ 9 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 - 1) *
      (q ^ 2 - 1)
  | .E7, _, q => (q ^ 18 - 1) * (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 10 - 1) * (q ^ 8 - 1) *
      (q ^ 6 - 1) * (q ^ 2 - 1)
  | .E8, _, q => (q ^ 30 - 1) * (q ^ 24 - 1) * (q ^ 20 - 1) * (q ^ 18 - 1) * (q ^ 14 - 1) *
      (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 2 - 1)
  | .twistedE6, _, q => (q ^ 12 - 1) * (q ^ 9 + 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 + 1) *
      (q ^ 2 - 1)
  | .trialityD4, _, q => (q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1)
  | .twistedB2, _, q => (q ^ 2 + 1) * (q - 1)
  | .twistedG2, _, q => (q ^ 3 + 1) * (q - 1)
  | .twistedF4, _, q => (q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1)
  | .Tits, _, _ => 8775

theorem lieOrderNumerator_eq {t : StatedLieTag} {n p f : ℕ} (hadm : StatedLieAdmissible t n p f) :
    lieOrderNumerator t n (p ^ f) =
      (p ^ f) ^ lieSylowExponent t n * lieOrderCofactor t n (p ^ f) := by
  cases t
  case Tits =>
    obtain ⟨-, -, -, rfl, rfl⟩ := hadm
    norm_num [lieOrderNumerator, lieOrderCofactor, lieSylowExponent]
  all_goals simp only [lieOrderNumerator, lieOrderCofactor, lieSylowExponent, mul_assoc]

theorem coprime_pow_sub_one {p q i : ℕ} (hp : p.Prime) (hpq : p ∣ q) (hq : 1 ≤ q)
    (hi : 1 ≤ i) : Nat.Coprime (q ^ i - 1) p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  have h1 : p ∣ q ^ i := dvd_pow hpq (by omega)
  have h2 : p ∣ q ^ i - (q ^ i - 1) := Nat.dvd_sub h1 h
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hq)] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h2)

theorem coprime_pow_add_one {p q i : ℕ} (hp : p.Prime) (hpq : p ∣ q) (hi : 1 ≤ i) :
    Nat.Coprime (q ^ i + 1) p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  have h1 : p ∣ q ^ i := dvd_pow hpq (by omega)
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h))

theorem coprime_triality_factor {p q : ℕ} (hp : p.Prime) (hpq : p ∣ q) :
    Nat.Coprime (q ^ 8 + q ^ 4 + 1) p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  have h1 : p ∣ q ^ 8 + q ^ 4 := dvd_add (dvd_pow hpq (by norm_num)) (dvd_pow hpq (by norm_num))
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h))

theorem lieOrderCofactor_coprime {t : StatedLieTag} {n p f : ℕ}
    (hadm : StatedLieAdmissible t n p f) : Nat.Coprime (lieOrderCofactor t n (p ^ f)) p := by
  have hp := hadm.1
  have hf := hadm.2.1
  have hpq : p ∣ p ^ f := dvd_pow_self p (by omega)
  have hq : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp.pos
  have hs : ∀ i, 1 ≤ i → Nat.Coprime ((p ^ f) ^ i - 1) p := fun i hi =>
    coprime_pow_sub_one hp hpq hq hi
  have ha : ∀ i, 1 ≤ i → Nat.Coprime ((p ^ f) ^ i + 1) p := fun i hi =>
    coprime_pow_add_one hp hpq hi
  have h1 : Nat.Coprime (p ^ f - 1) p := by simpa using hs 1 le_rfl
  cases t
  case PSL => exact Nat.Coprime.prod_left fun i hi => hs i (by simp at hi; omega)
  case PSU =>
    refine Nat.Coprime.prod_left fun i hi => ?_
    have hi' : 1 ≤ i := by simp at hi; omega
    split_ifs
    · exact hs i hi'
    · exact ha i hi'
  case PSp => exact Nat.Coprime.prod_left fun i hi => hs _ (by simp at hi; omega)
  case POmegaOdd => exact Nat.Coprime.prod_left fun i hi => hs _ (by simp at hi; omega)
  case POmegaPlus =>
    obtain ⟨-, -, hn⟩ := hadm
    exact Nat.Coprime.mul_left (hs n (by omega))
      (Nat.Coprime.prod_left fun i hi => hs _ (by simp at hi; omega))
  case POmegaMinus =>
    obtain ⟨-, -, hn⟩ := hadm
    exact Nat.Coprime.mul_left (ha n (by omega))
      (Nat.Coprime.prod_left fun i hi => hs _ (by simp at hi; omega))
  case Tits =>
    obtain ⟨-, -, -, rfl, -⟩ := hadm
    show Nat.Coprime 8775 2
    decide
  case trialityD4 =>
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_triality_factor hp hpq)
      (hs 6 (by norm_num))) (hs 2 (by norm_num))
  case twistedB2 => exact Nat.Coprime.mul_left (ha 2 (by norm_num)) h1
  case twistedG2 => exact Nat.Coprime.mul_left (ha 3 (by norm_num)) h1
  case twistedF4 =>
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (ha 6 (by norm_num))
      (hs 4 (by norm_num))) (ha 3 (by norm_num))) h1
  all_goals
    simp only [lieOrderCofactor]
    repeat' first
      | exact hs _ (by norm_num)
      | exact ha _ (by norm_num)
      | refine Nat.Coprime.mul_left ?_ ?_

theorem lieOrderCofactor_ne_zero {t : StatedLieTag} {n p f : ℕ}
    (hadm : StatedLieAdmissible t n p f) : lieOrderCofactor t n (p ^ f) ≠ 0 := by
  have hc := lieOrderCofactor_coprime hadm
  intro h0
  rw [h0, Nat.coprime_zero_left] at hc
  exact hadm.1.one_lt.ne' hc

theorem sub_one_dvd_sq_sub_one (q : ℕ) : q - 1 ∣ q ^ 2 - 1 := by
  simpa using Nat.sub_dvd_pow_sub_pow q 1 2

theorem add_one_dvd_sq_sub_one (q : ℕ) : q + 1 ∣ q ^ 2 - 1 := by
  rw [show q ^ 2 - 1 = q ^ 2 - 1 ^ 2 by norm_num, Nat.sq_sub_sq]
  exact dvd_mul_right _ _

theorem lieOrderDivisor_dvd_cofactor {t : StatedLieTag} {n p f : ℕ}
    (hadm : StatedLieAdmissible t n p f) :
    lieOrderDivisor t n (p ^ f) ∣ lieOrderCofactor t n (p ^ f) := by
  set q := p ^ f with hq
  cases t
  case PSL =>
    obtain ⟨-, -, hn, -, -⟩ := hadm
    have h2 : (2 : ℕ) ∈ Finset.Icc 2 n := by simp; omega
    exact (Nat.gcd_dvd_right _ _).trans ((sub_one_dvd_sq_sub_one q).trans
      (Finset.dvd_prod_of_mem (fun i => q ^ i - 1) h2))
  case PSU =>
    obtain ⟨-, -, hn, -⟩ := hadm
    have h2 : (2 : ℕ) ∈ Finset.Icc 2 n := by simp; omega
    have h := Finset.dvd_prod_of_mem (fun i => if Even i then q ^ i - 1 else q ^ i + 1) h2
    simp only [even_two, ite_true] at h
    exact (Nat.gcd_dvd_right _ _).trans ((add_one_dvd_sq_sub_one q).trans h)
  case PSp =>
    obtain ⟨-, -, hn, -⟩ := hadm
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := by simp; omega
    have h := Finset.dvd_prod_of_mem (fun i => q ^ (2 * i) - 1) h1
    simp only [mul_one] at h
    exact (Nat.gcd_dvd_right _ _).trans ((sub_one_dvd_sq_sub_one q).trans h)
  case POmegaOdd =>
    obtain ⟨hp, -, hn, hp2⟩ := hadm
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := by simp; omega
    have h := Finset.dvd_prod_of_mem (fun i => q ^ (2 * i) - 1) h1
    simp only [mul_one] at h
    have hodd : Odd q := (hp.eq_two_or_odd'.resolve_left hp2).pow
    have he : Even (q ^ 2 - 1) := Nat.Odd.sub_odd hodd.pow odd_one
    exact (even_iff_two_dvd.mp he).trans h
  case POmegaPlus => exact (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)
  case POmegaMinus => exact (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)
  case E6 => exact (Nat.gcd_dvd_right _ _).trans ((sub_one_dvd_sq_sub_one q).trans
      (dvd_mul_left _ _))
  case E7 => exact (Nat.gcd_dvd_right _ _).trans ((sub_one_dvd_sq_sub_one q).trans
      (dvd_mul_left _ _))
  case twistedE6 => exact (Nat.gcd_dvd_right _ _).trans ((add_one_dvd_sq_sub_one q).trans
      (dvd_mul_left _ _))
  all_goals exact one_dvd _

theorem not_dvd_lieOrderDivisor {t : StatedLieTag} {n p f : ℕ}
    (hadm : StatedLieAdmissible t n p f) : ¬ p ∣ lieOrderDivisor t n (p ^ f) := fun h =>
  (Nat.Prime.coprime_iff_not_dvd hadm.1).mp ((lieOrderCofactor_coprime hadm).symm)
    (h.trans (lieOrderDivisor_dvd_cofactor hadm))

theorem lieOrderDivisor_ne_zero {t : StatedLieTag} {n p f : ℕ}
    (hadm : StatedLieAdmissible t n p f) : lieOrderDivisor t n (p ^ f) ≠ 0 := fun h0 =>
  lieOrderCofactor_ne_zero hadm (Nat.eq_zero_of_zero_dvd (h0 ▸ lieOrderDivisor_dvd_cofactor hadm))

theorem lieOrderDivisor_dvd_numerator {t : StatedLieTag} {n p f : ℕ}
    (hadm : StatedLieAdmissible t n p f) :
    lieOrderDivisor t n (p ^ f) ∣ lieOrderNumerator t n (p ^ f) := by
  rw [lieOrderNumerator_eq hadm]
  exact (lieOrderDivisor_dvd_cofactor hadm).mul_left _

theorem factorization_lieOrderNumerator {t : StatedLieTag} {n p f : ℕ}
    (hadm : StatedLieAdmissible t n p f) :
    (lieOrderNumerator t n (p ^ f)).factorization p = lieSylowExponent t n * f := by
  have hp := hadm.1
  rw [lieOrderNumerator_eq hadm, ← pow_mul,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (lieOrderCofactor_ne_zero hadm),
    Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd
      ((Nat.Prime.coprime_iff_not_dvd hp).mp (lieOrderCofactor_coprime hadm).symm), add_zero,
    mul_comm]


theorem toNat_pow_sub_neg_one_pow {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    ((q : ℤ) ^ i - (-1 : ℤ) ^ i).toNat = if Even i then q ^ i - 1 else q ^ i + 1 := by
  rcases Nat.even_or_odd i with hi | hi
  · rw [ite_eq_left hi, hi.neg_one_pow]
    have h1 : 1 ≤ q ^ i := Nat.one_le_pow _ _ hq
    have h2 : ((q : ℤ) ^ i - 1) = ((q ^ i - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1]
      push_cast
      ring
    rw [h2, Int.toNat_natCast]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hi), hi.neg_one_pow]
    have h2 : ((q : ℤ) ^ i - -1) = ((q ^ i + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [h2, Int.toNat_natCast]

private theorem card_eq_lieOrder
    {X : Type} [Group X] {t : StatedLieTag} {n p f : ℕ} (hadm : StatedLieAdmissible t n p f)
    (h : LieModel X t n p f) (hTits : t ≠ .Tits) :
    Nat.card X = lieOrderNumerator t n (p ^ f) / lieOrderDivisor t n (p ^ f) := by
  have hp : p.Prime := hadm.1
  have hf : 1 ≤ f := hadm.2.1
  cases t
  case PSL =>
    obtain ⟨-, -, hn, -, -⟩ := hadm
    rw [(linear_model_outer_two_part_bound X n p f
      (h.statedClassicalModel_of_ne_zero (by omega))).1]
    rfl
  case PSU =>
    obtain ⟨-, -, hn, -⟩ := hadm
    have hModel := h.statedClassicalModel_of_ne_zero (by omega)
    have hc : Nat.card X = ordTwistedA (n-1) (p^f) := by
      by_cases he : p=2
      · subst p
        exact (Timmesfeld.card_statedClassicalModel_two hModel).2.1 rfl
      · exact (ClassicalInvolution.card_statedClassicalModel_of_ne_two he hModel).2.1 rfl
    rw [hc, ordTwistedA, Nat.sub_add_cancel (by omega : 1 ≤ n), mul_comm (n - 1) n,
      Finset.prod_congr rfl fun i _ => toNat_pow_sub_neg_one_pow (Nat.one_le_pow _ _ hp.pos) i]
    rfl
  case PSp =>
    obtain ⟨-, -, hn, -⟩ := hadm
    rw [(symplectic_model_outer_two_part_bound X n p f
      (h.statedClassicalModel_of_ne_zero (by omega))).1]
    rfl
  case POmegaOdd =>
    obtain ⟨-, -, hn, hp2⟩ := hadm
    have hc := (ClassicalInvolution.card_statedClassicalModel_of_ne_two hp2
      (h.statedClassicalModel_of_ne_zero (by omega))).2.2.2.1 rfl
    have hodd : Odd (p ^ f) := (hp.eq_two_or_odd'.resolve_left hp2).pow
    rw [hc, ordBC, ClassicalInvolution.gcd_two_sub_one_of_odd hodd, ← sq]
    rfl
  case POmegaPlus =>
    obtain ⟨-, -, hn⟩ := hadm
    have hsc := h.statedClassicalModel_of_ne_zero (by omega)
    have hc : Nat.card X = ordD n (p ^ f) := by
      by_cases hp2 : p = 2
      · subst hp2
        exact (Timmesfeld.card_statedClassicalModel_two hsc).2.2.2.1 rfl
      · exact (ClassicalInvolution.card_statedClassicalModel_of_ne_two hp2 hsc).2.2.2.2.1 rfl
    rw [hc, ordD]
    rfl
  case POmegaMinus =>
    obtain ⟨-, -, hn⟩ := hadm
    have hsc := h.statedClassicalModel_of_ne_zero (by omega)
    have hc : Nat.card X = ordTwistedD n (p ^ f) := by
      by_cases hp2 : p = 2
      · subst hp2
        exact (Timmesfeld.card_statedClassicalModel_two hsc).2.2.2.2 rfl
      · exact (ClassicalInvolution.card_statedClassicalModel_of_ne_two hp2 hsc).2.2.2.2.2 rfl
    rw [hc, ordTwistedD]
    rfl
  case G2 =>
    rw [(Timmesfeld.card_chevalleyExceptionalModel_untwisted
      (h.chevalleyExceptionalModel (by decide))).1 rfl, ordG2]
    simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
  case F4 =>
    rw [(Timmesfeld.card_chevalleyExceptionalModel_untwisted
      (h.chevalleyExceptionalModel (by decide))).2.1 rfl, ordF4]
    simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
  case E6 =>
    rw [(Timmesfeld.card_chevalleyExceptionalModel_untwisted
      (h.chevalleyExceptionalModel (by decide))).2.2.1 rfl, ordE6]
    rfl
  case E7 =>
    rw [(Timmesfeld.card_chevalleyExceptionalModel_untwisted
      (h.chevalleyExceptionalModel (by decide))).2.2.2.1 rfl, ordE7]
    rfl
  case E8 =>
    rw [(Timmesfeld.card_chevalleyExceptionalModel_untwisted
      (h.chevalleyExceptionalModel (by decide))).2.2.2.2 rfl, ordE8]
    simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
  case twistedE6 =>
    rw [ClassicalInvolution.card_of_twistedChevalleyModel_E6 hp hf
      (h.chevalleyExceptionalModel (by decide)).2, ordTwistedE6]
    rfl
  case trialityD4 =>
    have hce := h.chevalleyExceptionalModel (by decide)
    have hc : Nat.card X = ordTrialityD4 (p ^ f) := by
      by_cases hp2 : p = 2
      · subst hp2
        exact Timmesfeld.card_chevalleyExceptionalModel_two hce
      · exact ClassicalInvolution.card_chevalleyExceptionalModel_of_ne_two hp2 hce
    rw [hc, ordTrialityD4]
    simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
  case twistedB2 =>
    rcases h with ⟨hcl, -⟩ | ⟨-, hce, -⟩ | ⟨-, hrt, -⟩ | ⟨-, -, hsz⟩
    · exact absurd hcl (by decide)
    · exact absurd hce (by decide)
    · exact absurd hrt (by decide)
    · obtain ⟨rfl,a,_,K,_,_,hf',hK,⟨e⟩⟩ := hsz
      have hK' : Nat.card K = 2^(2*a+1) := hf' ▸ hK
      rw [Nat.card_congr e.toEquiv,CFSG.LieType.Ree.suzuki_order hK',hf']
      simp only [lieOrderNumerator,lieOrderDivisor,Nat.div_one]
      exact Nat.mul_right_comm _ _ _
  case twistedG2 =>
    rcases h with ⟨hcl, -⟩ | ⟨-, hce, -⟩ | ⟨-, -, hrt⟩ | ⟨-, hsz, -⟩
    · exact absurd hcl (by decide)
    · exact absurd hce (by decide)
    · obtain ⟨rfl, -, -, -, hc⟩ := ClassicalInvolution.card_of_reeTitsModel_twistedG2 hrt
      rw [hc, ordRee]
      simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
    · exact absurd hsz (by decide)
  case twistedF4 =>
    obtain ⟨-, -, -, rfl, -, -⟩ := hadm
    rcases h with ⟨hcl, -⟩ | ⟨-, hce, -⟩ | ⟨-, -, hrt⟩ | ⟨-, hsz, -⟩
    · exact absurd hcl (by decide)
    · exact absurd hce (by decide)
    · rw [NativePauliTransitiveCore.card_largeRee_exact hrt, ordTwistedF4]
      simp only [lieOrderNumerator, lieOrderDivisor, Nat.div_one]
    · exact absurd hsz (by decide)
  case Tits => exact (hTits rfl).elim

theorem dyadic_lie_order_formula {X : Type} [Group X] {t : StatedLieTag}
    {n p f : ℕ} (h : LieModel X t n p f) (hTits : t ≠ .Tits) :
    Finite X ∧ Nat.card X * lieOrderDivisor t n (p^f) = lieOrderNumerator t n (p^f) ∧
      (Nat.card X).factorization p = lieSylowExponent t n*f := by
  have hadm := h.admissible
  have hmul : Nat.card X * lieOrderDivisor t n (p ^ f) = lieOrderNumerator t n (p ^ f) := by
    rw [card_eq_lieOrder hadm h hTits, Nat.div_mul_cancel (lieOrderDivisor_dvd_numerator hadm)]
  have hnum : lieOrderNumerator t n (p ^ f) ≠ 0 := by
    rw [lieOrderNumerator_eq hadm]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hadm.1.ne_zero))
      (lieOrderCofactor_ne_zero hadm)
  have hX : Nat.card X ≠ 0 := fun h0 => hnum (by rw [← hmul, h0, zero_mul])
  refine ⟨Nat.finite_of_card_ne_zero hX, hmul, ?_⟩
  have hfac := congrArg (fun m => m.factorization p) hmul
  rwa [Nat.factorization_mul hX (lieOrderDivisor_ne_zero hadm), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_lieOrderDivisor hadm), add_zero,
    factorization_lieOrderNumerator hadm] at hfac

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore.DyadicLieOrders
