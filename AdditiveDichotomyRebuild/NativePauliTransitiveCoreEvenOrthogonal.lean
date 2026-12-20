import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinear
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalModelOuterTwoPart
import CFSG.Timmesfeld.Orders.Classical

/-! Exclusion of even-characteristic orthogonal simple socles of the
actual transitive prime-rank binary Pauli quotient. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativeParityPrimeCore
open CFSG CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
open CFSG.ComponentClassification.OuterAutomorphisms (Outer equivalence)
open CFSG.Timmesfeld CFSG.Timmesfeld.Bang CFSG.Timmesfeld.ClassicalOrders
open scoped BigOperators Pointwise

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def orthogonalOrder (split : Bool) (a f : ℕ) : ℕ :=
  (2^f)^(a*(a-1)) * (if split then (2^f)^a-1 else (2^f)^a+1) *
    ∏ i ∈ Finset.Icc 1 (a-1), ((2^f)^(2*i)-1)

private theorem two_pow_diff_squares (e : ℕ) :
    (2:ℕ)^(2*e)-1 = (2^e-1)*(2^e+1) := by
  rw [mul_comm 2 e,pow_mul]
  have h : 1 ≤ (2:ℕ)^e := Nat.one_le_two_pow
  have hs : 1 ≤ ((2:ℕ)^e)^2 := Nat.one_le_pow _ _ h
  zify [h,hs]
  ring

private theorem primitive_index_lt_prime_orthogonal {r e : ℕ} (he : 0 < e)
    (h : IsPrimitivePrimeDivisor r e) : e < r := by
  let : Fact r.Prime := ⟨h.prime⟩
  have hdiv := ZMod.orderOf_dvd_card_sub_one (Bang.two_ne_zero_zmod (h.ne_two he))
  rw [primitive_binary_order he h] at hdiv
  have := Nat.le_of_dvd (by have := h.prime.two_le; omega : 0 < r-1) hdiv
  omega

private theorem primitive_index_dvd {r e k : ℕ} (he : 0 < e)
    (h : IsPrimitivePrimeDivisor r e) (hd : r ∣ 2^k-1) : e ∣ k := by
  have horder := orderOf_dvd_of_pow_eq_one ((dvd_two_pow_sub_one_iff k).mp hd)
  rwa [primitive_binary_order he h] at horder

theorem primitive_dvd_orthogonal_order {r e a f : ℕ} {split : Bool}
    (he : 0 < e) (hr : IsPrimitivePrimeDivisor r e)
    (h : r ∣ orthogonalOrder split a f) :
    r ∣ (if split then 2^(f*a)-1 else 2^(f*a)+1) ∨
      ∃ i ∈ Finset.Icc 1 (a-1), e ∣ f*(2*i) := by
  unfold orthogonalOrder at h
  rcases hr.prime.dvd_mul.mp h with h | h
  · apply Or.inl
    rcases hr.prime.dvd_mul.mp h with h | h
    · exact False.elim ((hr.ne_two he) ((Nat.prime_dvd_prime_iff_eq
        hr.prime Nat.prime_two).mp (hr.prime.dvd_of_dvd_pow (hr.prime.dvd_of_dvd_pow h))))
    · simpa only [pow_mul] using h
  · obtain ⟨i,hi,hiDiv⟩ := (hr.prime.prime.dvd_finsetProd_iff _).mp h
    exact Or.inr ⟨i,hi,primitive_index_dvd he hr (by simpa only [pow_mul] using hiDiv)⟩

private theorem orthogonal_bound_rank_field {d a f : ℕ} (hd : 3 < d)
    (ha : 4 ≤ a) {split : Bool}
    (hSp : orthogonalOrder split a f ∣ Nat.card (StatedSp d (ZMod 2))) :
    f*(a-1) ≤ d := by
  by_contra! h
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*(f*(a-1))) (by omega) (by omega)
  have hlast : r ∣ (2^f)^(2*(a-1))-1 := by
    simpa only [← pow_mul, Nat.mul_left_comm f 2, Nat.mul_assoc] using hr.dvd
  have hmem : a-1 ∈ Finset.Icc 1 (a-1) := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have hprod := hlast.trans (Finset.dvd_prod_of_mem (fun i => (2^f)^(2*i)-1) hmem)
  have hcard : r ∣ orthogonalOrder split a f := dvd_mul_of_dvd_right hprod _
  have hb := primitive_even_index_le (by omega) hr (hcard.trans hSp)
  omega

private theorem no_orthogonal_order_above_rank {d a : ℕ} {split : Bool} (hd : 0 < d)
    (ha : a = d+1) (h : orthogonalOrder split a 1 ∣ Nat.card (StatedSp d (ZMod 2))) :
    False := by
  have htwo : 2^(a*(a-1)) ∣ orthogonalOrder split a 1 := by
    unfold orthogonalOrder
    rw [pow_one]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hpart := ordProj_two_le_of_dvd Nat.card_pos.ne' (htwo.trans h)
  rw [ordProj_two_two_pow,symplectic_two_part] at hpart
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hpart
  rw [ha, Nat.add_sub_cancel, Nat.add_mul, one_mul, ← pow_two] at hexp
  omega

private theorem odd_primitive_absent_from_minus {r d : ℕ}
    (hd : d.Prime) (hd2 : 2 < d) (hr : IsPrimitivePrimeDivisor r d) :
    ¬ r ∣ orthogonalOrder false d 1 := by
  intro h
  rcases primitive_dvd_orthogonal_order hd.pos hr h with hplus | ⟨i,hi,hdiv⟩
  · simp only [Bool.false_eq_true, ite_false, one_mul] at hplus
    have hsub := Nat.dvd_sub hplus hr.dvd
    have htwo : 2^d+1-(2^d-1) = 2 := by
      have : 1 ≤ (2:ℕ)^d := Nat.one_le_two_pow
      omega
    rw [htwo] at hsub
    exact hr.ne_two hd.pos ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp hsub)
  · have hiBounds := Finset.mem_Icc.mp hi
    rw [one_mul] at hdiv
    rcases hd.dvd_mul.mp hdiv with h2 | hi
    · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hd2) h2
    · exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < i) (by omega : i < d)) hi

private theorem no_orthogonal_of_binary_prime_divisors {N : Type} [Group N] [Finite N]
    {d a f : ℕ} {split : Bool} (hp : d.Prime) (hd : 3 < d) (ha : 4 ≤ a) (hf : 1 ≤ f)
    (hN : Nat.card N = orthogonalOrder split a f)
    (hOuter : Nat.card (Outer N) ≤ (if split then 6 else 2)*f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut : 2^(2*d)-1 ∣ Nat.card (MulAut N)) : False := by
  rw [hN] at hSp
  have hfa := orthogonal_bound_rank_field hd ha hSp
  have h3 := Nat.mul_le_mul_left f (show 3 ≤ a-1 by omega)
  have hfd : f < d := by omega
  have hfac : f*a < 2*d := by
    have he : f*(a-1)+f = f*a := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    omega
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  have hrgt := primitive_index_lt_prime_orthogonal (by omega) hr
  have hOuter6 : Nat.card (Outer N) ≤ 6*f := by cases split <;> simp at hOuter <;> omega
  have hNr := outer_prime_in_group hr.prime (Nat.not_dvd_of_pos_of_lt Nat.card_pos (by omega))
    (hr.dvd.trans hAut)
  rw [hN] at hNr
  rcases primitive_dvd_orthogonal_order (by omega) hr hNr with hlast | ⟨i,hi,hdiv⟩
  · cases split with
    | true =>
      simp only [ite_true] at hlast
      have h := primitive_index_dvd (by omega) hr hlast
      exact (not_lt_of_ge (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) h)) hfac
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hlast
      have h := primitive_index_dvd (by omega) hr
        (show r ∣ 2^(2*(f*a))-1 by rw [two_pow_diff_squares]; exact dvd_mul_of_dvd_right hlast _)
      have hda := (Nat.mul_dvd_mul_iff_left (by decide : 0 < (2:ℕ))).mp h
      have hda := (hp.dvd_mul.mp hda).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) hfd)
      have had := Nat.le_of_dvd (by omega : 0 < a) hda
      have hf1 : f = 1 := by
        by_contra hf1
        have h := Nat.mul_le_mul (show 2 ≤ f by omega) had
        omega
      subst f
      rw [one_mul] at hfac
      obtain ⟨j,hj⟩ := hda
      have hj1 : j = 1 := by nlinarith
      have hdEq : a = d := by simpa [hj1] using hj
      subst a
      obtain ⟨s,hs⟩ := exists_isPrimitivePrimeDivisor (k := d) (by omega) (by
        intro hd6
        rw [hd6] at hp
        exact (by decide : ¬ (6:ℕ).Prime) hp)
      have hsLarge := primitive_index_lt_prime_orthogonal hp.pos hs
      have hOut : Nat.card (Outer N) ≤ 2 := by simpa using hOuter
      have hpow : 2^d-1 ∣ 2^(2*d)-1 := by rw [two_pow_diff_squares]; exact dvd_mul_right _ _
      have hNs := outer_prime_in_group hs.prime
        (Nat.not_dvd_of_pos_of_lt Nat.card_pos (by omega))
        (hs.dvd.trans (hpow.trans hAut))
      rw [hN] at hNs
      exact odd_primitive_absent_from_minus hp (by omega) hs hNs
  · have hfi : d ∣ f*i := (Nat.mul_dvd_mul_iff_left (by decide : 0 < (2:ℕ))).mp (by
      simpa only [Nat.mul_left_comm f 2 i, Nat.mul_assoc] using hdiv)
    obtain ⟨hil,hiu⟩ := Finset.mem_Icc.mp hi
    have hdi := (hp.dvd_mul.mp hfi).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) hfd)
    have had := (Nat.le_of_dvd (by omega : 0 < i) hdi).trans hiu
    have hf1 : f = 1 := by
      by_contra hf1
      have h := Nat.mul_le_mul (show 2 ≤ f by omega) had
      omega
    subst f
    rw [one_mul] at hfa
    exact no_orthogonal_order_above_rank hp.pos (by omega) hSp

section Outer

open CFSG.LieType.Universal.Spin CFSG.ClassicalGroups.Orthogonal
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinearFiltration
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ComponentClassification.CatalogueBOrthogonalPointPlusFamilyOrbit
  (orthogonal_geometry_plus_point_family_orbit)

private theorem even_orthogonal_outer_control {K : Type} [Field K] [Finite K]
    {f m : ℕ} (hf : 1 ≤ f) (hK : Nat.card K = 2^f)
    (Q : QuadraticForm K (Fin m → K)) (hQ : Q ≠ 0)
    (hAb : Nat.card (Abelianization (matrixIsometries Q)) ≤ 2)
    (hidx : (matrixProjectiveImage Q).index ≤ 3) :
    Nat.card (Outer (matrixProjectiveDerived Q)) ≤ 2 * f * (matrixProjectiveImage Q).index ∧
      (∀ r : ℕ, r.Prime → 3 < r → r ∣ Nat.card (Outer (matrixProjectiveDerived Q)) → r ∣ f) := by
  have ha := relIndex_inner_dvd Q
  have hsq : (powMonoidHom 2 : Kˣ →* Kˣ).range.index = 1 := by
    rw [IsCyclic.index_powMonoidHom_range, Nat.card_units, hK]
    apply Nat.coprime_two_right.mpr
    simpa using odd_two_pow_pow_sub_one hf (n := 1) le_rfl
  have hb := relIndex_isometryRange_dvd Q (exists_nonzero_value Q hQ)
  rw [hsq, Nat.dvd_one] at hb
  have hc := (relIndex_linearRange_dvd Q).trans ((Subgroup.card_subgroup_dvd_card
    (fieldProjection Q).range).trans (card_ringAut_and_isCyclic Nat.prime_two K hK).1.dvd)
  have hAbPos : 0 < Nat.card (Abelianization (matrixIsometries Q)) := Nat.card_pos
  have hab := (Nat.le_of_dvd hAbPos ha).trans hAb
  have hOpos : Nat.card (Outer (matrixProjectiveDerived Q)) ≠ 0 := Nat.card_pos.ne'
  rw [card_outer_eq, hb, mul_one] at hOpos ⊢
  rw [mul_ne_zero_iff,mul_ne_zero_iff] at hOpos
  refine ⟨Nat.mul_le_mul_right _ (Nat.mul_le_mul hab (Nat.le_of_dvd (by omega) hc)),
    fun r hr hr3 hdvd => ?_⟩
  rcases hr.dvd_mul.mp hdvd with hdvd | hdvd
  · rcases hr.dvd_mul.mp hdvd with hdvd | hdvd
    · have h := (Nat.le_of_dvd (Nat.pos_of_ne_zero hOpos.1.1) hdvd).trans hab
      omega
    · exact hdvd.trans hc
  · have h := (Nat.le_of_dvd (Nat.pos_of_ne_zero hOpos.2) hdvd).trans hidx
    omega

theorem even_orthogonal_plus_outer_control {N : Type} [Group N] {a f : ℕ}
    (h : StatedClassicalModel N .POmegaPlus a 2 f) :
    Nat.card (Outer N) ≤ 6*f ∧
      (∀ r : ℕ, r.Prime → 3 < r → r ∣ Nat.card (Outer N) → r ∣ f) := by
  have h0 := h
  obtain ⟨⟨-,hf,ha⟩,K,_,_,hK,⟨e⟩⟩ := h0
  have hab := orthogonal_model_isometry_abelianization_order_bound N .POmegaPlus
    (.inr (.inl rfl)) a 2 f h K hK (quadPlus a K) (coe_quadPlus a K) e
  set Q := coordinateQuadPlus a K with hQ
  have hQne : Q ≠ 0 := (coordinate_model_intrinsic_plus h K hK e).1
  have hAb : Nat.card (Abelianization (matrixIsometries Q)) ≤ 2 := by
    rw [hQ, coordinateQuadPlus, card_abelianization_matrixIsometries_reindex]
    exact hab.2.2 rfl
  have hE := ((orthogonal_geometry_model_stabilizer_preserving_image N .POmegaPlus
    (.inr (.inl rfl)) a 2 f h) K hK e).1
  have horbit := orthogonal_geometry_plus_point_family_orbit h hK e
  have hidx : (matrixProjectiveImage Q).index ≤ 3 := by
    rcases (show a = 4 ∨ 5 ≤ a by omega) with h4 | h5
    · have hst : (projectivePointFamilyAut Q).index =
          (MulAction.orbit (MulAut (matrixProjectiveDerived Q)) (projectivePointFamily Q)).ncard :=
        MulAction.index_stabilizer _ _
      rw [hQ, ← hE, ← hQ, hst]
      exact (horbit.2.2.2.2.2 h4).2
    · rw [hQ, ← hE, horbit.2.2.2.2.1 h5, Subgroup.index_top]
      decide
  rw [Nat.card_congr (equivalence (coordinatePlusWitnessEquiv K e)).toEquiv]
  obtain ⟨hle,hprime⟩ := even_orthogonal_outer_control hf hK Q hQne hAb hidx
  refine ⟨?_,hprime⟩
  calc
    _ ≤ 2*f*(matrixProjectiveImage Q).index := hle
    _ ≤ 2*f*3 := Nat.mul_le_mul_left _ hidx
    _ = 6*f := by ring

theorem even_orthogonal_minus_outer_control {N : Type} [Group N] {a f : ℕ}
    (h : StatedClassicalModel N .POmegaMinus a 2 f) :
    Nat.card (Outer N) ≤ 2*f ∧
      (∀ r : ℕ, r.Prime → 3 < r → r ∣ Nat.card (Outer N) → r ∣ f) := by
  have h0 := h
  obtain ⟨⟨-,hf,ha⟩,K,_,_,hK,b,c,hirr,⟨e⟩⟩ := h0
  have ha1 : 1 ≤ a := by omega
  have hab := orthogonal_model_isometry_abelianization_order_bound N .POmegaMinus
    (.inr (.inr rfl)) a 2 f h K hK b c hirr (quadMinus a K b c) (coe_quadMinus a K b c) e
  set Q := coordinateQuadMinus a K ha1 b c with hQ
  have hQne : Q ≠ 0 := (coordinate_model_intrinsic_minus h K hK b c hirr e).1
  have hAb : Nat.card (Abelianization (matrixIsometries Q)) ≤ 2 := by
    rw [hQ, coordinateQuadMinus, card_abelianization_matrixIsometries_reindex]
    exact hab.2.2 rfl
  have hE : matrixProjectiveImage Q = ⊤ := by
    rw [hQ, ← ((orthogonal_geometry_model_stabilizer_preserving_image N .POmegaMinus
      (.inr (.inr rfl)) a 2 f h) ha1 K hK b c hirr e).1]
    exact ((OrthogonalTail.orthogonal_geometry_tail_model_point_family_invariant N .POmegaMinus
      (.inr rfl) a 2 f h) ha1 K hK b c hirr).2
  rw [Nat.card_congr (equivalence (coordinateMinusWitnessEquiv K ha1 b c e)).toEquiv]
  have hidx : (matrixProjectiveImage Q).index ≤ 3 := by rw [hE,Subgroup.index_top]; decide
  have hb := even_orthogonal_outer_control hf hK Q hQne hAb hidx
  rwa [hE,Subgroup.index_top,mul_one] at hb

/-- Over the binary field the nonsplit even orthogonal model has outer order at most two. -/
theorem binary_minus_outer_order_le_two {N : Type} [Group N] {a : ℕ}
    (h : StatedClassicalModel N .POmegaMinus a 2 1) : Nat.card (Outer N) ≤ 2 := by
  simpa only [mul_one] using (even_orthogonal_minus_outer_control h).1

end Outer


/-- The order of a projective even-field orthogonal model, with the same
Boolean sign convention as the quadratic label action. -/
theorem card_even_projective_orthogonal_of_model {N : Type} [Group N]
    {a f : ℕ} {split : Bool}
    (h : StatedClassicalModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    Nat.card N = orthogonalOrder split a f := by
  cases split
  · obtain ⟨-,hf,ha⟩ := h.1
    change 4 ≤ a at ha
    have hc := (Timmesfeld.card_statedClassicalModel_two h).2.2.2.2 rfl
    rw [Open.ordTwistedD, gcd_four_eq_one (odd_two_pow_pow_add_one hf (by omega)), Nat.div_one] at hc
    exact hc
  · obtain ⟨-,hf,ha⟩ := h.1
    change 4 ≤ a at ha
    have hc := (Timmesfeld.card_statedClassicalModel_two h).2.2.2.1 rfl
    rw [Open.ordD, gcd_four_eq_one (odd_two_pow_pow_sub_one hf (by omega)), Nat.div_one] at hc
    exact hc

private theorem odd_prime_period_lower_bound {d r e : ℕ}
    (hd : d.Prime) (hd3 : 3 < d) (he : 0 < e) (hde : d ∣ e)
    (hr : IsPrimitivePrimeDivisor r e) : 2*d < r := by
  let : Fact r.Prime := ⟨hr.prime⟩
  have hr2 := hr.ne_two he
  have hdiv := ZMod.orderOf_dvd_card_sub_one (Bang.two_ne_zero_zmod hr2)
  rw [primitive_binary_order he hr] at hdiv
  obtain ⟨j,hj⟩ := hde.trans hdiv
  have hj0 : j ≠ 0 := by
    intro h
    subst j
    simp at hj
    have := hr.prime.two_le
    omega
  have hj1 : j ≠ 1 := by
    intro h
    subst j
    simp at hj
    obtain ⟨a,ha⟩ := hd.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := hr.prime.odd_of_ne_two hr2
    omega
  have hlow := Nat.mul_le_mul_left d (show 2 ≤ j by omega)
  omega

/-- A single primitive prime from a nonsingular quadratic orbit fixes
the field size, rank and sign of an even orthogonal socle model. -/
theorem even_orthogonal_parameters_of_rank_three_orbit {N : Type} [Group N] [Finite N]
    {d a f : ℕ} {split ε : Bool} (hp : d.Prime) (hd : 3 < d)
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut : (if ε then 2^d-1 else 2^d+1) ∣ Nat.card (MulAut N)) :
    a = d ∧ f = 1 ∧ split = ε := by
  have ⟨hf,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by
    cases split <;> exact hmodel.admissible.2
  have hstd := hmodel.statedClassicalModel_of_ne_zero (by omega)
  have hN := card_even_projective_orthogonal_of_model hstd
  have hOuter : Nat.card (Outer N) ≤ 6*f := by
    cases split
    · exact (even_orthogonal_minus_outer_control hstd).1.trans (by omega)
    · exact (even_orthogonal_plus_outer_control hstd).1
  rw [hN] at hSp
  have hfa := orthogonal_bound_rank_field hd ha hSp
  have h3 := Nat.mul_le_mul_left f (show 3 ≤ a-1 by omega)
  have hfd : f < d := by omega
  have hfac : f*a < 2*d := by
    have he : f*(a-1)+f = f*a := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    omega
  let e := if ε then d else 2*d
  have he : 0 < e := by cases ε <;> simp [e] <;> omega
  have hde : d ∣ e := by cases ε <;> simp [e,dvd_mul_left]
  have he6 : e ≠ 6 := by
    cases ε
    · simpa only [e,Bool.false_eq_true,ite_false] using (show 2*d ≠ 6 by omega)
    · intro h
      have hd6 : d = 6 := h
      rw [hd6] at hp
      exact (by decide : ¬ (6:ℕ).Prime) hp
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := e) (by cases ε <;> simp [e] <;> omega) he6
  have hrAut : r ∣ Nat.card (MulAut N) := by
    apply dvd_trans _ hAut
    cases ε
    · change IsPrimitivePrimeDivisor r (2*d) at hr
      exact (hr.dvd_add_one_iff (by omega) d).mpr
        ⟨dvd_refl _,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    · exact hr.dvd
  have hrLarge := odd_prime_period_lower_bound hp hd he hde hr
  have hrN := outer_prime_in_group hr.prime (Nat.not_dvd_of_pos_of_lt Nat.card_pos (by omega)) hrAut
  rw [hN] at hrN
  rcases primitive_dvd_orthogonal_order he hr hrN with hlast | ⟨i,hi,hdiv⟩
  · have hdfa : d ∣ f*a := by
      cases split
      · simp only [Bool.false_eq_true,ite_false] at hlast
        have h2 := hde.trans ((hr.dvd_add_one_iff he (f*a)).mp hlast).1
        exact (hp.dvd_mul.mp h2).resolve_left
          (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
      · exact hde.trans (primitive_index_dvd he hr (by simpa using hlast))
    have hda := (hp.dvd_mul.mp hdfa).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) hfd)
    have had := Nat.le_of_dvd (by omega : 0 < a) hda
    have hf1 : f = 1 := by
      by_contra hf1
      have h := Nat.mul_le_mul (show 2 ≤ f by omega) had
      omega
    subst f
    rw [one_mul] at hfac hlast
    obtain ⟨j,hj⟩ := hda
    have hj1 : j = 1 := by nlinarith
    rw [hj1,mul_one] at hj
    subst a
    refine ⟨rfl,rfl,?_⟩
    cases ε <;> cases split
    · rfl
    · have hh : 2*d ∣ d := (hr.dvd_sub_one_iff he d).mp hlast
      have := Nat.le_of_dvd hp.pos hh
      omega
    · exact ((hr.dvd_add_one_iff he d).mp hlast).2 (dvd_refl d) |>.elim
    · rfl
  · have hdi₂ := hde.trans hdiv
    have hdi₂ : d ∣ 2*(f*i) := by
      simpa only [Nat.mul_left_comm f 2 i, Nat.mul_assoc] using hdi₂
    have hfi := (hp.dvd_mul.mp hdi₂).resolve_left
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
    obtain ⟨hil,hiu⟩ := Finset.mem_Icc.mp hi
    have hdi := (hp.dvd_mul.mp hfi).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) hfd)
    have had := (Nat.le_of_dvd (by omega : 0 < i) hdi).trans hiu
    have hf1 : f = 1 := by
      by_contra hf1
      have h := Nat.mul_le_mul (show 2 ≤ f by omega) had
      omega
    subst f
    rw [one_mul] at hfa
    exact (no_orthogonal_order_above_rank hp.pos (by omega) hSp).elim


private theorem large_primitive_dvd_orthogonal_order {N : Type} [Group N] [Finite N]
    {a f k r : ℕ} {split : Bool} (hk : 3 ≤ k) (hfpos : 0 < f) (hf : f < k)
    (hstd : StatedClassicalModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hr : IsPrimitivePrimeDivisor r k) (hAut : r ∣ Nat.card (MulAut N)) :
    r ∣ orthogonalOrder split a f := by
  have hOuter : ∀ r : ℕ, r.Prime → 3 < r → r ∣ Nat.card (Outer N) → r ∣ f := by
    cases split
    · exact (even_orthogonal_minus_outer_control hstd).2
    · exact (even_orthogonal_plus_outer_control hstd).2
  have hrl := primitive_index_lt_prime_orthogonal (by omega) hr
  rw [← card_even_projective_orthogonal_of_model hstd]
  refine outer_prime_in_group hr.prime (fun h => ?_) hAut
  exact (Nat.not_dvd_of_pos_of_lt hfpos (by omega)) (hOuter r hr.prime (by omega) h)

/-- A primitive prime of period at least the preceding rank is too large
for the outer factor of an even orthogonal model inside the binary ambient group. -/
theorem rank_three_orthogonal_primitive_dvd_card {N : Type} [Group N] [Finite N]
    {a f d p r : ℕ} {split : Bool} (hd : 16 ≤ d)
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2))) (hp : d-1 ≤ p)
    (hr : IsPrimitivePrimeDivisor r p) (hAut : r ∣ Nat.card (MulAut N)) : r ∣ Nat.card N := by
  have ⟨hf,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact hmodel.admissible.2
  have hstd := hmodel.statedClassicalModel_of_ne_zero (by omega)
  have hCard := card_even_projective_orthogonal_of_model hstd
  rw [hCard] at hSp ⊢
  have hfa := orthogonal_bound_rank_field (by omega) ha hSp
  have h3 := Nat.mul_le_mul_left f (show 3 ≤ a-1 by omega)
  exact large_primitive_dvd_orthogonal_order (by omega) (by omega) (by omega) hstd hr hAut

/-- The primitive primes from both split levels reduce an even orthogonal
model at power-of-two rank to the binary field and two adjacent ranks. -/
theorem even_orthogonal_dyadic_parameters_of_split_primitives {N : Type} [Group N] [Finite N]
    {a f d e : ℕ} {split : Bool} (hd : d = 2^(e+1)) (hd16 : 16 ≤ d)
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut₀ : ∀ r, IsPrimitivePrimeDivisor r d → r ∣ Nat.card (MulAut N))
    (hAut₁ : ∀ r, IsPrimitivePrimeDivisor r (2*(d-1)) → r ∣ Nat.card (MulAut N)) :
    f = 1 ∧ (a = d ∨ a = d-1 ∧ split = false) := by
  have ⟨hf,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact hmodel.admissible.2
  have hstd := hmodel.statedClassicalModel_of_ne_zero (by omega)
  have hN := card_even_projective_orthogonal_of_model hstd
  rw [hN] at hSp
  have hfa := orthogonal_bound_rank_field (by omega) ha hSp
  have h3 := Nat.mul_le_mul_left f (show 3 ≤ a-1 by omega)
  have hfBound : f < d-1 := by omega
  have hfac : f*a ≤ d+f := by
    have he : f*(a-1)+f = f*a := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ a)]
    omega
  have exactRank {i : ℕ} (h0 : 0 < i) (h1 : i < 2*(d-1)) (hDiv : d-1 ∣ i) : i = d-1 := by
    obtain ⟨j,hj⟩ := hDiv
    have hj0 : 0 < j := by
      by_contra! he
      have hz : j = 0 := by omega
      simp [hz] at hj
      omega
    have hj1 : j = 1 := by
      by_contra he
      have hle := Nat.mul_le_mul_left (d-1) (show 2 ≤ j by omega)
      rw [Nat.mul_two,← hj] at hle
      omega
    simpa only [hj1,mul_one] using hj
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*(d-1)) (by omega) (by omega)
  have hrN := large_primitive_dvd_orthogonal_order (by omega) (by omega) (by omega)
    hstd hr (hAut₁ r hr)
  have hRank : (f*a = d-1 ∧ split = false) ∨
      ∃ i ∈ Finset.Icc 1 (a-1), f*i = d-1 := by
    rcases primitive_dvd_orthogonal_order (by omega) hr hrN with hLast | ⟨i,hi,hiD⟩
    · cases split
      · have h := ((hr.dvd_add_one_iff (by omega) (f*a)).mp hLast).1
        exact Or.inl ⟨exactRank (Nat.mul_pos (by omega) (by omega)) (by omega)
          ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h),rfl⟩
      · have h := primitive_index_dvd (by omega) hr (show r ∣ 2^(f*a)-1 from hLast)
        have hle := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < f) (by omega : 0 < a)) h
        omega
    · obtain ⟨hil,hiu⟩ := Finset.mem_Icc.mp hi
      have hiD' : 2*(d-1) ∣ 2*(f*i) := by
        simpa only [Nat.mul_assoc,Nat.mul_left_comm f 2 i] using hiD
      have hle := (Nat.mul_le_mul_left f hiu).trans hfa
      exact Or.inr ⟨i,hi,exactRank (Nat.mul_pos (by omega) (by omega)) (by omega)
        ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hiD')⟩
  have hfD : f ∣ d-1 := by
    rcases hRank with ⟨h,_⟩ | ⟨i,_,h⟩
    · exact ⟨a,h.symm⟩
    · exact ⟨i,h.symm⟩
  have hdform : d = 2*2^e := hd.trans (pow_succ' _ _)
  have hdEven : Even d := ⟨2^e,by omega⟩
  have hdo := Nat.Even.sub_odd (by omega : 1 ≤ d) hdEven odd_one
  obtain ⟨t,ht⟩ := hfD
  have hfo : Odd f := (Nat.odd_mul.mp (show Odd (f*t) by rwa [← ht])).1
  have hHalf {t : ℕ} (h : d ∣ 2*t) : 2^e ∣ t :=
    (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (hdform ▸ h)
  obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := d) (by omega) (by omega)
  have hqN := large_primitive_dvd_orthogonal_order (by omega) (by omega) (by omega)
    hstd hq (hAut₀ q hq)
  obtain ⟨i,hi0,hia,hiHalf⟩ : ∃ i : ℕ, 0 < i ∧ i ≤ a ∧ 2^e ∣ f*i := by
    rcases primitive_dvd_orthogonal_order (by omega) hq hqN with hlast | ⟨i,hi,hdiv⟩
    · refine ⟨a,by omega,le_rfl,?_⟩
      cases split
      · exact hHalf ((hq.dvd_add_one_iff (by omega) (f*a)).mp hlast).1
      · have h := primitive_index_dvd (by omega) hq (show q ∣ 2^(f*a)-1 from hlast)
        exact (show 2^e ∣ d by rw [hdform]; exact dvd_mul_left _ _).trans h
    · obtain ⟨hil,hiu⟩ := Finset.mem_Icc.mp hi
      exact ⟨i,by omega,by omega,hHalf (by
        simpa only [Nat.mul_assoc,Nat.mul_left_comm f 2 i] using hdiv)⟩
  have hco := (Nat.coprime_two_left.mpr hfo).pow_left e
  have hiLarge := Nat.le_of_dvd hi0 (hco.dvd_of_dvd_mul_left hiHalf)
  have hf1 : f = 1 := by
    by_contra hf1
    obtain ⟨u,hu⟩ := hfo
    have h1 := Nat.mul_le_mul (show 3 ≤ f by omega) hiLarge
    have h2 := Nat.mul_le_mul_left f hia
    omega
  subst f
  refine ⟨rfl,?_⟩
  rcases hRank with h | ⟨i,hi,h⟩
  · exact Or.inr ⟨by simpa only [one_mul] using h.1,h.2⟩
  · obtain ⟨_,hia⟩ := Finset.mem_Icc.mp hi
    rw [one_mul] at h hfa
    by_cases hEq : a = d
    · exact Or.inl hEq
    · exact (no_orthogonal_order_above_rank (by omega) (by omega) hSp).elim

/-- The two full split-type orbit factors imply the primitive-prime hypotheses. -/
theorem even_orthogonal_dyadic_parameters_of_split_orbits {N : Type} [Group N] [Finite N]
    {a f d e : ℕ} {split : Bool} (hd : d = 2^(e+1)) (hd16 : 16 ≤ d)
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut₀ : 2^d-1 ∣ Nat.card (MulAut N))
    (hAut₁ : 2^(d-1)+1 ∣ Nat.card (MulAut N)) :
    f = 1 ∧ (a = d ∨ a = d-1 ∧ split = false) := by
  refine even_orthogonal_dyadic_parameters_of_split_primitives hd hd16 hmodel hSp
    (fun _ hr => hr.dvd.trans hAut₀) (fun _ hr => ?_)
  exact ((hr.dvd_add_one_iff (by omega) _).mpr
    ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩).trans hAut₁

/-- At even rank, the orbit periods of a nonsplit binary form determine the
nonsplit orthogonal candidate over the binary field at the full rank. -/
theorem even_orthogonal_parameters_of_nonsplit_even_rank_primitives
    {N : Type} [Group N] [Finite N] {a f d : ℕ} {split : Bool}
    (hd16 : 16 ≤ d) (hdEven : Even d)
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut₀ : ∀ r, IsPrimitivePrimeDivisor r (2*d) → r ∣ Nat.card (MulAut N))
    (hAut₁ : ∀ r, IsPrimitivePrimeDivisor r (d-1) → r ∣ Nat.card (MulAut N)) :
    a = d ∧ f = 1 ∧ split = false := by
  have ⟨hf,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact hmodel.admissible.2
  have hstd := hmodel.statedClassicalModel_of_ne_zero (by omega)
  rw [card_even_projective_orthogonal_of_model hstd] at hSp
  have hfa := orthogonal_bound_rank_field (by omega) ha hSp
  have h3 := Nat.mul_le_mul_left f (show 3 ≤ a-1 by omega)
  have hfBound : f < d-1 := by omega
  have hfac : f*a < 2*d := by
    have he : f*(a-1)+f = f*a := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    omega
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  have hrN := large_primitive_dvd_orthogonal_order (by omega) (by omega) (by omega)
    hstd hr (hAut₀ r hr)
  have hRank : (f*a = d ∧ split = false) ∨ f*(a-1) = d := by
    rcases primitive_dvd_orthogonal_order (by omega) hr hrN with hLast | ⟨i,hi,hiD⟩
    · cases split
      · have hp := (hr.dvd_add_one_iff (by omega) (f*a)).mp hLast
        have hdvd := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hp.1
        obtain ⟨j,hj⟩ := hdvd
        have he : j = 1 := by
          have hpos := Nat.mul_pos (by omega : 0 < f) (by omega : 0 < a)
          nlinarith
        exact Or.inl ⟨by simpa only [he,mul_one] using hj,rfl⟩
      · have hdvd := primitive_index_dvd (by omega) hr (show r ∣ 2^(f*a)-1 from hLast)
        have := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < f) (by omega : 0 < a)) hdvd
        omega
    · obtain ⟨hi0,hiA⟩ := Finset.mem_Icc.mp hi
      have hid : d ∣ f*i := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
        (by simpa only [Nat.mul_assoc,Nat.mul_left_comm f 2 i] using hiD)
      have hlow := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < f) (by omega : 0 < i)) hid
      exact Or.inr (by have := Nat.mul_le_mul_left f hiA; omega)
  have hfD : f ∣ d := by
    rcases hRank with ⟨h,_⟩ | h
    · exact ⟨a,h.symm⟩
    · exact ⟨a-1,h.symm⟩
  have hDf : Nat.Coprime (d-1) f := by
    have hD : Nat.Coprime (d-1) d := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ d)] using
        Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (d-1))
    exact hD.coprime_dvd_right hfD
  have hdOdd := Nat.Even.sub_odd (by omega : 1 ≤ d) hdEven odd_one
  have cancel_two {t : ℕ} (h : d-1 ∣ 2*t) : d-1 ∣ t :=
    (Nat.coprime_two_left.mpr hdOdd).symm.dvd_of_dvd_mul_left h
  obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := d-1) (by omega) (by omega)
  have hqN := large_primitive_dvd_orthogonal_order (by omega) (by omega) (by omega)
    hstd hq (hAut₁ q hq)
  obtain ⟨i,hi0,hiA,hiD⟩ : ∃ i, 0 < i ∧ i ≤ a ∧ d-1 ∣ f*i := by
    rcases primitive_dvd_orthogonal_order (by omega) hq hqN with hLast | ⟨i,hi,hiD⟩
    · refine ⟨a,by omega,le_rfl,?_⟩
      cases split
      · exact cancel_two ((hq.dvd_add_one_iff (by omega) _).mp hLast).1
      · exact primitive_index_dvd (by omega) hq (show q ∣ 2^(f*a)-1 from hLast)
    · have hiBounds := Finset.mem_Icc.mp hi
      exact ⟨i,by omega,by omega,cancel_two (by
        simpa only [Nat.mul_assoc,Nat.mul_left_comm f 2 i] using hiD)⟩
  have haLow := (Nat.le_of_dvd hi0 (hDf.dvd_of_dvd_mul_left hiD)).trans hiA
  have hf1 : f = 1 := by
    by_contra h
    have hlow := Nat.mul_le_mul (show 2 ≤ f by omega) (show d-2 ≤ a-1 by omega)
    omega
  subst f
  rcases hRank with ⟨h,hs⟩ | h
  · exact ⟨by simpa only [one_mul] using h,rfl,hs⟩
  · exact (no_orthogonal_order_above_rank (by omega) (by omega) hSp).elim


/-- At the full ambient rank, a nonsplit binary orthogonal group has a
primitive order factor absent even from the full split orthogonal group. -/
theorem nonsplit_binary_orthogonal_order_not_dvd_split {d : ℕ} (hd : 4 ≤ d) :
    ¬ orthogonalOrder false d 1 ∣ orthogonalOrder true d 1 * 2 := by
  intro h
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  have hrplus := (hr.dvd_add_one_iff (by omega) d).mpr
    ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  have hrMinus : r ∣ orthogonalOrder false d 1 := by
    unfold orthogonalOrder
    simp only [Bool.false_eq_true,ite_false,pow_one]
    exact (dvd_mul_of_dvd_right hrplus _).trans (dvd_mul_right _ _)
  have hrSplit := (hr.prime.dvd_mul.mp (hrMinus.trans h)).resolve_right fun h =>
    hr.ne_two (by omega) ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp h)
  rcases primitive_dvd_orthogonal_order (by omega) hr hrSplit with hlast | ⟨i,hi,hiD⟩
  · have hd' := primitive_index_dvd (by omega) hr (show r ∣ 2^d-1 by simpa using hlast)
    have := Nat.le_of_dvd (by omega : 0 < d) hd'
    omega
  · obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    rw [one_mul] at hiD
    have := Nat.le_of_dvd (by omega : 0 < 2*i) hiD
    omega

/-- The exact automorphism and symplectic order divisors exclude both
even-characteristic orthogonal socle types. -/
theorem no_even_orthogonal_of_prime_binary_divisors {N : Type} [Group N] [Finite N]
    {d a f : ℕ} (hp : d.Prime) (hd : 3 < d)
    (hmodel : LieModel N .POmegaPlus a 2 f ∨ LieModel N .POmegaMinus a 2 f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut : 2^(2*d)-1 ∣ Nat.card (MulAut N)) : False := by
  rcases hmodel with h | h
  · obtain ⟨-,hf,ha⟩ := h.admissible
    have hs := h.statedClassicalModel_of_ne_zero (by omega)
    have hc := (Timmesfeld.card_statedClassicalModel_two hs).2.2.2.1 rfl
    rw [Open.ordD, gcd_four_eq_one (odd_two_pow_pow_sub_one hf (by omega)), Nat.div_one] at hc
    exact no_orthogonal_of_binary_prime_divisors (split := true) hp hd ha hf hc
      (even_orthogonal_plus_outer_control hs).1 hSp hAut
  · obtain ⟨-,hf,ha⟩ := h.admissible
    have hs := h.statedClassicalModel_of_ne_zero (by omega)
    have hc := (Timmesfeld.card_statedClassicalModel_two hs).2.2.2.2 rfl
    rw [Open.ordTwistedD, gcd_four_eq_one (odd_two_pow_pow_add_one hf (by omega)), Nat.div_one] at hc
    exact no_orthogonal_of_binary_prime_divisors (split := false) hp hd ha hf hc
      (even_orthogonal_minus_outer_control hs).1 hSp hAut

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- The exclusion applies to the actual simple normal subgroup of the
linear action of the original faithful finite fourth-moment-two sector. -/
theorem actualPauli_prime_simple_socle_not_even_orthogonal
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ a f : ℕ, ¬ (LieModel N .POmegaPlus a 2 f ∨ LieModel N .POmegaMinus a 2 f) := by
  intro U
  obtain ⟨N,hNorm,hS,hNotComm,_,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  exact ⟨N,hNorm,hS,hNotComm,fun _ _ hmodel =>
    no_even_orthogonal_of_prime_binary_divisors hp hd hmodel
      (card_actualPauli_subgroup_dvd_statedSp s L hN N) hAut⟩

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
