import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinear
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddValuation
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicOuterOrderFormulas
import CFSG.LocalAnalysis.ComponentClassification.CatLeafLieOrder
import CFSG.LocalAnalysis.ComponentInitial.UnitaryModelOuterTwoPart
import CFSG.LocalAnalysis.ComponentInitial.SymplecticModelOuterTwoPart
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalModelOuterTwoPart

/-! Intrinsic Lie factors inherit the binary symplectic order divisor.
Their exact defining valuations and Axiom outer orders control its
large primitive primes. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module CFSG CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open NativePauliTransitiveCore CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinearFiltration
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ComponentClassification.CatalogueBOrthogonalPointPlusFamilyOrbit
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin Matrix
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.CatLeaf DyadicLieOrders
open scoped BigOperators Pointwise

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem lie_defining_power_dvd {S : Type} [Group S] {t : StatedLieTag} {n p f : ℕ}
    (m : LieModel S t n p f) (ht : t ≠ .Tits) :
    p^(lieSylowExponent t n*f) ∣ Nat.card S := by
  obtain ⟨hFinite,_,hFactor⟩ := dyadic_lie_order_formula m ht
  let : Finite S := hFinite
  exact (m.admissible.1.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr hFactor.ge

theorem odd_intrinsic_field_bound {S : Type} [Group S] {t : StatedLieTag} {n p f d : ℕ}
    (hp : p ≠ 2) (m : LieModel S t n p f)
    (hSp : Nat.card S ∣ Nat.card (StatedSp d (ZMod 2))) : f ≤ 2*d := by
  have ht : t ≠ .Tits := by rintro rfl; exact hp m.admissible.2.2.2.1
  have h := (Nat.pow_dvd_pow p (Nat.le_mul_of_pos_left _ (lieSylowExponent_pos m.admissible)))
    |>.trans ((lie_defining_power_dvd m ht).trans hSp)
  exact odd_prime_power_le_of_dvd_binary_symplectic_order m.admissible.1 hp h

theorem intrinsic_linear_rank_bound {S : Type} [Group S] {n p f d : ℕ} {t : StatedLieTag}
    (hd : 2 ≤ d) (ht : t = .PSL ∨ t = .PSU) (m : LieModel S t n p f)
    (hSp : Nat.card S ∣ Nat.card (StatedSp d (ZMod 2))) : n ≤ 2*d := by
  have hf := m.admissible.2.1
  have hExp : lieSylowExponent t n=n*(n-1)/2 := by rcases ht with rfl | rfl <;> rfl
  have hTits : t ≠ .Tits := by rcases ht with rfl | rfl <;> decide
  have hm := (lie_defining_power_dvd m hTits).trans hSp
  have hBase : n*(n-1)/2 ≤ d^2 := by
    by_cases hp : p=2
    · subst p
      have hmono := ordProj_two_le_of_dvd Nat.card_pos.ne' hm
      rw [ordProj_two_two_pow,symplectic_two_part] at hmono
      have h := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hmono
      exact (Nat.le_mul_of_pos_right _ hf).trans (hExp ▸ h)
    · have h := odd_prime_power_le_of_dvd_binary_symplectic_order m.admissible.1 hp hm
      have h' : 2*d ≤ d^2 := by
        simpa [pow_two, Nat.mul_comm] using Nat.mul_le_mul_left d hd
      exact (Nat.le_mul_of_pos_right _ hf).trans ((hExp ▸ h).trans h')
  by_contra! hn
  have he := Nat.mul_le_mul (show 2*d+1 ≤ n by omega) (show 2*d ≤ n-1 by omega)
  have he' : (2*d+1)*(2*d) ≤ 2*(d^2)+1 := by omega
  nlinarith

private theorem quad_minus_one_dvd_power_sub_one {q : ℕ} :
    q-1 ∣ q^2-1 := Nat.sub_one_dvd_pow_sub_one q 2

private theorem even_period_prime_dvd_numerator {t : StatedLieTag} {n f r : ℕ}
    (h : StatedLieAdmissible t n 2 f) (hf : 6 < f) (hr : IsPrimitivePrimeDivisor r f) :
    r ∣ lieOrderNumerator t n (2^f) := by
  let Q := (2 : ℕ)^f
  have hq : r ∣ Q-1 := hr.dvd
  have hq2 : r ∣ Q^2-1 := hq.trans quad_minus_one_dvd_power_sub_one
  have d₂ {n : ℕ} (hn : 2 ≤ n) :
      r ∣ ∏ j ∈ Finset.Icc 2 n, (Q^j-1) :=
    hq2.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩))
  have d₁ {n : ℕ} (hn : 1 ≤ n) :
      r ∣ ∏ j ∈ Finset.Icc 1 n, (Q^(2*j)-1) := by
    have hh : r ∣ Q^(2*1)-1 := by simpa using hq2
    exact hh.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩))
  cases t with
  | PSL =>
    exact dvd_mul_of_dvd_right (d₂ h.2.2.1) _
  | PSU =>
    apply dvd_mul_of_dvd_right
    have he : r ∣ (if Even 2 then Q^(2:ℕ)-1 else Q^(2:ℕ)+1) := by simpa using hq2
    exact he.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl,by have := h.2.2.1; omega⟩))
  | PSp | POmegaOdd =>
    exact dvd_mul_of_dvd_right (d₁ (by have := h.2.2.1; omega)) _
  | POmegaPlus | POmegaMinus =>
    exact dvd_mul_of_dvd_right (d₁ (by have := h.2.2; omega)) _
  | G2 | F4 | E6 | E7 | E8 | twistedE6 | trialityD4 =>
    exact dvd_mul_of_dvd_right hq2 _
  | twistedB2 | twistedG2 | twistedF4 =>
    exact dvd_mul_of_dvd_right hq _
  | Tits => exact False.elim (by have := h.2.2.2.2; omega)

/-- The defining field exponent is bounded by the largest binary period,
also for a defining field of characteristic two. -/
theorem even_intrinsic_field_bound {S : Type} [Group S] {t : StatedLieTag} {n f d : ℕ}
    (hd : 4 ≤ d) (m : LieModel S t n 2 f)
    (hSp : Nat.card S ∣ Nat.card (StatedSp d (ZMod 2))) : f ≤ 2*d := by
  by_contra! hdf
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := f) (by omega) (by omega)
  have hrf : f < r := by
    let : Fact r.Prime := ⟨hr.prime⟩
    have he : (2:ZMod r) ≠ 0 := fun hz =>
      hr.ne_two (by omega) ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 r).mp hz))
    have hDiv := ZMod.orderOf_dvd_card_sub_one he
    rw [primitive_binary_order (by omega) hr] at hDiv
    have := Nat.le_of_dvd (by have := hr.prime.two_le; omega : 0 < r-1) hDiv
    omega
  have ht : t ≠ .Tits := by
    intro he
    subst t
    have := m.admissible.2.2.2.2
    omega
  obtain ⟨_,hOrd,_⟩ := dyadic_lie_order_formula m ht
  have hN := even_period_prime_dvd_numerator m.admissible (by omega) hr
  rw [← hOrd] at hN
  have hNoD : ¬ r ∣ lieOrderDivisor t n (2^f) := by
    have hSmall {c a : ℕ} (hc : 0 < c) (hl : c < r) :
        ¬ r ∣ Nat.gcd c a := fun h =>
      (Nat.not_dvd_of_pos_of_lt hc hl) (h.trans (Nat.gcd_dvd_left _ _))
    cases t with
    | PSL | PSU =>
      have hn := intrinsic_linear_rank_bound (by omega) (by simp) m hSp
      have hn0 := m.admissible.2.2.1
      exact hSmall (by omega) (by omega)
    | PSp | POmegaPlus | POmegaMinus | E6 | E7 | twistedE6 =>
      exact hSmall (by decide) (by omega)
    | POmegaOdd =>
      change ¬ r ∣ 2
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    | G2 | F4 | E8 | trialityD4 | twistedB2 | twistedG2 | twistedF4 | Tits =>
      exact hr.prime.not_dvd_one
  have hCard := (hr.prime.dvd_mul.mp hN).resolve_right hNoD
  have := primitive_even_index_le (by omega) hr (hCard.trans hSp)
  omega

private theorem no_large_outer_prime_orthogonal_reindex
    {K ι : Type} [Field K] [Finite K] [Fintype ι] [DecidableEq ι]
    {r d p f : ℕ} (hr : r.Prime) (hr4 : 4 < r) (hfr : f < r)
    (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K=p^f)
    (e : ι ≃ Fin d) (Q₀ : QuadraticForm K (ι → K))
    (hab : IsometryAbelianizationBound p Q₀)
    {Q : QuadraticForm K (Fin d → K)} (hQ : Q ≠ 0)
    (hReindex : Q=reindexQuadraticForm e Q₀) (hIdx : (matrixProjectiveImage Q).index ≤ 3) :
    ¬ r ∣ Nat.card (Outer (matrixProjectiveDerived Q)) := by
  have hNo {a : ℕ} (ha : 0 < a) (har : a < r) : ¬ r ∣ a :=
    Nat.not_dvd_of_pos_of_lt ha har
  have hA : Nat.card (Abelianization (matrixIsometries Q)) ≤ 4 := by
    obtain ⟨-,hOdd,hTwo⟩ := hab
    rw [hReindex,card_abelianization_matrixIsometries_reindex]
    by_cases he : p=2
    · exact (hTwo he).trans (by decide)
    · exact hOdd he
  have hA0 : 0 < Nat.card (Abelianization (matrixIsometries Q)) := Nat.card_pos
  have hB : (powMonoidHom 2 : Kˣ →* Kˣ).range.index ≤ 2 := by
    rw [IsCyclic.index_powMonoidHom_range,Nat.card_units]
    exact Nat.gcd_le_right _ (by decide)
  have hB0 : 0 < (powMonoidHom 2 : Kˣ →* Kˣ).range.index := Subgroup.index_ne_zero_of_finite |> Nat.pos_of_ne_zero
  have hD0 : 0 < (matrixProjectiveImage Q).index := Subgroup.index_ne_zero_of_finite |> Nat.pos_of_ne_zero
  have ha := relIndex_inner_dvd Q
  have hb := relIndex_isometryRange_dvd Q (exists_nonzero_value _ hQ)
  have hc := (relIndex_linearRange_dvd Q).trans
    ((Subgroup.card_subgroup_dvd_card (fieldProjection Q).range).trans
      (card_ringAut_and_isCyclic hp K hK).1.dvd)
  rw [card_outer_eq Q]
  intro hh
  rcases hr.dvd_mul.mp hh with hh | hd
  · rcases hr.dvd_mul.mp hh with hh | hc'
    · rcases hr.dvd_mul.mp hh with ha' | hb'
      · exact hNo hA0 (by omega) (ha'.trans ha)
      · exact hNo hB0 (by omega) (hb'.trans hb)
    · exact hNo hf hfr (hc'.trans hc)
  · exact hNo hD0 (by omega) hd

private theorem no_large_outer_prime_orthogonal_model
    {S : Type} [Group S] {t : StatedLieTag} {n p f r : ℕ}
    (hr : r.Prime) (hr4 : 4 < r) (hfr : f < r)
    (ht : t=.POmegaOdd ∨ t=.POmegaPlus ∨ t=.POmegaMinus)
    (h : StatedClassicalModel S t n p f) : ¬ r ∣ Nat.card (Outer S) := by
  rcases ht with rfl | rfl | rfl
  · have h0 := h
    obtain ⟨⟨hp,hf,hn,hp2⟩,K,_,_,hK,⟨e⟩⟩ := h0
    have hab := orthogonal_model_isometry_abelianization_order_bound S .POmegaOdd (.inl rfl) n p f
      h K hK (quadOdd n K) (coe_quadOdd n K) e
    have hE : matrixProjectiveImage (coordinateQuadOdd n K) = ⊤ := by
      rw [← ((orthogonal_geometry_model_stabilizer_preserving_image S .POmegaOdd (.inl rfl) n p f
        h) K hK e).1]
      exact ((OrthogonalTail.orthogonal_geometry_tail_model_point_family_invariant S .POmegaOdd
        (.inl rfl) n p f h) K hK).2
    rw [Nat.card_congr (equivalence (coordinateOddWitnessEquiv K e)).toEquiv]
    exact no_large_outer_prime_orthogonal_reindex hr hr4 hfr hp hf hK (oddIndexEquiv n)
      (quadOdd n K) hab (coordinate_model_intrinsic_odd h K hK e).1 rfl
      (by rw [hE,Subgroup.index_top]; decide)
  · have h0 := h
    obtain ⟨⟨hp,hf,hn⟩,K,_,_,hK,⟨e⟩⟩ := h0
    have hab := orthogonal_model_isometry_abelianization_order_bound S .POmegaPlus
      (.inr (.inl rfl)) n p f h K hK (quadPlus n K) (coe_quadPlus n K) e
    have hEA := ((orthogonal_geometry_model_stabilizer_preserving_image S .POmegaPlus
      (.inr (.inl rfl)) n p f h) K hK e).1
    have horbit := orthogonal_geometry_plus_point_family_orbit h hK e
    have hidx : (matrixProjectiveImage (coordinateQuadPlus n K)).index ≤ 3 := by
      rcases (show n=4 ∨ 5 ≤ n by omega) with h4 | h5
      · have hst : (projectivePointFamilyAut (coordinateQuadPlus n K)).index =
            (MulAction.orbit (MulAut (matrixProjectiveDerived (coordinateQuadPlus n K)))
              (projectivePointFamily (coordinateQuadPlus n K))).ncard :=
          MulAction.index_stabilizer _ _
        rw [← hEA,hst]
        exact (horbit.2.2.2.2.2 h4).2
      · rw [← hEA,horbit.2.2.2.2.1 h5,Subgroup.index_top]
        decide
    rw [Nat.card_congr (equivalence (coordinatePlusWitnessEquiv K e)).toEquiv]
    exact no_large_outer_prime_orthogonal_reindex hr hr4 hfr hp hf hK (plusIndexEquiv n)
      (quadPlus n K) hab (coordinate_model_intrinsic_plus h K hK e).1 rfl hidx
  · have h0 := h
    obtain ⟨⟨hp,hf,hn⟩,K,_,_,hK,b,c,hirr,⟨e⟩⟩ := h0
    have hn1 : 1 ≤ n := by omega
    have hab := orthogonal_model_isometry_abelianization_order_bound S .POmegaMinus
      (.inr (.inr rfl)) n p f h K hK b c hirr (quadMinus n K b c) (coe_quadMinus n K b c) e
    have hE : matrixProjectiveImage (coordinateQuadMinus n K hn1 b c) = ⊤ := by
      rw [← ((orthogonal_geometry_model_stabilizer_preserving_image S .POmegaMinus
        (.inr (.inr rfl)) n p f h) hn1 K hK b c hirr e).1]
      exact ((OrthogonalTail.orthogonal_geometry_tail_model_point_family_invariant S .POmegaMinus
        (.inr rfl) n p f h) hn1 K hK b c hirr).2
    rw [Nat.card_congr (equivalence (coordinateMinusWitnessEquiv K hn1 b c e)).toEquiv]
    exact no_large_outer_prime_orthogonal_reindex hr hr4 hfr hp hf hK (minusIndexEquiv n hn1)
      (quadMinus n K b c) hab (coordinate_model_intrinsic_minus h K hK b c hirr e).1 rfl
      (by rw [hE,Subgroup.index_top]; decide)

private theorem no_dvd_named_outer_product {r f n c : ℕ}
    (hr : r.Prime) (hf : 0 < f) (hn : 0 < n) (hc : 0 < c)
    (hfr : f < r) (hnr : n < r) (hcr : c < r) :
    ¬ r ∣ c*f*n := by
  intro he
  rcases hr.dvd_mul.mp he with he | he
  · rcases hr.dvd_mul.mp he with he | he
    · exact Nat.not_dvd_of_pos_of_lt hc hcr he
    · exact Nat.not_dvd_of_pos_of_lt hf hfr he
  · exact Nat.not_dvd_of_pos_of_lt hn hnr he

theorem intrinsic_classical_outer_excludes_large_prime
    {S : Type} [Group S] {t : StatedLieTag} {n p f d r : ℕ}
    (hd : 4 ≤ d) (hr : r.Prime) (hrd : 2*d < r)
    (m : LieModel S t n p f) (hc : t ∈ classicalTags)
    (hSp : Nat.card S ∣ Nat.card (StatedSp d (ZMod 2))) :
    ¬ r ∣ Nat.card (Outer S) := by
  have hf0 := m.admissible.2.1
  have hf : f ≤ 2*d := by
    by_cases hp : p=2
    · subst p
      exact even_intrinsic_field_bound hd m hSp
    · exact odd_intrinsic_field_bound hp m hSp
  have noSmall (c : ℕ) (hc : 0 < c) (hl : c < r) : ¬ r ∣ c*f :=
    fun h => no_dvd_named_outer_product hr hf0 Nat.one_pos hc (by omega) (by omega) hl
      (by simpa using h)
  have noGcd {k c : ℕ} (hn0 : 0 < n) (hn : n ≤ 2*d) (hc0 : 0 < c) (hcr : c < r) :
      ¬ r ∣ c*f*n.gcd k := by
    intro hh
    exact no_dvd_named_outer_product hr hf0 hn0 hc0 (by omega) (by omega) hcr
      (hh.trans (Nat.mul_dvd_mul_left (c*f) (Nat.gcd_dvd_left n k)))
  have model := m.statedClassicalModel hc
  cases t with
  | PSL =>
    obtain ⟨_,_,_,hout₂,houtHigher⟩ := linear_model_outer_two_part_bound S n p f model
    have hn0 := m.admissible.2.2.1
    have hn := intrinsic_linear_rank_bound (by omega) (Or.inl rfl) m hSp
    intro h
    by_cases he : n=2
    · exact noGcd (c := 1) (by omega) hn (by decide) (by omega)
        (by simpa using h.trans (hout₂ he))
    · exact noGcd (c := 2) (by omega) hn (by decide) (by omega) (h.trans (houtHigher (by omega)))
  | PSU =>
    have hout := (unitary_model_outer_two_part_bound S n p f model).2.2.1
    have hn0 := m.admissible.2.2.1
    have hn := intrinsic_linear_rank_bound (by omega) (Or.inr rfl) m hSp
    rw [hout]
    exact noGcd (c := 2) (by omega) hn (by decide) (by omega)
  | PSp =>
    have hout := (symplectic_model_outer_two_part_bound S n p f model).2.1
    intro h
    exact noSmall 4 (by decide) (by omega)
      (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        (h.trans hout).trans (Nat.mul_dvd_mul_left (2*f) (Nat.gcd_dvd_left 2 (p^f-1))))
  | POmegaOdd | POmegaPlus | POmegaMinus =>
    exact no_large_outer_prime_orthogonal_model hr (by omega) (by omega)
      (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) model
  | G2 | F4 | E6 | E7 | E8 | twistedE6 | trialityD4 | twistedB2 | twistedG2 | twistedF4 | Tits =>
    exact (show False by simpa [classicalTags] using hc).elim

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
