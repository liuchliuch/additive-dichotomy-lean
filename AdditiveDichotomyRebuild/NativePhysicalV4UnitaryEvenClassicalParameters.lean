import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryDyadicOrder
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenOrthogonal
import AdditiveDichotomyRebuild.NativeParitySymplecticPairing
import CFSG.LocalAnalysis.ComponentInitial.BinaryNonsingularStabilizer

/-! Necessary parameters for the actual higher linear and orthogonal
even-characteristic models at dyadic transitive width. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativeParitySymplecticRefinements
open NativePauliTransitiveCore Module QuadraticMap
open CFSG.Blueprint CFSG.Open CFSG.Assembly.LowTwoRank CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open CFSG.LocalAnalysis.ComponentInitial.BinaryStabilizer
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag (card_statedSp)
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Transfer the subgroup order divisor to the already formalized
standard symplectic group on the actual binary labels. -/
theorem card_dvd_statedSp_of_binary_symplectic_embedding {N : Type} [Group N] [Finite N]
    {d : ℕ} (ρ : N →* HyperbolicLinear d) (hρ : Function.Injective ρ)
    (h : ∀ g, ρ g ∈ hyperbolicSymplectic d) :
    Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)) := by
  let B := polarBilin (hyperbolicForm d)
  let J := TauCeti.BilinForm.isometryGroup B
  have hJ (g : N) : ρ g ∈ J := by
    apply TauCeti.BilinForm.mem_isometryGroup_iff.mpr
    intro x y
    simpa only [B,polarBilin_apply_apply] using h g x y
  let ρ' := ρ.codRestrict J hJ
  have hρ' : Function.Injective ρ' := fun _ _ eq => hρ (congrArg Subtype.val eq)
  have hD : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  obtain ⟨e⟩ := nonempty_isometryGroup_mulEquiv_statedSp
    (polar_hyperbolicForm_alternating d) (polar_hyperbolicForm_nondegenerate d) hD
  rw [← Nat.card_congr e.toEquiv]
  exact Subgroup.card_dvd_of_injective ρ' hρ'

/-- A remaining even PSL model of degree at least three must have
power-of-two rank and field exponent, with field exponent at least two. -/
theorem even_linear_dyadic_parameters_of_full_period
    {N : Type} [Group N] [Finite N] {d n f r : ℕ}
    (hd : 16 ≤ d) (hpow : ∃ a : ℕ, d = 2^a) (hn : 3 ≤ n)
    (h : LieModel N .PSL n 2 f) (hr : IsPrimitivePrimeDivisor r (2*d))
    (hAut : r ∣ Nat.card (MulAut N))
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2))) :
    f*n = 2*d ∧ 2 ≤ f ∧
      (∃ a : ℕ, f = 2^a) ∧ (∃ b : ℕ, n = 2^b) := by
  have hf := h.admissible.2.1
  obtain ⟨hfm,hval,hPeriod⟩ := even_linear_order_constraints (by omega) hn hf h hSp
  obtain ⟨i,hi,hdi⟩ := hPeriod (by omega) hr hAut
  obtain ⟨hi2,hin⟩ := Finset.mem_Icc.mp hi
  have hlo := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdi
  have hhi := Nat.mul_le_mul_left f hin
  have he : f*n = 2*d := by omega
  have hf2 : 2 ≤ f := by
    by_contra! hlt
    have hf1 : f = 1 := by omega
    subst f
    simp only [one_mul] at he hval
    have hval' : d*(2*d-1) ≤ d*d := by
      simpa only [he,show (2*d)*(2*d-1) = 2*(d*(2*d-1)) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2),pow_two] using hval
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (by omega : d < 2*d-1) (by omega))) hval'
  obtain ⟨a,ha⟩ := hpow
  have hPow : f*n = 2^(a+1) := by rw [he,ha,pow_succ']
  have hfd : f ∣ 2^(a+1) := ⟨n,hPow.symm⟩
  have hnd : n ∣ 2^(a+1) := ⟨f,hPow.symm.trans (Nat.mul_comm f n)⟩
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hfd
  obtain ⟨c,_,hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hnd
  exact ⟨he,hf2,⟨b,hb⟩,⟨c,hc⟩⟩

private theorem primitive_index_dvd {r e k : ℕ} (he : 0 < e)
    (h : IsPrimitivePrimeDivisor r e) (hd : r ∣ 2^k-1) : e ∣ k := by
  have horder := orderOf_dvd_of_pow_eq_one ((dvd_two_pow_sub_one_iff k).mp hd)
  rwa [primitive_binary_order he h] at horder

private theorem primitive_dvd_orthogonal_order {r e a f : ℕ} {split : Bool}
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

/-- The full primitive period determines the orthogonal rank-field
product. The minus model has full natural binary degree. The plus model
has natural binary degree exceeding the carrier by two field degrees. -/
theorem even_orthogonal_rank_field_of_full_period
    {N : Type} [Group N] [Finite N] {d a f r : ℕ} {split : Bool}
    (hd : 16 ≤ d) (h : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hr : IsPrimitivePrimeDivisor r (2*d)) (hAut : r ∣ Nat.card (MulAut N))
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2))) :
    (if split then f*(a-1) else f*a) = d := by
  have ⟨hf,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact h.admissible.2
  have hs := h.statedClassicalModel_of_ne_zero (by omega)
  have hc := card_even_projective_orthogonal_of_model hs
  have hSp' : orthogonalOrder split a f ∣ Nat.card (StatedSp d (ZMod 2)) := hc ▸ hSp
  have hOrd : r ∣ orthogonalOrder split a f := hc ▸
    rank_three_orthogonal_primitive_dvd_card hd h hSp (by omega) hr hAut
  have hPlusBound : f*(a-1) ≤ d := by
    by_contra! hh
    obtain ⟨z,hz⟩ := exists_isPrimitivePrimeDivisor (k := 2*(f*(a-1))) (by omega) (by omega)
    have hlast : z ∣ (2^f)^(2*(a-1))-1 := by
      simpa only [← pow_mul,Nat.mul_left_comm f 2,Nat.mul_assoc] using hz.dvd
    have hmem : a-1 ∈ Finset.Icc 1 (a-1) := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
    have hprod := hlast.trans (Finset.dvd_prod_of_mem (fun i => (2^f)^(2*i)-1) hmem)
    have hcard : z ∣ orthogonalOrder split a f := dvd_mul_of_dvd_right hprod _
    have hb := primitive_even_index_le (by omega) hz (hcard.trans hSp')
    omega
  cases split with
  | true =>
      change f*(a-1) = d
      have hx := primitive_dvd_orthogonal_order (by omega) hr hOrd
      change r ∣ 2^(f*a)-1 ∨ ∃ i ∈ Finset.Icc 1 (a-1), 2*d ∣ f*(2*i) at hx
      rcases hx with hLast | ⟨i,hi,hiD⟩
      · have hper := (hr.dvd_sub_one_iff (by omega) _).mp hLast
        have hlo := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hper
        have hhi := Nat.mul_le_mul_left f (show a ≤ 2*(a-1) by omega)
        rw [Nat.mul_left_comm f 2] at hhi
        omega
      · have hi' := Finset.mem_Icc.mp hi
        have hiP : 0 < f*(2*i) := Nat.mul_pos (by omega) (by omega)
        have hlo := Nat.le_of_dvd hiP hiD
        have hhi := Nat.mul_le_mul_left f hi'.2
        rw [Nat.mul_left_comm f 2] at hlo
        omega
  | false =>
      change f*a = d
      have hBound : f*a ≤ d := by
        by_contra! hh
        obtain ⟨z,hz⟩ := exists_isPrimitivePrimeDivisor (k := 2*(f*a)) (by omega) (by omega)
        have hzPlus : z ∣ 2^(f*a)+1 := (hz.dvd_add_one_iff (by omega) _).mpr
          ⟨dvd_rfl,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
        have hl : z ∣ orthogonalOrder false a f := by
          simp only [orthogonalOrder,Bool.false_eq_true,ite_false]
          apply dvd_mul_of_dvd_left
          exact dvd_mul_of_dvd_right (by simpa only [pow_mul] using hzPlus) _
        have hle := primitive_even_index_le (by omega) hz (hl.trans hSp')
        omega
      have hx := primitive_dvd_orthogonal_order (by omega) hr hOrd
      change r ∣ 2^(f*a)+1 ∨ ∃ i ∈ Finset.Icc 1 (a-1), 2*d ∣ f*(2*i) at hx
      rcases hx with hLast | ⟨i,hi,hiD⟩
      · have hper := ((hr.dvd_add_one_iff (by omega) _).mp hLast).1
        have hfa : 0 < f*a := Nat.mul_pos (by omega) (by omega)
        have hlo := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 2) hfa) hper
        omega
      · have hi' := Finset.mem_Icc.mp hi
        have hiP : 0 < f*(2*i) := Nat.mul_pos (by omega) (by omega)
        have hlo := Nat.le_of_dvd hiP hiD
        have hhi := Nat.mul_le_mul_left f (show i ≤ a by omega)
        rw [Nat.mul_left_comm f 2] at hlo
        omega


/-- An odd primitive period in a binary symplectic group is no larger
than its half-dimension: it must divide one of the indices (i). -/
private theorem primitive_odd_index_le {d r j : ℕ} (hj : Odd j)
    (hpos : 0 < j) (hr : IsPrimitivePrimeDivisor r j)
    (h : r ∣ Nat.card (StatedSp d (ZMod 2))) : j ≤ d := by
  rw [card_statedSp,Nat.card_zmod] at h
  have hr2 := hr.ne_two hpos
  have hp := (hr.prime.dvd_mul.mp h).resolve_left (fun hpow =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
      (hr.prime.dvd_of_dvd_pow hpow)))
  obtain ⟨i,hi,hiDiv⟩ := (hr.prime.prime.dvd_finsetProd_iff _).mp hp
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
  have hdiv := primitive_index_dvd hpos hr hiDiv
  have hid := (Nat.coprime_two_right.mpr hj).dvd_of_dvd_mul_left hdiv
  exact (Nat.le_of_dvd (by omega) hid).trans hi₂

/-- At a dyadic half-dimension even split orthogonal factors cannot be
binary: their odd period (d+1) is too large for the actual symplectic
carrier. -/
theorem no_binary_even_split_orthogonal_of_full_period
    {N : Type} [Group N] [Finite N] {d a r : ℕ}
    (hd : 16 ≤ d) (hpow : ∃ b : ℕ, d = 2^b)
    (h : LieModel N .POmegaPlus a 2 1)
    (hr : IsPrimitivePrimeDivisor r (2*d)) (hAut : r ∣ Nat.card (MulAut N))
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2))) : False := by
  have hRank := even_orthogonal_rank_field_of_full_period (split := true) hd h hr hAut hSp
  change 1*(a-1) = d at hRank
  have hA : a = d+1 := by omega
  obtain ⟨b,hb⟩ := hpow
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; omega
  have hEven : 2 ∣ d := by
    rw [hb]
    exact dvd_pow_self _ hb0
  have hOdd : Odd a := by
    obtain ⟨k,hk⟩ := hEven
    refine ⟨k,?_⟩
    omega
  obtain ⟨z,hz⟩ := exists_isPrimitivePrimeDivisor (k := a) (by omega) (by omega)
  have hs := h.statedClassicalModel_of_ne_zero (by
    have ha := h.admissible.2.2
    omega : a ≠ 0)
  have hCard := card_even_projective_orthogonal_of_model (split := true) hs
  have hDiv : z ∣ orthogonalOrder true a 1 := by
    simp only [orthogonalOrder,Bool.coe_true,ite_true,pow_one]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact hz.dvd
  have hle := primitive_odd_index_le hOdd (by omega) hz (hDiv.trans (hCard ▸ hSp))
  omega

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
