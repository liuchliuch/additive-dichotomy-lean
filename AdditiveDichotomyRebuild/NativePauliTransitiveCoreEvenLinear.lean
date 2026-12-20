import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddPSL2
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSocleOrder
import CFSG.LocalAnalysis.ComponentInitial.LinearModelOuterTwoPart
import CFSG.Timmesfeld.Orders.Bang

/-! Exact order reduction for the even-characteristic linear socle of
the actual prime-rank transitive Pauli group. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativeParityPrimeCore
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem primitive_binary_order {r j : ℕ} (hj : 0 < j)
    (hr : IsPrimitivePrimeDivisor r j) : orderOf (2 : ZMod r) = j := by
  have hpow := (dvd_two_pow_sub_one_iff j).mp hr.2.1
  have hpos : 0 < orderOf (2 : ZMod r) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hj,hpow⟩)
  have hle := Nat.le_of_dvd hj (orderOf_dvd_of_pow_eq_one hpow)
  exact le_antisymm hle (le_of_not_gt fun hlt =>
    hr.2.2 _ hpos hlt ((dvd_two_pow_sub_one_iff _).mpr (pow_orderOf_eq_one _)))

private theorem two_pow_sub_one_odd {j : ℕ} (hj : 0 < j) : Odd (2^j-1 : ℕ) :=
  Nat.Even.sub_odd (by have := Nat.one_le_two_pow (n := j); omega)
    ((Nat.even_pow' (by omega : j ≠ 0)).mpr even_two) odd_one

theorem primitive_even_index_le {d r j : ℕ} (hj : 0 < j)
    (hr : IsPrimitivePrimeDivisor r j)
    (h : r ∣ Nat.card (StatedSp d (ZMod 2))) : j ≤ 2*d := by
  rw [card_statedSp,Nat.card_zmod] at h
  have hr2 := hr.ne_two hj
  have hprod := (hr.prime.dvd_mul.mp h).resolve_left (fun hpow =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp (hr.prime.dvd_of_dvd_pow hpow)))
  obtain ⟨i,hi,hrpow⟩ := (hr.prime.prime.dvd_finsetProd_iff _).mp hprod
  have hi' := Finset.mem_Icc.mp hi
  have hdiv := orderOf_dvd_of_pow_eq_one ((dvd_two_pow_sub_one_iff _).mp hrpow)
  rw [primitive_binary_order hj hr] at hdiv
  exact (Nat.le_of_dvd (by omega) hdiv).trans (by omega)

theorem symplectic_two_part (d : ℕ) :
    ordProj[2] (Nat.card (StatedSp d (ZMod 2))) = 2^(d^2) := by
  rw [card_statedSp,Nat.card_zmod]
  have hp (i : ℕ) (hi : i ∈ Finset.Icc 1 d) : 0 < 2^(2*i)-1 := by
    have hpos := Nat.one_lt_two_pow (show 2*i ≠ 0 by have := Finset.mem_Icc.mp hi; omega)
    omega
  have hn := Finset.prod_ne_zero_iff.mpr (fun i hi => (hp i hi).ne')
  rw [Nat.ordProj_mul 2 (by positivity) hn,ordProj_two_two_pow,
    ordProj_two_prod _ _ (fun i hi => (hp i hi).ne')]
  rw [Finset.prod_eq_one (fun i hi => ordProj_two_eq_one_of_odd
    (two_pow_sub_one_odd (by have := Finset.mem_Icc.mp hi; omega))),mul_one]

/-- The two-part and maximal binary period of an even linear model,
with the factor forced by a sufficiently large primitive automorphism prime. -/
theorem even_linear_order_constraints
    {d m f : ℕ} (hd : 3 < d) (hm : 3 ≤ m) (hf : 1 ≤ f)
    {K : Type} [Group K] [Finite K] (hK : LieModel K .PSL m 2 f)
    (hSp : Nat.card K ∣ Nat.card (StatedSp d (ZMod 2))) :
    f*m ≤ 2*d ∧ f*(m*(m-1)/2) ≤ d^2 ∧
      ∀ {r j : ℕ}, d ≤ j → IsPrimitivePrimeDivisor r j → r ∣ Nat.card (MulAut K) →
        ∃ i ∈ Finset.Icc 2 m, j ∣ f*i := by
  classical
  let q := (2:ℕ)^f
  let N := m*(m-1)/2
  let D := Nat.gcd m (q-1)
  let T := ∏ i ∈ Finset.Icc 2 m, (q^i-1)
  obtain ⟨hcard,_,_,_,ho⟩ := linear_model_outer_two_part_bound K m 2 f
    (hK.statedClassicalModel_of_ne_zero (by omega))
  change Nat.card K = q^N*T/D at hcard
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  have hq2 : D ∣ q^2-1 := by
    apply (Nat.gcd_dvd_right m (q-1)).trans
    have he : q^2-1 = (q-1)*(q+1) := by
      have hp : 1 ≤ q^2 := Nat.one_le_pow _ _ hq1
      zify [hq1,hp]
      ring
    rw [he]
    exact dvd_mul_right _ _
  have hDT : D ∣ T := hq2.trans
    (Finset.dvd_prod_of_mem (fun i => q^i-1) (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩))
  have hcardD : Nat.card K * D = q^N*T := by
    rw [hcard,Nat.div_mul_cancel (dvd_mul_of_dvd_right hDT _)]
  have hcover : Nat.card K ∣ q^N*T := ⟨D,hcardD.symm⟩
  have htopdiv : ∀ {r : ℕ}, r.Prime → r ∣ q^m-1 → ¬ r ∣ D → r ∣ Nat.card K := by
    intro r hr ht hD
    have hpT : r ∣ T := ht.trans (Finset.dvd_prod_of_mem (fun i => q^i-1)
      (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩))
    have hh : r ∣ Nat.card K * D := by
      rw [hcardD]
      exact dvd_mul_of_dvd_right hpT _
    exact (hr.dvd_mul.mp hh).resolve_right hD
  have hfm : f*m ≤ 2*d := by
    by_contra! hh
    obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := f*m) (by omega) (by omega)
    have hp : r ∣ q^m-1 := by simpa only [q,pow_mul] using hr.2.1
    have hD : ¬ r ∣ D := fun ha =>
      hr.2.2 f (by omega) (by nlinarith) (ha.trans (Nat.gcd_dvd_right _ _))
    have h := primitive_even_index_le (by omega) hr ((htopdiv hr.prime hp hD).trans hSp)
    omega
  have hqdiv : (2 : ℕ)^(f*N) ∣ Nat.card K := by
    rw [pow_mul,hcard,Nat.mul_div_assoc _ hDT]
    exact dvd_mul_right _ _
  have htwo := ordProj_two_le_of_dvd Nat.card_pos.ne' (hqdiv.trans hSp)
  rw [ordProj_two_two_pow,symplectic_two_part] at htwo
  have hbound := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp htwo
  refine ⟨hfm,hbound,?_⟩
  intro r j hj hr hAut
  have hr2 := hr.ne_two (by omega : 0 < j)
  let _ : Fact r.Prime := ⟨hr.prime⟩
  have horder := primitive_binary_order (by omega : 0 < j) hr
  have hperiod := ZMod.orderOf_dvd_card_sub_one (Bang.two_ne_zero_zmod hr2)
  rw [horder] at hperiod
  have hsmall : j < r := by
    have := Nat.le_of_dvd (by have := hr.prime.two_le; omega : 0 < r-1) hperiod
    omega
  have h3f := Nat.mul_le_mul_left f hm
  have hfbd : f < d := by omega
  have hDpos : 0 < D := Nat.gcd_pos_of_pos_left _ (by omega)
  have hDr : ¬ r ∣ D := by
    intro hh
    by_cases hf1 : f = 1
    · subst f
      have hD : D = 1 := by simp [D,q]
      exact hr.prime.not_dvd_one (hD ▸ hh)
    · have h2m := Nat.mul_le_mul_right m (show 2 ≤ f by omega)
      have hmbd : m ≤ d := by omega
      exact (Nat.not_dvd_of_pos_of_lt hDpos (by
        have := Nat.gcd_le_left (q-1) (by omega : 0 < m)
        omega)) hh
  have hfo : ¬ r ∣ 2*f*D := by
    have hfr : ¬ r ∣ f := fun h => (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) h
    have h2 : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp h)
    intro hp
    exact (hr.prime.dvd_mul.mp ((hr.prime.dvd_mul.mp hp).resolve_right hDr)).elim h2 hfr
  have houter : Nat.card (Outer K) ∣ 2*f*D := ho hm
  let _ : Finite (MulAut K) := Finite.of_injective (fun a : MulAut K => (a : K → K))
    DFunLike.coe_injective
  have hAutDvd : Nat.card (MulAut K) ∣ Nat.card K * (2*f*D) := by
    rw [← (CFSG.ComponentClassification.OuterAutomorphisms.inner K).card_mul_index]
    exact Nat.mul_dvd_mul (Subgroup.card_range_dvd (MulAut.conj : K →* MulAut K)) houter
  have hKdiv := (hr.prime.dvd_mul.mp (hAut.trans hAutDvd)).resolve_right hfo
  have hTdiv := (hr.prime.dvd_mul.mp (hKdiv.trans hcover)).resolve_left (fun hpow =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
      (hr.prime.dvd_of_dvd_pow (hr.prime.dvd_of_dvd_pow hpow))))
  obtain ⟨i,hi,hpow⟩ := (hr.prime.prime.dvd_finsetProd_iff _).mp hTdiv
  have hexp := orderOf_dvd_of_pow_eq_one ((dvd_two_pow_sub_one_iff (f*i)).mp
    (by simpa only [q,pow_mul] using hpow))
  rw [horder] at hexp
  exact ⟨i,hi,hexp⟩

/-- The binary symplectic two-part cannot hold a linear group of this degree. -/
theorem no_linear_binary_large_degree {d m : ℕ} (hd : 5 ≤ d)
    (hm : 2*d-2 ≤ m) (hval : m*(m-1)/2 ≤ d^2) : False := by
  have hprod := Nat.mul_le_mul hm (show 2*d-3 ≤ m-1 by omega)
  have hh := (Nat.div_le_div_right (c := 2) hprod).trans hval
  have he : (2*d-2)*(2*d-3) = 2*((d-1)*(2*d-3)) := by
    rw [show 2*d-2 = 2*(d-1) by omega,mul_assoc]
  rw [he,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hh
  rw [pow_two] at hh
  zify [show 1 ≤ d by omega,show 3 ≤ 2*d by omega] at hd hh
  nlinarith [sq_nonneg ((d : ℤ)-5)]

private theorem even_linear_parameters_of_full_period
    {d m f : ℕ} (hd : d.Prime) (hd' : 3 < d) (hm : 3 ≤ m) (hf : 1 ≤ f)
    (hfm' : f*m = 2*d) (hval : f*(m*(m-1)/2) ≤ d^2) : f = 2 ∧ m = d := by
  have hd5 : 5 ≤ d := by
    by_contra h
    have he : d = 4 := by omega
    exact (by decide : ¬ Nat.Prime 4) (he ▸ hd)
  have hdivdm : d ∣ m := by
    have hx : d ∣ f*m := hfm' ▸ dvd_mul_left _ _
    rcases hd.dvd_mul.mp hx with h | h
    · have hfd := Nat.le_of_dvd (by omega) h
      exfalso
      have := Nat.mul_le_mul hfd hm
      nlinarith
    · exact h
  obtain ⟨j,hj⟩ := hdivdm
  have hfj : f*j = 2 := by
    apply Nat.eq_of_mul_eq_mul_left hd.pos
    calc
      d*(f*j) = f*m := by rw [hj]; ac_rfl
      _ = d*2 := hfm'.trans (mul_comm _ _)
  have hfc : f = 1 ∨ f = 2 := (Nat.dvd_prime Nat.prime_two).mp ⟨j,hfj.symm⟩
  rcases hfc with rfl | rfl
  · exact (no_linear_binary_large_degree (m := m) hd5 (by omega) (by simpa using hval)).elim
  · exact ⟨rfl,by omega⟩

/-- A primitive automorphism prime of period twice the rank already
forces the field-four linear parameters. -/
theorem even_linear_parameters_of_primitive_aut_divisor
    {d m f r : ℕ} (hd : d.Prime) (hd' : 3 < d) (hm : 3 ≤ m) (hf : 1 ≤ f)
    {K : Type} [Group K] [Finite K] (hK : LieModel K .PSL m 2 f)
    (hSp : Nat.card K ∣ Nat.card (StatedSp d (ZMod 2)))
    (hr : IsPrimitivePrimeDivisor r (2*d)) (hAut : r ∣ Nat.card (MulAut K)) :
    f = 2 ∧ m = d := by
  obtain ⟨hfm,hval,period⟩ := even_linear_order_constraints hd' hm hf hK hSp
  obtain ⟨i,hi,hdiv⟩ := period (by omega) hr hAut
  have hbound := Nat.le_of_dvd (Nat.mul_pos (by omega) (by have := Finset.mem_Icc.mp hi; omega)) hdiv
  exact even_linear_parameters_of_full_period hd hd' hm hf
    (le_antisymm hfm (hbound.trans (Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hi).2))) hval

/-- In split rank three the primitive periods at the two nonzero
levels again force exactly the field-four parameters. -/
theorem even_linear_parameters_of_split_primitive_divisors
    {d m f r s : ℕ} (hd : d.Prime) (hd' : 3 < d) (hm : 3 ≤ m) (hf : 1 ≤ f)
    {K : Type} [Group K] [Finite K] (hK : LieModel K .PSL m 2 f)
    (hSp : Nat.card K ∣ Nat.card (StatedSp d (ZMod 2)))
    (hr : IsPrimitivePrimeDivisor r d) (hrAut : r ∣ Nat.card (MulAut K))
    (hs : IsPrimitivePrimeDivisor s (2*(d-1))) (hsAut : s ∣ Nat.card (MulAut K)) :
    f = 2 ∧ m = d := by
  obtain ⟨hfm,hval,period⟩ := even_linear_order_constraints hd' hm hf hK hSp
  obtain ⟨i,hi,hiD⟩ := period le_rfl hr hrAut
  obtain ⟨j,hj,hjD⟩ := period (by omega) hs hsAut
  have hi2 := (Finset.mem_Icc.mp hi).1
  have hj2 := (Finset.mem_Icc.mp hj).1
  have hib := Nat.mul_le_mul_left f (Finset.mem_Icc.mp hi).2
  obtain ⟨a,ha⟩ := hiD
  have ha0 : a ≠ 0 := by
    intro haz
    rw [haz,mul_zero] at ha
    exact (Nat.mul_ne_zero (by omega) (by omega)) ha
  have ha2 : a ≤ 2 := Nat.le_of_mul_le_mul_left
    (by simpa only [ha,mul_comm d 2] using hib.trans hfm) hd.pos
  by_cases haEq : a = 2
  · have heq : f*m = 2*d := by
      rw [ha,haEq,mul_comm d 2] at hib
      omega
    exact even_linear_parameters_of_full_period hd hd' hm hf heq hval
  have haEq' : a = 1 := by omega
  have hfi : f*i = d := by simpa only [haEq',mul_one] using ha
  have hfd : f ∣ d := ⟨i,hfi.symm⟩
  have h3f := Nat.mul_le_mul_left f hm
  have hf1 : f = 1 := ((Nat.dvd_prime hd).mp hfd).resolve_right (by omega)
  subst f
  simp only [one_mul] at hval hjD
  have hjlo := Nat.le_of_dvd (by omega) hjD
  have hd5 : 5 ≤ d := by
    by_contra h
    have he : d = 4 := by omega
    exact (by decide : ¬ Nat.Prime 4) (he ▸ hd)
  exact (no_linear_binary_large_degree hd5 (by have := (Finset.mem_Icc.mp hj).2; omega) hval).elim

/-- The full punctured-space divisor supplies the needed primitive
prime in the transitive case. -/
theorem even_linear_parameters_of_prime_binary_divisors
    {d m f : ℕ} (hd : d.Prime) (hd' : 3 < d) (hm : 3 ≤ m) (hf : 1 ≤ f)
    {K : Type} [Group K] [Finite K] (hK : LieModel K .PSL m 2 f)
    (hSp : Nat.card K ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut : 2^(2*d)-1 ∣ Nat.card (MulAut K)) : f = 2 ∧ m = d := by
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  exact even_linear_parameters_of_primitive_aut_divisor hd hd' hm hf hK hSp hr (hr.dvd.trans hAut)

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- The original prime-rank Pauli action admits no even-field linear
socle of degree at least three except the parameter pair (d,4). -/
theorem actualPauli_prime_simple_socle_even_linear_parameters
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hd : d.Prime) (hd' : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ m f : ℕ, 3 ≤ m → 1 ≤ f → LieModel N .PSL m 2 f → f = 2 ∧ m = d := by
  intro U
  obtain ⟨N,hNorm,hS,hNotComm,_,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hd hd' hm
  refine ⟨N,hNorm,hS,hNotComm,fun m f hm hf hK => ?_⟩
  exact even_linear_parameters_of_prime_binary_divisors hd hd' hm hf hK
    (card_actualPauli_subgroup_dvd_statedSp s L hN N) hAut

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
