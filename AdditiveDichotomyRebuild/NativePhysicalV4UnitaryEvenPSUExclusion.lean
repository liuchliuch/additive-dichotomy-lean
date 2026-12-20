import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryDyadicOrder
import CFSG.Adapters.LieModelUnitaryOuter
import CFSG.ClassicalGroups.UnitaryFlag.OrderSylow

/-! The maximal odd factor in an even-unitary order is incompatible with
the full binary primitive period at dyadic transitive width. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativePauliTransitiveCore Module
open NativeCentralFittingResidualSocle NativeSocleSimpleFactorsProduct
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag CFSG.ClassicalGroups.UnitaryFlag
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open CFSG.Timmesfeld
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private def unitaryFactor (q i : ℕ) : ℕ :=
  if Even i then q^i-1 else q^i+1

private theorem card_even_psu_mul {N : Type} [Group N] {n f : ℕ}
    (h : LieModel N .PSU n 2 f) (hn : 3 ≤ n) :
    Nat.card N * Nat.gcd n (2^f+1) =
      (2^f)^(n*(n-1)/2) * ∏ i ∈ Finset.Icc 2 n, unitaryFactor (2^f) i := by
  obtain ⟨-,K,fieldK,finiteK,hK,⟨e⟩⟩ := h.statedClassicalModel_of_ne_zero (by omega)
  let : Field K := fieldK
  let : Finite K := finiteK
  obtain ⟨-,hf,-,-⟩ := h.admissible
  have hU : UnitaryFieldData 2 f K := ⟨Nat.prime_two,hf,by rw [hK,← pow_mul,mul_comm]⟩
  obtain ⟨r, ε, hε, rfl⟩ : ∃ r ε, ε ≤ 1 ∧ n = 2*r+ε :=
    ⟨n/2,n%2,by omega,by omega⟩
  obtain ⟨R,hR⟩ := exists_isHypTransport hU (r := r) (ε := ε)
  let e' := e.trans ((hypProjTransport hU hR).trans (unitaryPSUEquiv hU (by omega))).symm
  rw [Nat.card_congr e'.toEquiv,← card_hypScalars (r := r) (ε := ε) hU (by omega),
    card_hypPSU_mul]
  apply Int.ofNat_injective
  change (Nat.card (hypSU hU r ε) : ℤ) = ((_ : ℕ) : ℤ)
  rw [(unitary_order_and_Sylow hU (by omega : 1 ≤ r) hε).2.2.2.2.2.1]
  push_cast
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : Even i
  · rw [unitaryFactor,ite_eq_left hi,hi.neg_one_pow,Nat.cast_sub (Nat.one_le_pow _ _ Nat.one_le_two_pow)]
    norm_num
  · rw [unitaryFactor,ite_eq_right hi,(Nat.not_even_iff_odd.mp hi).neg_one_pow,Nat.cast_add]
    push_cast
    ring

/-- A characteristic-two PSU model with a full primitive binary
automorphism period cannot embed at dyadic logical half-dimension. -/
theorem no_even_psu_of_full_dyadic_primitive {N : Type} [Group N] [Finite N]
    {d n f r : ℕ} (hd : 16 ≤ d) (hpow : ∃ a : ℕ, d = 2^a)
    (h : LieModel N .PSU n 2 f) (hr : IsPrimitivePrimeDivisor r (2*d))
    (hAut : r ∣ Nat.card (MulAut N)) (ρ : N →* HyperbolicLinear d)
    (hρ : Function.Injective ρ) : False := by
  obtain ⟨-,hf,hn,hs⟩ := h.admissible
  have hsmall : ¬ (n = 3 ∧ 2^f = 2) := fun he => hs (Prod.ext he.1 he.2)
  set m := if Even n then n-1 else n with hmdef
  have hm : 3 ≤ m ∧ m ≤ n ∧ n ≤ m+1 ∧ Odd m := by
    by_cases he : Even n
    · rw [hmdef,ite_eq_left he]
      obtain ⟨z,hz⟩ := he
      exact ⟨by omega,by omega,by omega,⟨z-1,by omega⟩⟩
    · rw [hmdef,ite_eq_right he]
      exact ⟨hn,le_rfl,by omega,Nat.not_even_iff_odd.mp he⟩
  obtain ⟨hm3,hmn,hnm,hmo⟩ := hm
  have hOddLe {i : ℕ} (hi : i ≤ n) (hoi : Odd i) : i ≤ m := by
    by_cases he : Even n
    · rw [hmdef,ite_eq_left he]
      have hne : i ≠ n := fun e => (Nat.not_even_iff_odd.mpr hoi) (e ▸ he)
      omega
    · simpa [hmdef,he] using hi
  have hfm : f*m ≤ d := by
    by_contra! hlarge
    have hpos : 0 < f*m := by omega
    obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := 2*(f*m)) (by omega) (by omega)
    have hPlus : q ∣ 2^(f*m)+1 := (hq.dvd_add_one_iff (by omega) (f*m)).mpr
      ⟨dvd_rfl,Nat.not_dvd_of_pos_of_lt hpos (by omega)⟩
    have hDenom : ¬ q ∣ Nat.gcd n (2^f+1) := by
      intro hqD
      have hh := ((hq.dvd_add_one_iff (by omega) f).mp
        (hqD.trans (Nat.gcd_dvd_right _ _))).1
      have hle := Nat.le_of_dvd (by omega : 0 < 2*f) hh
      have h3 := Nat.mul_le_mul_left f hm3
      omega
    have hqNum : q ∣ Nat.card N * Nat.gcd n (2^f+1) := by
      rw [card_even_psu_mul h hn]
      apply dvd_mul_of_dvd_right _ _
      apply dvd_trans _ (Finset.dvd_prod_of_mem (unitaryFactor (2^f))
        (Finset.mem_Icc.mpr ⟨by omega,hmn⟩))
      simpa [unitaryFactor,Nat.not_even_iff_odd.mpr hmo,← pow_mul] using hPlus
    have hle := primitive_order_period_le_binary_dimension (by omega) hq
      ((hq.prime.dvd_mul.mp hqNum).resolve_right hDenom) ρ hρ
    omega
  have hfbd : f ≤ d := (Nat.le_mul_of_pos_right _ (by omega : 0 < m)).trans hfm
  have hmbd : m ≤ d := (Nat.le_mul_of_pos_left _ (by omega : 0 < f)).trans hfm
  have hfn : f*n < 2*d := by
    have hle := Nat.mul_le_mul_left f hnm
    have h3 := Nat.mul_le_mul_left f hm3
    simp only [Nat.mul_add,mul_one] at hle
    omega
  have hlt := primitive_prime_gt_binary_dimension (by omega : 0 < d) hr
  have hDpos : 0 < Nat.gcd n (2^f+1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hDle : Nat.gcd n (2^f+1) ≤ n := Nat.gcd_le_left _ (by omega)
  have hrOut : ¬ r ∣ Nat.card (Outer N) := by
    rw [h.card_outer_psu hn hsmall]
    intro hh
    rcases hr.prime.dvd_mul.mp hh with hb | hg
    · rcases hr.prime.dvd_mul.mp hb with hb | hrf
      · exact (hr.ne_two (by omega)) ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp hb)
      · exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < f) (by omega : f < r)) hrf
    · exact (Nat.not_dvd_of_pos_of_lt hDpos (by omega)) hg
  have hrN := outer_prime_in_group hr.prime hrOut hAut
  have hrNum := dvd_mul_of_dvd_left hrN (Nat.gcd n (2^f+1))
  rw [card_even_psu_mul h hn] at hrNum
  have hrProd := (hr.prime.dvd_mul.mp hrNum).resolve_left (fun hh =>
    hr.ne_two (by omega) ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
      (hr.prime.dvd_of_dvd_pow (hr.prime.dvd_of_dvd_pow hh))))
  obtain ⟨i,hi,hri⟩ := (hr.prime.prime.dvd_finsetProd_iff _).mp hrProd
  obtain ⟨hi2,hin⟩ := Finset.mem_Icc.mp hi
  have hiPos : 0 < f*i := Nat.mul_pos (by omega) (by omega)
  by_cases he : Even i
  · rw [unitaryFactor,ite_eq_left he,← pow_mul] at hri
    have hPer := (hr.dvd_sub_one_iff (by omega) (f*i)).mp hri
    have hlo := Nat.le_of_dvd hiPos hPer
    have hhi := Nat.mul_le_mul_left f hin
    omega
  · rw [unitaryFactor,ite_eq_right he,← pow_mul] at hri
    have hiodd := Nat.not_even_iff_odd.mp he
    have hPer := ((hr.dvd_add_one_iff (by omega) (f*i)).mp hri).1
    have hdvd : d ∣ f*i := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hPer
    have hLo := Nat.le_of_dvd hiPos hdvd
    have hHi := Nat.mul_le_mul_left f (hOddLe hin hiodd)
    have heq : d = f*i := by omega
    obtain ⟨a,ha⟩ := hpow
    have hiD : i ∣ 2^a := ⟨f,ha.symm.trans (heq.trans (Nat.mul_comm f i))⟩
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hiD
    have hk0 : k ≠ 0 := by
      intro hz
      rw [hz,pow_zero] at hk
      omega
    have hEven : Even ((2:ℕ)^k) := (Nat.even_pow' hk0).mpr even_two
    exact he (hk.symm ▸ hEven)

/-- An actual simple factor of the dyadic transitive quotient cannot
belong to the characteristic-two unitary family. -/
theorem no_even_psu_factor_of_transitive_dyadic {d : ℕ} (hd : 16 ≤ d)
    (hpow : ∃ a : ℕ, d = 2^a)
    (Q : Subgroup (HyperbolicLinear d))
    (hTrans : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [Group.IsPerfect N] (hmin : MinimalNormal N)
    (i : Factor N) (n f : ℕ) : ¬ LieModel i.val .PSU n 2 f := by
  intro hm
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  obtain ⟨q,hq,g,hg⟩ := exists_primitive_period_element_of_transitive (by omega) Q hTrans
  have hF := factorization_of_perfect_minimal_normal N hmin
  have hA := primitive_period_divides_factor_aut (by omega) hq Q N hF g hg i
  let ρ := Q.subtype.comp (N.subtype.comp i.val.subtype)
  have hρ : Function.Injective ρ :=
    Q.subtype_injective.comp (N.subtype_injective.comp i.val.subtype_injective)
  exact no_even_psu_of_full_dyadic_primitive hd hpow hm hq hA ρ hρ

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
