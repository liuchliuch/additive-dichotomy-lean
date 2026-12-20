import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicExceptional
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEvenLinear
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEvenSymplectic

/-! The two actual split orbit periods determine the remaining linear
and symplectic parameters at dyadic half-rank. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module NativeBinaryGLCocycle NativePauliTransitiveCore NativeParitySubdirect
open CFSG.Blueprint CFSG.Open CFSG.Timmesfeld
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.LocalAnalysis.ComponentInitial CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- In degree at least three the split periods force field four and a
linear degree equal to the half-rank or one below it. -/
theorem even_linear_parameters_of_split_period_pair
    {N : Type} [Group N] [Finite N] {d m f r s : ℕ}
    (hd : 16 ≤ d) (hm : 3 ≤ m) (h : LieModel N .PSL m 2 f)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hrA : r ∣ Nat.card (MulAut N))
    (hs : IsPrimitivePrimeDivisor s d) (hsA : s ∣ Nat.card (MulAut N)) :
    f = 2 ∧ (m = d-1 ∨ m = d) := by
  have hf := h.admissible.2.1
  obtain ⟨hfm,h₂,period⟩ := even_linear_order_constraints (by omega) hm hf h hSp
  obtain ⟨i,hi,hrI⟩ := period (by omega) hr hrA
  obtain ⟨j,hj,hsJ⟩ := period le_rfl hs hsA
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
  have hiB := (Nat.mul_le_mul_left f hi₂).trans hfm
  have hjB := (Nat.mul_le_mul_left f hj₂).trans hfm
  have hfD := field_dvd_two_of_split_period_pair (by omega) hf (by omega) (by omega)
    hiB hjB hrI hsJ
  rcases (Nat.dvd_prime Nat.prime_two).mp hfD with rfl | rfl
  · simp only [one_mul] at hrI h₂
    have hiL := Nat.le_of_dvd (by omega : 0 < i) hrI
    exact (no_linear_binary_large_degree (by omega) (by omega) h₂).elim
  · have hiL := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 2) (by omega : 0 < i)) hrI
    have hiM := Nat.mul_le_mul_left 2 hi₂
    exact ⟨rfl,by omega⟩

private theorem symplectic_period_divides_even_torus
    {N K : Type} [Group N] [Finite N] [Field K] [Finite K] [CharP K 2]
    {d a f q e : ℕ} (hd : 3 < d) (ha : 2 ≤ a) (hf : 1 ≤ f)
    (hK : Nat.card K = 2^f) (haf : a*f ≤ d)
    (model : N ≃* StatedProj (StatedSp a K))
    (he : d ≤ e) (hq : IsPrimitivePrimeDivisor q e)
    (hqAut : q ∣ Nat.card (MulAut N)) :
    ∃ i ∈ Finset.Icc 1 a, e ∣ f*(2*i) := by
  let : Fact q.Prime := ⟨hq.prime⟩
  have hq2 := hq.ne_two (by omega)
  have hcast : (2:ZMod q) ≠ 0 := fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have ho := ZMod.orderOf_dvd_card_sub_one hcast
  rw [primitive_binary_order (by omega) hq] at ho
  have hqpos := hq.prime.two_le
  have hqL := Nat.le_of_dvd (by omega : 0 < q-1) ho
  have h₂f := (Nat.mul_le_mul_right f ha).trans haf
  have hout : Nat.card (Outer N) ∣ 2*f := by
    rw [Nat.card_congr (equivalence model).toEquiv]
    have h := (SymplecticHigher.outer_card_dvd Nat.prime_two hf hK ha).1
    rw [two_gcd_binary_factor hf,mul_one] at h
    exact h
  have hqN := outer_prime_in_group hq.prime (fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2*f) (by omega) (h.trans hout)) hqAut
  let eN := model.trans (statedSpEquivProjectiveOfCharTwo (K := K) a).symm
  rw [Nat.card_congr eN.toEquiv,card_statedSp,hK,← pow_mul] at hqN
  have hprod := (hq.prime.dvd_mul.mp hqN).resolve_left fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp (hq.prime.dvd_of_dvd_pow h))
  obtain ⟨i,hi,hiD⟩ := ((Nat.prime_iff.mp hq.prime).dvd_finsetProd_iff _).mp hprod
  rw [← pow_mul] at hiD
  exact ⟨i,hi,(hq.dvd_sub_one_iff (by omega) _).mp hiD⟩

/-- The symplectic candidate is binary and its rank is the actual
half-rank or one below it. -/
theorem even_symplectic_parameters_of_split_dyadic_pair
    {N K V : Type} [Group N] [Finite N] [Field K] [Finite K] [CharP K 2]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {d a f r s j : ℕ} (hd : 16 ≤ d) (hPow : d = 2^(j+1))
    (ha : 2 ≤ a) (hf : 1 ≤ f) (hK : Nat.card K = 2^f)
    (model : N ≃* StatedProj (StatedSp a K))
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ)
    (hV : finrank (ZMod 2) V = 2*d)
    (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hrA : r ∣ Nat.card (MulAut N))
    (hs : IsPrimitivePrimeDivisor s d) (hsA : s ∣ Nat.card (MulAut N)) :
    f = 1 ∧ (a = d-1 ∨ a = d) := by
  let eN := model.trans (statedSpEquivProjectiveOfCharTwo (K := K) a).symm
  have haf := symplectic_product_rank_le_of_faithful hK (by omega)
    (ρ.comp eN.symm.toMonoidHom) (hρ.comp eN.symm.injective) hV
  obtain ⟨i,hi,hrI⟩ := symplectic_period_divides_even_torus (by omega : 3 < d)
    ha hf hK haf model (by omega) hr hrA
  obtain ⟨l,hl,hsL⟩ := symplectic_period_divides_even_torus (by omega : 3 < d)
    ha hf hK haf model le_rfl hs hsA
  have hi₁ := (Finset.mem_Icc.mp hi).1
  have hl₁ := (Finset.mem_Icc.mp hl).1
  have hbound (m : ℕ) (hm : m ≤ a) : f*(2*m) ≤ 2*d := by
    have hfm := Nat.mul_le_mul_left f hm
    calc
      f*(2*m) = 2*(f*m) := by ac_rfl
      _ ≤ 2*(a*f) := Nat.mul_le_mul_left 2 (by simpa only [Nat.mul_comm a f] using hfm)
      _ ≤ 2*d := Nat.mul_le_mul_left 2 haf
  have hfD := field_dvd_two_of_split_period_pair (by omega) hf (by omega) (by omega)
    (hbound i (Finset.mem_Icc.mp hi).2) (hbound l (Finset.mem_Icc.mp hl).2) hrI hsL
  have hEvenD : Even d := ⟨2^j,by rw [hPow,pow_succ]; ring⟩
  have hiL := Nat.le_of_dvd (Nat.mul_pos hf (by omega : 0 < 2*i)) hrI
  have hiU := hbound i (Finset.mem_Icc.mp hi).2
  obtain ⟨b,hb⟩ := hrI
  have hbi : b = 1 := by
    have hb0 : b ≠ 0 := by
      intro h
      rw [h,mul_zero] at hb
      exact (Nat.mul_pos hf (by omega : 0 < 2*i)).ne' hb
    by_contra hne
    have hle := Nat.mul_le_mul_left (2*(d-1)) (by omega : 2 ≤ b)
    rw [← hb,Nat.mul_two] at hle
    omega
  rw [hbi,mul_one] at hb
  rcases (Nat.dvd_prime Nat.prime_two).mp hfD with rfl | rfl
  · simp only [one_mul] at haf hb
    exact ⟨rfl,by have := (Finset.mem_Icc.mp hi).2; omega⟩
  · obtain ⟨b,hb'⟩ := hEvenD
    omega

/-- The full-rank binary symplectic candidate cannot preserve the
original quadratic form. The only remaining symplectic model is one
rank below the physical half-dimension. -/
theorem split_dyadic_symplectic_is_lower_binary
    {d a f j : ℕ} (hd : 16 ≤ d) (hPow : d = 2^(j+1))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3)
    (model : LieModel N .PSp a 2 f) : a = d-1 ∧ f = 1 := by
  classical
  obtain ⟨⟨r,hr,hrA⟩,⟨s,hs,hsA⟩⟩ := split_rank_three_primitive_pair_aut_of_small_ker hd A hA Q hO hT N hC
  obtain ⟨-,hf,ha,-⟩ := model.admissible
  obtain ⟨-,K,hKfield,hKfin,hK,⟨E⟩⟩ := model.statedClassicalModel_of_ne_zero (by omega)
  let : Field K := hKfield
  let : Finite K := hKfin
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two hf hK
  let ρ := Q.subtype.comp N.subtype
  have hρ := Q.subtype_injective.comp N.subtype_injective
  have hdim : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  obtain ⟨rfl,hRank⟩ := even_symplectic_parameters_of_split_dyadic_pair hd hPow ha hf hK E ρ hρ hdim
    hr hrA hs hsA
  rcases hRank with h | hFull
  · exact ⟨h,rfl⟩
  subst a
  exfalso
  let : Fintype K := Fintype.ofFinite K
  let φ : K ≃+* ZMod 2 := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_zmod,hK]
    decide)
  have eN := E.trans ((statedSpEquivProjectiveOfCharTwo (K := K) d).symm.trans
    (BinarySymplecticSix.statedSpCongr φ d))
  have hStd : IsStdSpace true A (d-1+1) := by rwa [show d-1+1=d by omega]
  obtain ⟨⟨x,hx,hAx⟩,_⟩ := exists_quadratic_level_witnesses (by omega : 1 ≤ d-1) hStd
  have hNondeg : (QuadraticMap.polarBilin A).Nondegenerate := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    exact standard_quadratic_nondegenerate (by omega : 1 ≤ k) hA
  exact no_full_symplectic_subgroup_of_quadratic_level hdim A
    hNondeg x hx hAx Q hO N (Nat.card_congr eN.toEquiv)


end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
