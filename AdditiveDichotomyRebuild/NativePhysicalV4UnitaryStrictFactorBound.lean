import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryFactorBound
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinear
import CFSG.LocalAnalysis.ComponentInitial.TwoPrimeSolvable

/-! A nonabelian simple factor contains a prime other than two and
three. Its binary primitive order yields the strict factor-count bound
needed by the full-width physical alternating group. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativeSocleSimpleFactors NativeSocleSimpleFactorsProduct
open NativePauliTransitiveCore Module CFSG.Timmesfeld.Bang
open CFSG.PreuniquenessRankFour.Helpers

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem exists_factor_prime_gt_three {S : Type} [Group S] [Finite S]
    [IsSimpleGroup S] (hna : ¬ IsMulCommutative S) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ Nat.card S := by
  by_contra! hnone
  have hsub : (Nat.card S).primeFactors ⊆ ({2,3} : Finset ℕ) := by
    intro q hq
    have hqprime := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq₁ := hqprime.two_le
    have hq₂ : q ≤ 3 := by
      by_contra! hqgt
      exact hnone q hqprime hqgt hqd
    have h : q = 2 ∨ q = 3 := by omega
    rcases h with rfl | rfl <;> simp
  have hc : (Nat.card S).primeFactors.card ≤ 2 :=
    (Finset.card_le_card hsub).trans (by decide)
  let : Group.IsSolvable S := CFSG.LocalAnalysis.ComponentInitial.isSolvable_of_card_primeFactors_le_two hc
  exact hna (IsMulCommutative.of_comm (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance))

private def factorPrimeEmbedding {S : Type} [Group S] {p : ℕ} (x : S)
    (hx : orderOf x = p) : Multiplicative (ZMod p) →* S :=
  let e : Multiplicative (ZMod p) ≃* Subgroup.zpowers x := by
    have hc : Nat.card (Subgroup.zpowers x) = p := by rw [Nat.card_zpowers,hx]
    rw [← hc]
    exact zmodCyclicMulEquiv (Subgroup.isCyclic_zpowers x)
  (Subgroup.zpowers x).subtype.comp e.toMonoidHom

private theorem factorPrimeEmbedding_injective {S : Type} [Group S] {p : ℕ} (x : S)
    (hx : orderOf x = p) : Function.Injective (factorPrimeEmbedding x hx) :=
  Subtype.val_injective.comp (MulEquiv.injective _)

/-- The actual simple factors of a binary subgroup of half-dimension
`d>0` number strictly less than `d`. -/
theorem simple_factor_count_lt_binary_half {H : Type} [Group H] [Finite H] {d : ℕ}
    (hd : 0 < d) (hF : Factorization H)
    (ρ : H →* HyperbolicLinear d) (hρ : Function.Injective ρ) :
    Fintype.card (Factor H) < d := by
  classical
  obtain ⟨⟨i₀⟩,hs,hisom,⟨e⟩⟩ := hF
  let : IsSimpleGroup i₀.val := (hs i₀).2.1
  obtain ⟨p,hPrime,hp3,hpd⟩ := exists_factor_prime_gt_three (hs i₀).2.2
  let : Fact p.Prime := ⟨hPrime⟩
  have hOdd : p ≠ 2 := by omega
  have hOrd : 3 ≤ orderOf (2 : ZMod p) := by
    have h₂ := binary_prime_order_at_least_two p hOdd
    by_contra! h
    have he : orderOf (2 : ZMod p) = 2 := by omega
    have hpw : (2 : ZMod p)^2 = 1 := by rw [← he]; exact pow_orderOf_eq_one _
    have hpD := (dvd_two_pow_sub_one_iff 2).mpr hpw
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < (2:ℕ)^2-1) (by omega)) hpD
  have hpi (i : Factor H) : p ∣ Nat.card i.val := by
    obtain ⟨eᵢ⟩ := hisom i i₀
    rwa [Nat.card_congr eᵢ.toEquiv]
  choose x hx using fun i : Factor H => exists_prime_orderOf_dvd_card' (G := i.val) p (hpi i)
  let A := Factor H → Multiplicative (ZMod p)
  let f : A →* ((i : Factor H) → i.val) :=
    MonoidHom.pi fun i => (factorPrimeEmbedding (x i) (hx i)).comp
      (Pi.evalMonoidHom (fun _ => Multiplicative (ZMod p)) i)
  have hf : Function.Injective f := fun a b h => funext fun i =>
    factorPrimeEmbedding_injective (x i) (hx i) (congrFun h i)
  let ρ' := ρ.comp (e.toMonoidHom.comp f)
  let : Finite (HyperbolicSpace d) := Module.finite_of_finite (ZMod 2)
  have hcard : Nat.card A = p ^ Fintype.card (Factor H) := by
    change Nat.card (Factor H → Multiplicative (ZMod p)) = _
    rw [Nat.card_fun,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod,Nat.card_eq_fintype_card]
  have hPow (a : A) : a^p = 1 := by
    funext i
    change ((a i)^p : Multiplicative (ZMod p)) = 1
    apply Multiplicative.toAdd.injective
    change p • (a i).toAdd = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have hBound := faithful_binary_elementary_linear_action_order_dimension_bound p _ hOdd hcard hPow ρ'
    (hρ.comp (e.injective.comp hf))
  have hDim : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  have hb := (Nat.mul_le_mul_right (Fintype.card (Factor H)) hOrd).trans hBound
  omega

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
