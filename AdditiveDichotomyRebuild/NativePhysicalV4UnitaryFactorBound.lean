import AdditiveDichotomyRebuild.NativeBinaryGLCocycleSwap
import AdditiveDichotomyRebuild.NativeSocleSimpleFactors
import AdditiveDichotomyRebuild.NativeResidualTensorFactorsPermutation
import CFSG.LocalAnalysis.PreuniquenessRankFour.BinaryRank

/-! A product of conjugate nonabelian simple factors in the actual
binary Pauli action has at most half the binary dimension many factors. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativeSocleSimpleFactors NativeSocleSimpleFactorsProduct
open NativeResidualTensorFactorsPermutation Module
open CFSG.PreuniquenessRankFour.Helpers

noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private theorem odd_prime_dvd_card_of_nonabelian_simple {S : Type} [Group S] [Finite S]
    [IsSimpleGroup S] (hna : ¬ IsMulCommutative S) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ Nat.card S := by
  have hp : Group.IsPerfect S := Group.isPerfect_def.mpr
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator S)).resolve_left
      fun h => hna ((commutator_eq_bot_iff S).mp h))
  let : Group.IsPerfect S := hp
  let : Nontrivial S := IsSimpleGroup.toNontrivial
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra! hn
  have h₂ : IsPGroup 2 S := (IsPGroup.iff_card).mpr
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (by
      intro p hpp hpd
      by_contra hp₂
      exact hn p hpp hp₂ hpd)⟩
  exact Group.IsPerfect.not_isSolvable S (by
    let : Group.IsNilpotent S := h₂.isNilpotent
    infer_instance)

private def primeCyclicEmbedding {S : Type} [Group S] {p : ℕ} (x : S)
    (hx : orderOf x = p) : Multiplicative (ZMod p) →* S :=
  let e : Multiplicative (ZMod p) ≃* Subgroup.zpowers x := by
    have hc : Nat.card (Subgroup.zpowers x) = p := by rw [Nat.card_zpowers,hx]
    rw [← hc]
    exact zmodCyclicMulEquiv (Subgroup.isCyclic_zpowers x)
  (Subgroup.zpowers x).subtype.comp e.toMonoidHom

private theorem primeCyclicEmbedding_injective {S : Type} [Group S] {p : ℕ} (x : S)
    (hx : orderOf x = p) : Function.Injective (primeCyclicEmbedding x hx) :=
  Subtype.val_injective.comp (MulEquiv.injective _)

/-- Choose a cyclic subgroup of the same odd prime order in each
isomorphic simple factor. Their product acts faithfully on the binary
space of dimension `2 * d`, so there are at most `d` factors. -/
theorem simple_factor_count_le_binary_half {H : Type} [Group H] [Finite H] {d : ℕ}
    (hF : Factorization H) (ρ : H →* HyperbolicLinear d) (hρ : Function.Injective ρ) :
    Fintype.card (Factor H) ≤ d := by
  classical
  obtain ⟨⟨i₀⟩,hs,hisom,⟨e⟩⟩ := hF
  let : IsSimpleGroup i₀.val := (hs i₀).2.1
  obtain ⟨p,hPrime,hOdd,hpd⟩ := odd_prime_dvd_card_of_nonabelian_simple (hs i₀).2.2
  let : Fact p.Prime := ⟨hPrime⟩
  have hpi (i : Factor H) : p ∣ Nat.card i.val := by
    obtain ⟨eᵢ⟩ := hisom i i₀
    rwa [Nat.card_congr eᵢ.toEquiv]
  choose x hx using fun i : Factor H => exists_prime_orderOf_dvd_card' (G := i.val) p (hpi i)
  let A := Factor H → Multiplicative (ZMod p)
  let f : A →* ((i : Factor H) → i.val) :=
    MonoidHom.pi fun i => (primeCyclicEmbedding (x i) (hx i)).comp
      (Pi.evalMonoidHom (fun _ => Multiplicative (ZMod p)) i)
  have hf : Function.Injective f := fun a b h => funext fun i =>
    primeCyclicEmbedding_injective (x i) (hx i) (congrFun h i)
  let ρ' := ρ.comp (e.toMonoidHom.comp f)
  let : Finite (HyperbolicSpace d) := Module.finite_of_finite (ZMod 2)
  have hcard : Nat.card A = p ^ Fintype.card (Factor H) := by
    change Nat.card (Factor H → Multiplicative (ZMod p)) = _
    rw [Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_eq_fintype_card]
  have hPow (a : A) : a^p = 1 := by
    funext i
    change ((a i)^p : Multiplicative (ZMod p)) = 1
    apply Multiplicative.toAdd.injective
    change p • (a i).toAdd = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have hBound := faithful_binary_elementary_linear_action_dimension_bound p _ hOdd hcard hPow ρ'
    (hρ.comp (e.injective.comp hf))
  have hDim : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  omega

/-- The canonical action on intrinsic factors is a homomorphism. -/
def factorPermutationHom (H : Type*) [Group H] : MulAut H →* Equiv.Perm (Factor H) where
  toFun := factorPermutation
  map_one' := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    change i.val.map (MonoidHom.id H) = i.val
    exact Subgroup.map_id i.val
  map_mul' a b := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    change i.val.map (a*b).toMonoidHom = (i.val.map b.toMonoidHom).map a.toMonoidHom
    rw [Subgroup.map_map]
    rfl

/-- Any prime order larger than the number of actual simple factors
acts trivially on that finite set of factors. -/
theorem factorPermutation_eq_one_of_large_prime {H : Type} [Group H] [Finite H]
    {q : ℕ} [Fact q.Prime] (hq : Fintype.card (Factor H) < q)
    (g : MulAut H) (hg : g^q = 1) : factorPermutation g = 1 := by
  classical
  by_contra h
  let P := factorPermutationHom H
  have hPow : (P g)^q = 1 := by rw [← map_pow,hg,map_one]
  have hOrder : orderOf (P g) = q := orderOf_eq_prime hPow h
  have hDvd := hOrder ▸ orderOf_dvd_natCard (P g)
  rw [Nat.card_eq_fintype_card,Fintype.card_perm] at hDvd
  exact (not_le_of_gt hq) ((Fact.out : q.Prime).dvd_factorial.mp hDvd)

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
