import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSocleOrder
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddSporadic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddTits

/-! The literal transitivity divisor excludes the sporadic catalogue and
the fixed Tits model at sufficiently large prime Pauli rank. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativeParityPrimeCore
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsDefiningMatrixBound
  titsProjectiveOrderBound card_tits_socle_le)
open CFSG.Blueprint
open CFSG.Blueprint.NativeSporadic

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The automorphism order of any finite sporadic model is bounded by
the same finite constant used for the projective fourth-moment exclusions. -/
theorem autOrder_le_sporadic_bound {N : Type} [Group N] [Finite N]
    (h : SporadicRep N) : Nat.card (MulAut N) ≤ sporadicProjectiveOrderBound := by
  classical
  obtain ⟨s,⟨e⟩⟩ := h
  rw [Nat.card_congr (MulAut.congr e).toEquiv]
  unfold sporadicProjectiveOrderBound
  exact Finset.single_le_sum (f := fun t : TauCeti.SporadicName => Nat.card (MulAut (Carrier t)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

private theorem impossible_transitive_order {d a B : ℕ}
    (ha : 0 < a) (hb : a ≤ B) (hlarge : B < d)
    (hdiv : 2^(2*d)-1 ∣ a) : False := by
  have hd := Nat.le_of_dvd ha hdiv
  have hpow := Nat.lt_two_pow_self (n := 2*d)
  omega

/-- The transitive binary action forces a strictly larger automorphism
order than that of any group in the sporadic catalogue. -/
theorem no_sporadic_of_autOrder_divisor {N : Type} [Group N] [Finite N] {d : ℕ}
    (hlarge : sporadicProjectiveOrderBound < d)
    (hAut : 2^(2*d)-1 ∣ Nat.card (MulAut N)) : ¬ SporadicRep N := by
  intro h
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  exact impossible_transitive_order Nat.card_pos (autOrder_le_sporadic_bound h) hlarge hAut

/-- The automorphism group of the Tits defining model has a uniform
cardinality bound. -/
theorem autOrder_le_tits_bound {N : Type} [Group N] [Finite N] {p f : ℕ}
    (hmodel : ReeTitsModel N .Tits p f) : Nat.card (MulAut N) ≤ titsProjectiveOrderBound := by
  let e : N ↪ Fin titsDefiningMatrixBound :=
    (Nat.equivFinOfCardPos (Nat.card_pos (α := N)).ne').toEmbedding.trans
      (Fin.castLEEmb (card_tits_socle_le hmodel))
  let a (g : MulAut N) : Fin titsDefiningMatrixBound → Fin titsDefiningMatrixBound :=
    Function.extend e (fun x => e (g x)) id
  have ha : Function.Injective a := by
    intro g h hag
    refine DFunLike.ext g h fun x => e.injective ?_
    simpa only [a, e.injective.extend_apply] using congrFun hag (e x)
  exact Nat.card_le_card_of_injective a ha

/-- The fixed Tits group satisfies the same order obstruction using the
size of its actual defining matrix model. -/
theorem no_tits_of_autOrder_divisor {N : Type} [Group N] [Finite N] {d : ℕ}
    (hlarge : titsProjectiveOrderBound < d)
    (hAut : 2^(2*d)-1 ∣ Nat.card (MulAut N)) {n p f : ℕ} :
    ¬ LieModel N .Tits n p f := by
  intro h
  have hmodel : ReeTitsModel N .Tits p f := by
    rcases h with hc | hchev | hree | hsuz
    · exact False.elim ((by decide : CFSG.Open.StatedLieTag.Tits ∉ classicalTags) hc.1)
    · exact False.elim ((by decide : CFSG.Open.StatedLieTag.Tits ∉ chevalleyExceptionalTags) hchev.2.1)
    · exact hree.2.2
    · exact False.elim ((by decide : CFSG.Open.StatedLieTag.Tits ≠ .twistedB2) hsuz.2.1)
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  exact impossible_transitive_order Nat.card_pos (autOrder_le_tits_bound hmodel) hlarge hAut

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)]
  {d : ℕ} {b : Bit}

/-- Exclude every concrete sporadic socle from the original prime-rank
fourth-moment-two Pauli quotient once its rank exceeds the fixed cutoff. -/
theorem actualPauli_prime_simple_socle_no_sporadic
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hp : d.Prime) (hd : 3 < d) (hlarge : sporadicProjectiveOrderBound < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ¬ SporadicRep N := by
  intro U
  obtain ⟨N,hn,hs,hnot,_,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  exact ⟨N,hn,hs,hnot,no_sporadic_of_autOrder_divisor hlarge hAut⟩

/-- Both fixed catalogues are absent from the same actual normal simple
subgroup of the prime-rank transitive Pauli action. -/
theorem actualPauli_prime_simple_socle_no_fixed_models
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hlarge : max sporadicProjectiveOrderBound titsProjectiveOrderBound < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ¬ SporadicRep N ∧ ∀ n p f : ℕ, ¬ LieModel N .Tits n p f := by
  intro U
  obtain ⟨N,hn,hs,hnot,_,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  obtain ⟨hSpor,hTits⟩ := max_lt_iff.mp hlarge
  exact ⟨N,hn,hs,hnot,no_sporadic_of_autOrder_divisor hSpor hAut,
    fun _ _ _ => no_tits_of_autOrder_divisor hTits hAut⟩

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
