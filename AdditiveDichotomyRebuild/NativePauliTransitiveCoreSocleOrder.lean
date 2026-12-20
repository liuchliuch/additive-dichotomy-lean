import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSimpleSocle

/-! Transitivity transfers the full punctured-space divisor to the
automorphism group of the actual simple socle. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- The original action supplies the order divisor required of any
candidate finite simple socle. -/
theorem actualPauli_prime_simple_socle_aut_order
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, ∃ hn : N.Normal, IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      Function.Injective (@MulAut.conjNormal U _ N hn) ∧ 2^(2*d)-1 ∣ Nat.card (MulAut N) := by
  intro U
  obtain ⟨N,hn,hs,hna,hfaith⟩ := actualPauli_prime_simple_socle s L hN hperm hp hd hm
  let X := {x : Additive P // x ≠ 0}
  let : MulAction U X :=
    { smul := fun g x => ⟨g.val.val x.val, fun h => x.property
        (g.val.toLinearEquiv.injective (h.trans (map_zero g.val.val).symm))⟩
      one_smul _ := Subtype.ext rfl
      mul_smul _ _ _ := Subtype.ext rfl }
  let : MulAction.IsPretransitive U X := ⟨fun x y => by
    obtain ⟨g,hg⟩ := actualPauli_nonzero_transitive_of_moment_two s L hN hm
      x.val y.val x.property y.property
    exact ⟨g,Subtype.ext hg⟩⟩
  let : N.Normal := hn
  have hV := physical_label_dimension s
  let : Nontrivial (Additive P) := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : Additive P)
  let a : X := ⟨x,hx⟩
  have hi := MulAction.index_stabilizer_of_transitive U a
  have hcard := (MulAction.stabilizer U a).index_dvd_card
  rw [hi,card_nonzero_binary_space hV] at hcard
  exact ⟨N,hn,hs,hna,hfaith,hcard.trans (Subgroup.card_dvd_of_injective _ hfaith)⟩

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
