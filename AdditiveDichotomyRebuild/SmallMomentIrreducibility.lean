import AdditiveDichotomyRebuild.FiniteMomentCommutant

/-!
# Irreducibility from a small fourth moment

For a unitary representation of a finite group on a nonzero complex space,
`fourthMoment < 4` implies `Representation.IsIrreducible`. In particular,
this criterion applies to fourth moments 2 and 3.

The second moment is the dimension of the commutant, and its square is
bounded by the fourth moment. The dimension is therefore one. Maschke's
theorem gives an equivariant projection onto each invariant subspace,
so the only invariant subspaces are zero and the whole space.
-/

open scoped BigOperators MonoidAlgebra

namespace AdditiveDichotomyRebuild
namespace SmallMomentIrreducibility

open FiniteMomentCommutant

noncomputable section

section FiniteVariance

variable {A : Type*} [Fintype A] [Nonempty A]

/-- The elementary finite variance inequality, with exactly the normalization
used for the matrix moments. There is no representation-theoretic premise. -/
theorem finiteMean_sq_le_mean_sq (f : A → ℝ) :
    FiniteMoment.finiteMean f ^ 2 ≤
      FiniteMoment.finiteMean (fun a => f a ^ 2) := by
  classical
  let m := FiniteMoment.finiteMean f
  have hc : 0 < (Fintype.card A : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hs : (∑ a, f a) = (Fintype.card A : ℝ) * m := by
    dsimp [m, FiniteMoment.finiteMean]
    field_simp [ne_of_gt hc]
  have hexpand :
      (∑ a, (f a - m) ^ 2) =
        (∑ a, f a ^ 2) - (2 * m) * (∑ a, f a) +
          (Fintype.card A : ℝ) * m ^ 2 := by
    calc
      (∑ a, (f a - m) ^ 2) =
          ∑ a, (f a ^ 2 - (2 * m) * f a + m ^ 2) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hvar : 0 ≤ ∑ a, (f a - m) ^ 2 :=
    Finset.sum_nonneg (fun a _ => sq_nonneg (f a - m))
  rw [hexpand, hs] at hvar
  change m ^ 2 ≤ (∑ a, f a ^ 2) / (Fintype.card A : ℝ)
  apply (le_div_iff₀ hc).2
  nlinarith

end FiniteVariance

section SecondMoment

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The literal second trace moment, rather than a dimension in disguise. -/
def secondMoment (ρ : G →* (Matrix ι ι ℂ)ˣ) : ℝ :=
  FiniteMoment.finiteMean (fun g => ‖Matrix.trace (matrixValue ρ g)‖ ^ 2)

theorem secondMoment_nonneg (ρ : G →* (Matrix ι ι ℂ)ˣ) :
    0 ≤ secondMoment ρ :=
  FiniteMoment.finiteMean_nonneg _ (fun _ => sq_nonneg _)

/-- Conjugation on the original vector space has character `|Tr ρ(g)|²`. -/
theorem conjugation_character (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (hρ : IsUnitary ρ) (g : G) :
    (conjugation (matrixRepresentation ρ)).character g =
      ((‖Matrix.trace (matrixValue ρ g)‖ ^ 2 : ℝ) : ℂ) := by
  rw [conjugation, Representation.char_linHom,
    matrixRepresentation_character_inv ρ hρ g,
    matrixRepresentation_character]
  have hz : star (Matrix.trace (matrixValue ρ g)) *
      Matrix.trace (matrixValue ρ g) = (‖Matrix.trace (matrixValue ρ g)‖ : ℂ) ^ 2 :=
    Complex.conj_mul' _
  simpa only [Complex.ofReal_pow] using hz

/-- The second-moment identity follows from the actual Reynolds average. -/
theorem secondMoment_complex_eq_finrank_commutant
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ) :
    (secondMoment ρ : ℂ) =
      (Module.finrank ℂ (commutant (matrixRepresentation ρ)) : ℂ) := by
  have hmean := mean_character_eq_finrank
    (conjugation (matrixRepresentation ρ))
  simp only [conjugation_character ρ hρ] at hmean
  calc
    (secondMoment ρ : ℂ) =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ g, ((‖Matrix.trace (matrixValue ρ g)‖ ^ 2 : ℝ) : ℂ) := by
      unfold secondMoment FiniteMoment.finiteMean
      push_cast
      rw [div_eq_mul_inv, mul_comm]
    _ = (Module.finrank ℂ (commutant (matrixRepresentation ρ)) : ℂ) := hmean

theorem secondMoment_eq_finrank_commutant
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ) :
    secondMoment ρ =
      (Module.finrank ℂ (commutant (matrixRepresentation ρ)) : ℝ) := by
  exact_mod_cast secondMoment_complex_eq_finrank_commutant ρ hρ

theorem secondMoment_is_nat (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ) :
    ∃ m : ℕ, secondMoment ρ = (m : ℝ) :=
  ⟨_, secondMoment_eq_finrank_commutant ρ hρ⟩

/-- Finite Cauchy/variance applied to `g ↦ |Tr ρ(g)|²`.
Unitarity is not needed for this numerical inequality. -/
theorem secondMoment_sq_le_fourthMoment (ρ : G →* (Matrix ι ι ℂ)ˣ) :
    secondMoment ρ ^ 2 ≤ FiniteMoment.fourthMoment (matrixValue ρ) := by
  have h := finiteMean_sq_le_mean_sq
    (fun g => ‖Matrix.trace (matrixValue ρ g)‖ ^ 2)
  have heq :
      FiniteMoment.finiteMean (fun g => (‖Matrix.trace (matrixValue ρ g)‖ ^ 2) ^ 2) =
        FiniteMoment.fourthMoment (matrixValue ρ) := by
    apply FiniteMoment.finiteMean_congr
    intro g
    unfold FiniteMoment.traceFourthWeight
    ring
  rw [heq] at h
  exact h

/-- The upper bound alone allows commutant dimension zero. The nonzero-space
input is intentionally deferred to the next section. -/
theorem finrank_commutant_le_one_of_fourthMoment_lt_four
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ)
    (h4 : FiniteMoment.fourthMoment (matrixValue ρ) < 4) :
    Module.finrank ℂ (commutant (matrixRepresentation ρ)) ≤ 1 := by
  have hsq := secondMoment_sq_le_fourthMoment ρ
  rw [secondMoment_eq_finrank_commutant ρ hρ] at hsq
  have hlt :
      (Module.finrank ℂ (commutant (matrixRepresentation ρ)) : ℝ) < 2 := by
    have hn := Nat.cast_nonneg (α := ℝ)
      (Module.finrank ℂ (commutant (matrixRepresentation ρ)))
    nlinarith
  have hn : Module.finrank ℂ (commutant (matrixRepresentation ρ)) < 2 := by
    exact_mod_cast hlt
  omega

end SecondMoment

section ActualIrreducibilityBridge

/-- A one-dimensional endomorphism space forces a *semisimple* nonzero
module to be simple. The proof uses the actual projection onto each submodule.
Semisimplicity is essential here and is supplied by Maschke below. -/
theorem isSimpleModule_of_finrank_end_eq_one
    {R V : Type*} [Ring R] [Algebra ℂ R]
    [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
    [Nontrivial V] [IsSemisimpleModule R V]
    (hd : Module.finrank ℂ (Module.End R V) = 1) :
    IsSimpleModule R V := by
  apply (isSimpleModule_iff R V).2
  refine { eq_bot_or_eq_top := ?_ }
  intro W
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.mp hW
    obtain ⟨U, hU⟩ := exists_isCompl W
    let p : Module.End R V := W.projection U hU
    have hid : (LinearMap.id : Module.End R V) ≠ 0 := by
      intro h
      have hz := congrArg (fun f : Module.End R V => f w) h
      exact hw0 (by simpa using hz)
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hd hid p
    have hcw : c • w = w := by
      calc
        c • w = (c • (LinearMap.id : Module.End R V)) w := rfl
        _ = p w := congrArg (fun f : Module.End R V => f w) hc
        _ = w := Submodule.projection_apply_of_mem_left hU hw
    have hc1 : c = 1 := by
      apply smul_left_injective (R := ℂ) hw0
      simpa only [one_smul] using hcw
    apply top_unique
    intro v _
    have hpv : p v ∈ W := Submodule.projection_apply_mem hU v
    rw [← hc, hc1, one_smul, LinearMap.id_apply] at hpv
    exact hpv

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The fixed-space commutant and the group-algebra endomorphism module are
identified by the actual intertwining-map equivalences. -/
def commutantEquivModuleEnd (ρ : Representation ℂ G V) :
    commutant ρ ≃ₗ[ℂ] Module.End (MonoidAlgebra ℂ G) ρ.asModule :=
  (Representation.invariantsEquivIntertwiningMap ρ ρ).trans
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ)

variable [FiniteDimensional ℂ V] [Nontrivial V]

/-- The identity is a nonzero element of the actual commutant. -/
theorem finrank_commutant_pos (ρ : Representation ℂ G V) :
    0 < Module.finrank ℂ (commutant ρ) := by
  have hid : (LinearMap.id : Module.End ℂ V) ∈ commutant ρ := by
    rw [mem_commutant_iff]
    intro g
    simp
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨LinearMap.id, hid⟩, ?_⟩
  intro h
  have hzero : (LinearMap.id : Module.End ℂ V) = 0 :=
    congrArg Subtype.val h
  exact (one_ne_zero : (1 : Module.End ℂ V) ≠ 0) hzero

variable [Fintype G]

/-- The converse to Schur's lemma needed here, with semisimplicity derived
from the actual finite group over `ℂ`. -/
theorem isIrreducible_of_finrank_commutant_eq_one
    (ρ : Representation ℂ G V) (hd : Module.finrank ℂ (commutant ρ) = 1) :
    Representation.IsIrreducible ρ := by
  let : NeZero (Nat.card G : ℂ) := ⟨by
    rw [← Fintype.card_eq_nat_card]
    exact group_card_complex_ne_zero (G := G)⟩
  let : Nontrivial ρ.asModule := by
    obtain ⟨v, w, hvw⟩ := exists_pair_ne V
    refine ⟨⟨ρ.asModuleEquiv.symm v, ρ.asModuleEquiv.symm w, ?_⟩⟩
    intro h
    exact hvw (ρ.asModuleEquiv.symm.injective h)
  apply (Representation.irreducible_iff_isSimpleModule_asModule ρ).2
  apply isSimpleModule_of_finrank_end_eq_one
  calc
    Module.finrank ℂ (Module.End (MonoidAlgebra ℂ G) ρ.asModule) =
        Module.finrank ℂ (commutant ρ) :=
      (commutantEquivModuleEnd ρ).finrank_eq.symm
    _ = 1 := hd

/-- This is an equivalence with Mathlib's actual subrepresentation-lattice
notion of irreducibility, not a replacement definition of irreducibility. -/
theorem isIrreducible_iff_finrank_commutant_eq_one
    (ρ : Representation ℂ G V) :
    Representation.IsIrreducible ρ ↔ Module.finrank ℂ (commutant ρ) = 1 := by
  constructor
  · intro h
    let : Representation.IsIrreducible ρ := h
    calc
      Module.finrank ℂ (commutant ρ) =
          Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) :=
        (Representation.invariantsEquivIntertwiningMap ρ ρ).finrank_eq
      _ = 1 := Representation.IsIrreducible.finrank_intertwiningMap_self ρ
  · exact isIrreducible_of_finrank_commutant_eq_one ρ

end ActualIrreducibilityBridge

section SmallFourthMoment

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- A nonempty matrix index is the explicit nonzero-space hypothesis. -/
theorem finrank_commutant_eq_one_of_fourthMoment_lt_four [Nonempty ι]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ)
    (h4 : FiniteMoment.fourthMoment (matrixValue ρ) < 4) :
    Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 1 := by
  have hpos := finrank_commutant_pos (matrixRepresentation ρ)
  have hle := finrank_commutant_le_one_of_fourthMoment_lt_four ρ hρ h4
  omega

theorem secondMoment_eq_one_of_fourthMoment_lt_four [Nonempty ι]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ)
    (h4 : FiniteMoment.fourthMoment (matrixValue ρ) < 4) :
    secondMoment ρ = 1 := by
  rw [secondMoment_eq_finrank_commutant ρ hρ,
    finrank_commutant_eq_one_of_fourthMoment_lt_four ρ hρ h4]
  norm_num

/-- The main intrinsic bridge: a genuine finite unitary representation on
a nonzero space with fourth moment below four is actually irreducible. -/
theorem isIrreducible_of_fourthMoment_lt_four [Nonempty ι]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ)
    (h4 : FiniteMoment.fourthMoment (matrixValue ρ) < 4) :
    Representation.IsIrreducible (matrixRepresentation ρ) :=
  isIrreducible_of_finrank_commutant_eq_one (matrixRepresentation ρ)
    (finrank_commutant_eq_one_of_fourthMoment_lt_four ρ hρ h4)

theorem isIrreducible_iff_secondMoment_eq_one [Nonempty ι]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ) :
    Representation.IsIrreducible (matrixRepresentation ρ) ↔ secondMoment ρ = 1 := by
  rw [isIrreducible_iff_finrank_commutant_eq_one,
    secondMoment_eq_finrank_commutant ρ hρ]
  norm_cast

/-- Direct source-facing form. The dimension lower bound supplies the
nonzero-space input; it is not replaced by an irreducibility assumption. -/
theorem isIrreducible_of_dim_ge_five_of_fourthMoment_eq_two_or_three
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ)
    (hd : 5 ≤ Fintype.card ι)
    (h4 : FiniteMoment.fourthMoment (matrixValue ρ) = 2 ∨
      FiniteMoment.fourthMoment (matrixValue ρ) = 3) :
    Representation.IsIrreducible (matrixRepresentation ρ) := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  apply isIrreducible_of_fourthMoment_lt_four ρ hρ
  rcases h4 with h4 | h4 <;> rw [h4] <;> norm_num

/-- The zero-dimensional exception really has both moments zero. This is
why the theorem with the weaker hypothesis `M₄ < 4` excludes it explicitly. -/
theorem moments_eq_zero_of_isEmpty [IsEmpty ι]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) :
    secondMoment ρ = 0 ∧ FiniteMoment.fourthMoment (matrixValue ρ) = 0 := by
  simp [secondMoment, FiniteMoment.fourthMoment, FiniteMoment.finiteMean,
    FiniteMoment.traceFourthWeight, Matrix.trace]

end SmallFourthMoment

end

end SmallMomentIrreducibility
end AdditiveDichotomyRebuild
