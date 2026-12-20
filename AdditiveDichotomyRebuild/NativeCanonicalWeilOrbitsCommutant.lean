import AdditiveDichotomyRebuild.NativeCanonicalWeilOrbitsMatrix
import AdditiveDichotomyRebuild.NativeCanonicalWeilTrace
import AdditiveDichotomyRebuild.FiniteMomentCommutant

/-! Burnside's formula for the canonical total Weil commutant. -/

namespace AdditiveDichotomyRebuild.NativeCanonicalWeilOrbits

open NativeCanonicalWeilTrace NativePauliNormalizerTrace FiniteMomentCommutant
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.LieType.BorelTits Matrix
open scoped BigOperators Matrix

noncomputable section

variable {K : Type} [Field K] [Finite K] [CharP K 2] {n : ℕ}

abbrev fixedNaturalSubspace (A : StandardSU K n) :=
  (((A.val : Matrix (Fin n) (Fin n) K).mulVecLin) - LinearMap.id).ker

def fixedNaturalsEquiv (A : StandardSU K n) :
    MulAction.fixedBy (Fin n → K) A ≃ fixedNaturalSubspace A where
  toFun x := ⟨x.val, by
    have hx : A • x.val = x.val := x.property
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hx)⟩
  invFun x := ⟨x.val, sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sum of the cardinalities of the exact fixed natural subspaces. -/
theorem sum_fixedNatural_eq [Fintype (StandardSU K n)] (hK : Nat.card K = 4) (hn : 3 ≤ n) :
    (∑ A : StandardSU K n, 4 ^ Module.finrank K (fixedNaturalSubspace A)) =
      3 * Fintype.card (StandardSU K n) := by
  classical
  letI (A : StandardSU K n) : Fintype (MulAction.fixedBy (Fin n → K) A) :=
    Fintype.ofFinite _
  letI : Fintype (Quotient (MulAction.orbitRel (StandardSU K n) (Fin n → K))) :=
    Fintype.ofEquiv (Fin 3) (naturalOrbitEquiv hK hn).symm
  have ho : Fintype.card (Quotient (MulAction.orbitRel (StandardSU K n) (Fin n → K))) = 3 :=
    (Nat.card_eq_fintype_card.symm).trans (card_naturalOrbits hK hn)
  calc
    _ = ∑ A : StandardSU K n, Fintype.card (MulAction.fixedBy (Fin n → K) A) := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Nat.card_eq_fintype_card, Nat.card_congr (fixedNaturalsEquiv A),
        Module.natCard_eq_pow_finrank (K := K), hK]
    _ = _ := by
      rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, ho]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The fixed natural label count implies that the ordinary Weil representation's
actual commutant has complex dimension three. -/
theorem finrank_commutant_eq_three (hK : Nat.card K = 4) (hn : 3 ≤ n)
    (ρ : StandardSU K n →* MatUnit ι) (hρ : IsUnitary ρ)
    (htrace : ∀ A, ‖Matrix.trace (matrixValue ρ A)‖ ^ 2 =
      (4 : ℝ) ^ Module.finrank K (fixedNaturalSubspace A)) :
    Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 3 := by
  classical
  letI : Fintype (StandardSU K n) := Fintype.ofFinite _
  have hc (A : StandardSU K n) :
      (conjugation (matrixRepresentation ρ)).character A =
        ((4 ^ Module.finrank K (fixedNaturalSubspace A) : ℕ) : ℂ) := by
    rw [conjugation, Representation.char_linHom, matrixRepresentation_character_inv ρ hρ,
      matrixRepresentation_character]
    calc
      _ = (‖Matrix.trace (matrixValue ρ A)‖ : ℂ) ^ 2 := Complex.conj_mul' _
      _ = _ := by
        rw [← Complex.ofReal_pow, htrace]
        norm_cast
  have hm := mean_character_eq_finrank (conjugation (matrixRepresentation ρ))
  simp only [hc, ← Nat.cast_sum, sum_fixedNatural_eq hK hn, Nat.cast_mul, Nat.cast_ofNat] at hm
  have hne := group_card_complex_ne_zero (G := StandardSU K n)
  have hval : (Fintype.card (StandardSU K n) : ℂ)⁻¹ *
      (3 * Fintype.card (StandardSU K n)) = 3 := by
    field_simp
  rw [hval] at hm
  exact_mod_cast hm.symm

/-- The required trace condition is automatic from the actual action on Pauli labels
and projective centralization of the nonzero-trace scalar lift. -/
theorem finrank_commutant_eq_three_of_pauli [Fintype K] [DecidableEq K] [Nonempty ι]
    (hK : Nat.card K = 4) (hn : 3 ≤ n) (ρ : StandardSU K n →* MatUnit ι)
    (hρ : IsUnitary ρ) (s : System (Labels K n) ι) (D : MatUnit ι)
    (ω : Kˣ) (hω : ω ≠ 1) (hD : Matrix.trace (D : Mat ι) ≠ 0)
    (hact : ∀ A, RealizesAction s (ρ A)
      (linearLabelAction (naturalSUAction (unitaryInvolution K 2 1) A)))
    (hscale : RealizesAction s D (linearLabelAction (scalarLinearAction (n := n) ω)))
    (hcomm : ∀ A, Commute (project (ρ A)) (project D)) :
    Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 3 :=
  finrank_commutant_eq_three hK hn ρ hρ fun A =>
    su_norm_trace_sq hK (unitaryInvolution K 2 1) A s (ρ A) D ω hω
      ⟨hρ A, by
        change matrixValue ρ A * (matrixValue ρ A).conjTranspose = 1
        rw [← matrixValue_inv_eq_conjTranspose ρ hρ]
        exact matrixValue_mul_inv ρ A⟩ hD (hact A) hscale (hcomm A)

end

end AdditiveDichotomyRebuild.NativeCanonicalWeilOrbits
