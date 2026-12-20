import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpCenterWeights
import CFSG.FeitThompson.Representations.CentralSubgroupBoundsDegreeSquare

/-! Central characters of the point radical over an odd finite field. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.FeitThompson Representation Module
open scoped commutatorElement
noncomputable section
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false

variable {P V : Type*} [Group P] [Finite P]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Finite P] in
/-- A nontrivial central character kills the character off the center when
each noncentral element has commutators covering the center. -/
private theorem radical_character_vanishes (σ : Representation ℂ P V) [σ.IsIrreducible]
    (hcomm : ∀ x ∉ Subgroup.center P, ∀ z : Subgroup.center P, ∃ y : P, ⁅y,x⁆ = z.val)
    {z : Subgroup.center P} (hz : σ z.val ≠ 1) (x : P)
    (hx : x ∉ Subgroup.center P) : σ.character x = 0 := by
  obtain ⟨y,hy⟩ := hcomm x hx z
  have hC (g : P) : Commute z.val g := (Subgroup.mem_center_iff.mp z.property g).symm
  obtain ⟨c,hc⟩ := CFSG.FeitThompson.Representation.IsIrreducible.exists_eq_smul_one_of_commute
    σ (σ z.val) (fun g => (hC g).map σ)
  have hc1 : c ≠ 1 := by
    rintro rfl
    apply hz
    simpa using hc
  have hprod : y*x*y⁻¹ = z.val*x := by
    rw [← hy, commutatorElement_def]
    group
  have hχ : σ.character (y*x*y⁻¹) = σ.character x := by
    rw [σ.char_mul_comm y⁻¹ (y*x)]
    congr 1
    group
  rw [hprod, Representation.character, map_mul, hc,
    Algebra.smul_mul_assoc, one_mul, map_smul, smul_eq_mul] at hχ
  change c * σ.character x = σ.character x at hχ
  exact (mul_eq_zero.mp (show (c-1)*σ.character x = 0 by linear_combination hχ)).resolve_left
    (sub_ne_zero.mpr hc1)

/-- Orthogonality of the actual irreducible character computes its degree
from the order of the center and the group. -/
theorem radical_irreducible_degree_of_nontrivial_center {q r : ℕ}
    (hcard : Nat.card P = q^(1+2*r)) (hZ : Nat.card (Subgroup.center P) = q)
    (hcomm : ∀ x ∉ Subgroup.center P, ∀ z : Subgroup.center P, ∃ y : P, ⁅y,x⁆ = z.val)
    (σ : Representation ℂ P V) [σ.IsIrreducible]
    {z : Subgroup.center P} (hz : σ z.val ≠ 1) :
    finrank ℂ V = q^r := by
  classical
  let : Fintype P := Fintype.ofFinite P
  let S := (Subgroup.center P : Set P).toFinset
  have hsum : ∑ x ∈ S, ‖σ.character x‖^2 = ∑ x : P, ‖σ.character x‖^2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hx' : x ∉ Subgroup.center P := by simpa [S] using hx
    rw [radical_character_vanishes σ hcomm hz x hx', norm_zero, zero_pow (by decide)]
  have hsumZ : ∑ x ∈ S, ‖σ.character x‖^2 =
      (Nat.card (Subgroup.center P) : ℝ) * ((finrank ℂ V : ℝ)^2) := by
    calc
      _ = ∑ _x ∈ S, (finrank ℂ V : ℝ)^2 := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [CFSG.FeitThompson.Representation.norm_character_eq_finrank_of_mem_center σ
          (by simpa [S] using hx : x ∈ Subgroup.center P)]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have he : S.card = Nat.card (Subgroup.center P) := by
          rw [show S = (Subgroup.center P : Set P).toFinset from rfl, Set.toFinset_card, Nat.card_eq_fintype_card]
          exact Fintype.card_congr (Equiv.refl _)
        rw [he]
  rw [hsumZ, sum_norm_sq_character_of_isIrreducible σ] at hsum
  have hnat : Nat.card (Subgroup.center P) * (finrank ℂ V)^2 = Nat.card P := by
    exact_mod_cast hsum
  rw [hZ,hcard,pow_add,pow_one] at hnat
  have hq : 0 < q := hZ ▸ Nat.card_pos
  apply Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
  change (finrank ℂ V)^2 = (q^r)^2
  rw [← pow_mul, Nat.mul_comm r 2]
  exact Nat.eq_of_mul_eq_mul_left hq hnat

/-- If the represented degree is not divisible by the nonlinear radical
degree, at least one constituent is fixed by the central root group. -/
theorem radical_invariants_ne_bot_of_pow_not_dvd {q r : ℕ}
    (hcard : Nat.card P = q^(1+2*r)) (hZ : Nat.card (Subgroup.center P) = q)
    (hcomm : ∀ x ∉ Subgroup.center P, ∀ z : Subgroup.center P, ∃ y : P, ⁅y,x⁆ = z.val)
    (σ : Representation ℂ P V) (hnd : ¬ q^r ∣ finrank ℂ V) :
    Representation.invariants (σ.comp (Subgroup.center P).subtype) ≠ ⊥ := by
  classical
  intro hbot
  obtain ⟨m, S, hbij, hi⟩ := exists_bijective_coeLinearMap_isIrreducible
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') σ
  have hsum : (∑ i : Fin m, finrank ℂ (S i).toSubmodule) = finrank ℂ V := by
    have he := (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => (S i).toSubmodule) hbij).finrank_eq
    rwa [Module.finrank_directSum] at he
  apply hnd
  rw [← hsum]
  refine Finset.dvd_sum fun i _ => ?_
  have : (S i).toRepresentation.IsIrreducible := hi i
  have hdetect : ∃ z : Subgroup.center P, (S i).toRepresentation z.val ≠ 1 := by
    by_contra! h
    have := CFSG.FeitThompson.Representation.nontrivial_of_isIrreducible (S i).toRepresentation (hi i)
    obtain ⟨v, hv⟩ := exists_ne (0 : (S i).toSubmodule)
    have hinv : v.val ∈ Representation.invariants (σ.comp (Subgroup.center P).subtype) := by
      intro z
      change σ z.val v.val = v.val
      exact congrArg Subtype.val (LinearMap.congr_fun (h z) v)
    rw [hbot] at hinv
    apply hv (Subtype.ext ?_)
    simpa using hinv
  obtain ⟨z,hz⟩ := hdetect
  rw [radical_irreducible_degree_of_nontrivial_center hcard hZ hcomm (S i).toRepresentation hz]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
