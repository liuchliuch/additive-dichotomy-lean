import CFSG.FeitThompson.Representations.CentralScalarInductionDegreeSum
import CFSG.FeitThompson.Representations.ExtraspecialAbelianNormalSqrtIndex
import CFSG.FeitThompson.Representations.ExtraspecialWeightCosetBasis
import CFSG.FeitThompson.Representations.DirectSumOfSubrepresentations
import CFSG.Foundations.Basic
import Mathlib.RepresentationTheory.Invariants

namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.FeitThompson Representation Module
noncomputable section
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

/-- CFSG polarization gives the degree of an irreducible constituent
with a nontrivial central character. -/
theorem extraspecial_irreducible_degree_of_nontrivial_center {P V : Type*}
    [Group P] [Finite P] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {p r : ℕ} [Fact p.Prime] (hP : CFSG.IsExtraspecialPGroup p P)
    (hCard : Nat.card P = p ^ (1 + 2 * r)) (σ : Representation ℂ P V)
    (hσ : σ.IsIrreducible) {z : Subgroup.center P} (hz : σ z.val ≠ 1) :
    finrank ℂ V = p ^ r := by
  have hE : CFSG.FeitThompson.IsExtraspecial p P :=
    ⟨Fact.out, inferInstance, hP.1, hP.2.1.symm,
      hP.2.1.trans hP.2.2.1.symm, hP.2.2.2⟩
  have hirr := character_mem_Irr_of_isIrreducible σ hσ
  let χ := (centralLinearChar hirr (Z := Subgroup.center P) le_rfl).toHomUnits
  have hscalar (x : Subgroup.center P) : σ x.val = (χ x : ℂ) • 1 :=
    CFSG.FeitThompson.Representation.apply_eq_smul_one_of_mem_center σ x.property
  have hχ : χ ≠ 1 := by
    intro h
    apply hz
    simpa only [h, MonoidHom.one_apply, Units.val_one, one_smul] using hscalar z
  obtain ⟨a, B, -, -, -, hZB, hBa, hIB, -, hCB⟩ := hE.exists_abelian_normal_polarization
  have hdim := ExtraspecialWeight.finrank_eq_pow hE hZB hCB hIB
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0)
    hσ χ hχ (fun x v => by rw [hscalar]; rfl)
  have ha : a = r := by
    have he := Nat.pow_right_injective (Fact.out : p.Prime).one_lt (hBa.symm.trans hCard)
    omega
  simpa only [ha] using hdim

/-- If the dimension is not divisible by the nonlinear degree, a represented
extraspecial radical has a nonzero center-fixed part. -/
theorem extraspecial_invariants_ne_bot_of_pow_not_dvd {P W : Type*} [Group P] [Finite P]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {p r : ℕ} [Fact p.Prime]
    (hP : CFSG.IsExtraspecialPGroup p P) (hcard : Nat.card P = p ^ (1 + 2 * r))
    (σ : Representation ℂ P W) (hnd : ¬ p^r ∣ finrank ℂ W) :
    Representation.invariants (σ.comp (Subgroup.center P).subtype) ≠ ⊥ := by
  classical
  intro hbot
  obtain ⟨m, S, hbij, hi⟩ := exists_bijective_coeLinearMap_isIrreducible
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') σ
  have hsum : (∑ i : Fin m, finrank ℂ (S i).toSubmodule) = finrank ℂ W := by
    have he := (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => (S i).toSubmodule) hbij).finrank_eq
    rwa [Module.finrank_directSum] at he
  apply hnd
  rw [← hsum]
  refine Finset.dvd_sum fun i _ => ?_
  have hdetect : ∃ z : Subgroup.center P, (S i).toRepresentation z.val ≠ 1 := by
    by_contra! h
    have := CFSG.FeitThompson.Representation.nontrivial_of_isIrreducible (S i).toRepresentation (hi i)
    obtain ⟨v, hv⟩ := exists_ne (0 : (S i).toSubmodule)
    have hinv : v.val ∈ Representation.invariants (σ.comp (Subgroup.center P).subtype) := by
      intro z
      change σ z.val v.val = v.val
      have hv' := congrArg Subtype.val (LinearMap.congr_fun (h z) v)
      exact hv'
    rw [hbot] at hinv
    apply hv (Subtype.ext ?_)
    simpa using hinv
  obtain ⟨z, hz⟩ := hdetect
  rw [extraspecial_irreducible_degree_of_nontrivial_center hP hcard (S i).toRepresentation (hi i) hz]


/-- Prime-to-center degree suffices for the same fixed-space conclusion. -/
theorem extraspecial_invariants_ne_bot_of_not_dvd {P W : Type*} [Group P] [Finite P]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {p r : ℕ} [Fact p.Prime]
    (hP : CFSG.IsExtraspecialPGroup p P) (hcard : Nat.card P = p ^ (1 + 2 * r))
    (hr : 0 < r) (σ : Representation ℂ P W) (hnd : ¬ p ∣ finrank ℂ W) :
    Representation.invariants (σ.comp (Subgroup.center P).subtype) ≠ ⊥ :=
  extraspecial_invariants_ne_bot_of_pow_not_dvd hP hcard σ fun h =>
    hnd ((dvd_pow_self _ hr.ne').trans h)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
