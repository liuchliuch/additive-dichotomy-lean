import AdditiveDichotomyRebuild.NativeDihedralGaugeTypes

/-! Descent through the scalar kernel identifies the three types on the
actual determinant-one unary lift. Their Hom dimensions are computed
from the literal character average. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics Representation FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open NativeFusionVisibility
open scoped MonoidAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {L : Subgroup U2} [Fintype L]

abbrev dihedralGaugeMap (e : projectiveImage L ≃* D3Perm) : L →* D3Perm :=
  e.toMonoidHom.comp (projectiveMap L).rangeRestrict

abbrev dihedralGaugeType (e : projectiveImage L ≃* D3Perm) (i : Fin 3) :
    Representation ℂ L (dihedralType i).V :=
  (dihedralType i).ρ.comp (dihedralGaugeMap e)

omit [Fintype L] in
/-- Any irreducible type of the original even width descends through
the scalar fibre, and so is one of the three constructed types. -/
theorem lists_dihedral_gauge_types (e : projectiveImage L ≃* D3Perm)
    (hdet : ∀ a : L, (matrix a.val).det = 1) {n : ℕ} (he : Even n) :
    ListsConstituents (physicalRepresentation L n) (dihedralGaugeType e) := by
  intro W _ _ σ _ f hf
  let : FiniteDimensional ℂ W := Module.Finite.of_injective f.toLinearMap
    ((IsIrreducible.injective_or_eq_zero f).resolve_right hf)
  let q := dihedralGaugeMap e
  have hq : Function.Surjective q := e.surjective.comp (projectiveMap L).rangeRestrict_surjective
  have hs := hasCharacter_of_occurrence (physicalGaugeCharacter_even hdet he) f hf
  have hk : q.ker ≤ σ.ker := by
    intro a ha
    change e ((projectiveMap L).rangeRestrict a) = 1 at ha
    have hm : (projectiveMap L).rangeRestrict a = 1 :=
      e.injective (ha.trans (map_one e).symm)
    have hmem : a ∈ scalarKernel L := congrArg Subtype.val hm
    change σ a = 1
    simpa using hs ⟨a, hmem⟩
  let Q := QuotientGroup.quotientKerEquivOfSurjective q hq
  let θ : Representation ℂ D3Perm W :=
    (QuotientGroup.lift q.ker σ hk).comp Q.symm.toMonoidHom
  have hh (a : L) : θ (q a) = σ a := by
    change QuotientGroup.lift q.ker σ hk (Q.symm (q a)) = σ a
    have he' : Q (QuotientGroup.mk' q.ker a) = q a := rfl
    rw [← he', Q.symm_apply_apply]
    rfl
  let : Nontrivial W := IsSimpleModule.nontrivial ℂ[L] σ.asModule
  let : θ.IsIrreducible := by
    refine ⟨fun S => ?_⟩
    let T : Subrepresentation σ :=
      ⟨S.toSubmodule, fun a _ hv => hh a ▸ S.apply_mem_toSubmodule (q a) hv⟩
    rcases eq_bot_or_eq_top T with ht | ht
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (congrArg (fun X : Subrepresentation σ => X.toSubmodule) ht))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        (congrArg (fun X : Subrepresentation σ => X.toSubmodule) ht))
  obtain ⟨i, ⟨E⟩⟩ := dihedral_type_complete θ
  refine ⟨i, ⟨{ toLinearEquiv := E.toLinearEquiv, isIntertwining' := ?_ }⟩⟩
  intro a
  have hh' := E.toIntertwiningMap.isIntertwining' (q a)
  rw [hh] at hh'
  exact hh'

private theorem dihedral_integer_degree
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ D3Perm V) (e : projectiveImage L ≃* D3Perm)
    (hdet : ∀ a : L, (matrix a.val).det = 1)
    {n : ℕ} (hn : 0 < n) (he : Even n) (c : ℤ)
    (hc : ∀ p : D3Perm, p ≠ 1 → p ^ 3 = 1 → σ.character p⁻¹ = (c : ℂ)) :
    let τ : Representation ℂ L V := σ.comp (dihedralGaugeMap e)
    (6 : ℤ) * (Module.finrank ℂ (multiplicitySpace τ n) : ℤ) =
      (Module.finrank ℂ V : ℤ) * 2 ^ n + 2 * c := by
  intro τ
  have hp := dihedral_multiplicity_formula σ e hdet hn he (c : ℂ) hc
  change (Module.finrank ℂ (multiplicitySpace τ n) : ℂ) = _ at hp
  have hp' := (eq_div_iff (by norm_num : (6 : ℂ) ≠ 0)).mp hp
  rw [mul_comm _ (6 : ℂ)] at hp'
  exact_mod_cast hp'

/-- The exact cleared degree formulas at positive even widths. -/
theorem dihedral_multiplicity_numerators (e : projectiveImage L ≃* D3Perm)
    (hdet : ∀ a : L, (matrix a.val).det = 1) {n : ℕ} (hn : 0 < n) (he : Even n) :
    6 * Module.finrank ℂ (multiplicitySpace (dihedralGaugeType e 0) n) = 2 ^ n + 2 ∧
    6 * Module.finrank ℂ (multiplicitySpace (dihedralGaugeType e 1) n) = 2 ^ n + 2 ∧
    6 * Module.finrank ℂ (multiplicitySpace (dihedralGaugeType e 2) n) + 2 = 2 * 2 ^ n := by
  have h0 := dihedral_integer_degree dihedralTrivial e hdet hn he 1 (by simp)
  have h1 := dihedral_integer_degree dihedralSign e hdet hn he 1 (fun p hp h3 => by
    simpa using (dihedral_rotation_characters p hp h3).1)
  have h2 := dihedral_integer_degree dihedralStandard e hdet hn he (-1) (fun p hp h3 => by
    simpa using (dihedral_rotation_characters p hp h3).2)
  have h0' : (6 : ℤ) * (Module.finrank ℂ (multiplicitySpace (dihedralGaugeType e 0) n) : ℤ) =
      2 ^ n + 2 := by
    change (6 : ℤ) * (Module.finrank ℂ (multiplicitySpace
      (dihedralTrivial.comp (dihedralGaugeMap e)) n) : ℤ) = _
    simpa [Module.finrank_self] using h0
  have h1' : (6 : ℤ) * (Module.finrank ℂ (multiplicitySpace (dihedralGaugeType e 1) n) : ℤ) =
      2 ^ n + 2 := by
    change (6 : ℤ) * (Module.finrank ℂ (multiplicitySpace
      (dihedralSign.comp (dihedralGaugeMap e)) n) : ℤ) = _
    simpa [Module.finrank_self] using h1
  have h2' : (6 : ℤ) * (Module.finrank ℂ (multiplicitySpace (dihedralGaugeType e 2) n) : ℤ) =
      2 * 2 ^ n - 2 := by
    change (6 : ℤ) * (Module.finrank ℂ (multiplicitySpace
      (dihedralStandard.comp (dihedralGaugeMap e)) n) : ℤ) = _
    simpa [dihedralStandard_finrank, sub_eq_add_neg] using h2
  refine ⟨by exact_mod_cast h0', by exact_mod_cast h1', ?_⟩
  exact_mod_cast (show (6 : ℤ) * (Module.finrank ℂ (multiplicitySpace (dihedralGaugeType e 2) n) : ℤ) +
    2 = 2 * 2 ^ n by omega)

/-- Exact Hom dimensions on the original positive even-width physical
space for the trivial, sign, and two-dimensional ordinary gauge types. -/
theorem dihedral_multiplicity_degrees (e : projectiveImage L ≃* D3Perm)
    (hdet : ∀ a : L, (matrix a.val).det = 1) {n : ℕ} (hn : 0 < n) (he : Even n) :
    Module.finrank ℂ (multiplicitySpace (dihedralGaugeType e 0) n) = (2 ^ n + 2) / 6 ∧
    Module.finrank ℂ (multiplicitySpace (dihedralGaugeType e 1) n) = (2 ^ n + 2) / 6 ∧
    Module.finrank ℂ (multiplicitySpace (dihedralGaugeType e 2) n) = (2 ^ n - 1) / 3 := by
  obtain ⟨h0, h1, h2⟩ := dihedral_multiplicity_numerators e hdet hn he
  omega

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
