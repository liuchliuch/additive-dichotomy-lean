import CFSG.Blueprint.Catalog
import CFSG.LocalAnalysis.GorensteinLyons.SteinbergBUFourUnitaryAxisFlagKernel
import CFSG.ClassicalGroups.UnitaryFlag.ModelTransport
import CFSG.FeitThompson.Representations.CentralScalarInductionDegreeSum
import CFSG.FeitThompson.Representations.ExtraspecialAbelianNormalSqrtIndex
import CFSG.FeitThompson.Representations.ExtraspecialWeightCosetBasis
import CFSG.FeitThompson.Representations.DirectSumOfSubrepresentations

/-! The CFSG unitary axis kernel embeds in the actual PSU_n(2) model.
Its faithful complex representations have dimension at least 2^(n−2),
using an irreducible summand that detects the nontrivial center. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG CFSG.Blueprint CFSG.Open CFSG.FeitThompson
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.GorensteinLyons CFSG.LocalAnalysis.GorensteinLyons.FourUnitary
open CFSG.LocalAnalysis.GorensteinLyons.FourUnitary.AxisFlag
open Representation Module
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

/-- Restricting a map with odd kernel to the image of an injective map
from a finite 2-group retains injectivity. -/
theorem injective_comp_of_coprime_two {P E K : Type*}
    [Group P] [Finite P] [Group E] [Finite E] [Group K]
    (hP : IsPGroup 2 P) (a : P →* E) (ha : Function.Injective a)
    (f : E →* K) (hc : Nat.Coprime 2 (Nat.card f.ker)) : Function.Injective (f.comp a) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hmem : a x ∈ f.ker := hx
  have hcard : orderOf (a x) ∣ Nat.card f.ker := by
    rw [← Subgroup.orderOf_mk (a x) hmem]
    exact orderOf_dvd_natCard _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hne
  have he : orderOf (a x) = orderOf x := orderOf_injective a ha x
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hc
    (((hP.dvd_orderOf hne).trans (he ▸ hcard)))

/-- The standard PSU_n(2) contains an actual extraspecial group of order
2^(1+2(n−2)), constructed as the axis kernel of its hyperbolic model. -/
theorem psu_two_has_extraspecial_axis {K : Type} [Group K] {n : ℕ}
    (hn : 4 ≤ n) (hK : LieModel K .PSU n 2 1) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P),
      CFSG.IsExtraspecialPGroup 2 P ∧ Nat.card P = 2 ^ (1 + 2 * (n - 2)) ∧
        ∃ f : P →* K, Function.Injective f := by
  classical
  obtain ⟨-, F, _, _, hcard, ⟨eK⟩⟩ := hK.statedClassicalModel (by decide)
  let hF : UnitaryFieldData 2 1 F := ⟨Nat.prime_two, le_rfl, by rw [hcard]; norm_num⟩
  have := hF.charP
  let r := n / 2
  let ε := n % 2
  have hn' : 2 * r + ε = n := by dsimp [r, ε]; omega
  have hr : 1 ≤ r := by dsimp [r]; omega
  let i : HypIndex r ε := .inl ⟨0, by omega⟩
  let W := HypIndex r ε → F
  let x : W := Pi.single i 1
  have hx0 : x ≠ 0 := by
    intro h
    have he := congrFun h i
    change Pi.single (M := fun _ : HypIndex r ε => F) i 1 i = 0 at he
    exact one_ne_zero (by simpa only [Pi.single_eq_same] using he)
  have hx : hypForm hF r ε x x = 0 := by
    rw [hypForm_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = i
    · subst j
      simp [x, i]
    · simp [x, Pi.single_apply, hj]
  have hfin : finrank F (HypIndex r ε → F) = n := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
    omega
  have hdim : 3 ≤ finrank F W := by
    change 3 ≤ finrank F (HypIndex r ε → F)
    omega
  obtain ⟨-, _, -, -, -, -, -, hP, -, hPcard, hPSU, -⟩ :=
    four_element_unitary_axis_flag_kernel_and_regular_orbit hF
      (hypForm_isSymm hF) (hypForm_separatingLeft hF) hdim hx0 hx
  let P := axisKernel (hypForm hF r ε) x
  have hPF : Finite P := Finite.of_injective
    (fun g : P => Matrix.GeneralLinearGroup.toLin.symm g.val)
    (Matrix.GeneralLinearGroup.toLin.symm.injective.comp Subtype.val_injective)
  let a : P →* hypSU hF r ε :=
    { toFun := fun g => ⟨Matrix.GeneralLinearGroup.toLin.symm g.val,
        (toLin_mem_sesqSpecialUnitaryGroup_iff hF (hypGram r ε F) _).mp (by
          rw [MulEquiv.apply_symm_apply]
          exact hPSU g.property)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a.val b.val) }
  have ha : Function.Injective a := fun _ _ h =>
    Subtype.ext (Matrix.GeneralLinearGroup.toLin.symm.injective (congrArg Subtype.val h))
  have hcop : Nat.Coprime 2 (Nat.card (hypProj hF r ε).ker) := by
    rw [ker_hypProj, card_hypScalars hF (by omega), hn']
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (not_dvd_gcd_pow_add_one hF n)
  have hproj := injective_comp_of_coprime_two hP.1 a ha (hypProj hF r ε) hcop
  obtain ⟨R, hR⟩ := exists_isHypTransport (r := r) (ε := ε) hF
  let b := hypPSUEquivStatedProj hF hR (by omega)
  have eModel : StatedProj (StatedSU (2 * r + ε) (2 ^ 1) F) ≃* K := hn'.symm ▸ eK.symm
  let f := eModel.toMonoidHom.comp (b.toMonoidHom.comp ((hypProj hF r ε).comp a))
  exact ⟨P, inferInstance, hPF, hP, by simpa only [hfin] using hPcard,
    f, eModel.injective.comp (b.injective.comp hproj)⟩

/-- CFSG's polarization and degree theorem apply to a faithful
irreducible constituent chosen internally from the original action. -/
theorem extraspecial_two_faithful_finrank_lower {P V : Type*}
    [Group P] [Finite P] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hP : CFSG.IsExtraspecialPGroup 2 P) {n : ℕ} (hcard : Nat.card P = 2 ^ (1 + 2 * n))
    (σ : Representation ℂ P V) (hσ : Function.Injective σ) : 2 ^ n ≤ finrank ℂ V := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hE : CFSG.FeitThompson.IsExtraspecial 2 P :=
    ⟨Nat.prime_two, inferInstance, hP.1, hP.2.1.symm,
      hP.2.1.trans hP.2.2.1.symm, hP.2.2.2⟩
  have : Nontrivial (Subgroup.center P) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hP.2.2.2]; decide)
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center P)
  have hne : σ z.val ≠ 1 := fun h => hz (Subtype.ext (hσ (h.trans σ.map_one.symm)))
  obtain ⟨m, S, hbij, hS⟩ := exists_bijective_coeLinearMap_isIrreducible
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') σ
  have hdetect : ∃ i, (S i).toRepresentation z.val ≠ 1 := by
    by_contra hn
    push Not at hn
    apply hne
    have hsup := DirectSum.IsInternal.submodule_iSup_eq_top (A := fun i => (S i).toSubmodule) hbij
    have hle : (⨆ i, (S i).toSubmodule) ≤ LinearMap.ker (σ z.val - 1) := by
      apply iSup_le
      intro i v hv
      change (σ z.val - 1) v = 0
      have h := congrArg Subtype.val (LinearMap.congr_fun (hn i) ⟨v, hv⟩)
      change σ z.val v = v at h
      simp [h, Module.End.one_apply]
    rw [hsup] at hle
    apply LinearMap.ext
    intro v
    have hv := hle (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V))
    change σ z.val v - v = 0 at hv
    exact sub_eq_zero.mp hv
  obtain ⟨i, hi⟩ := hdetect
  let τ := (S i).toRepresentation
  have : IsIrreducible τ := hS i
  have hirr := character_mem_Irr_of_isIrreducible τ ‹_›
  let χ := (centralLinearChar hirr (Z := Subgroup.center P) le_rfl).toHomUnits
  have hscalar (x : Subgroup.center P) : τ x.val = (χ x : ℂ) • 1 :=
    CFSG.FeitThompson.Representation.apply_eq_smul_one_of_mem_center τ x.property
  have hχ : χ ≠ 1 := by
    intro h
    apply hi
    simpa only [h, MonoidHom.one_apply, Units.val_one, one_smul] using hscalar z
  obtain ⟨a, B, -, -, -, hZB, hBa, hIB, -, hCB⟩ := hE.exists_abelian_normal_polarization
  have hdim := ExtraspecialWeight.finrank_eq_pow hE hZB hCB hIB
    (by norm_num : (2 : ℂ) ≠ 0) (hS i) χ hχ (fun x v => by
      rw [hscalar]
      rfl)
  have ha : a = n := by
    have he := hBa.symm.trans hcard
    have := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) he
    omega
  rw [ha] at hdim
  exact hdim ▸ Submodule.finrank_le (S i).toSubmodule

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
