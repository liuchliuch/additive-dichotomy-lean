import AdditiveDichotomyRebuild.NativeCyclicWeilLabelMatch
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherPrimeFormRealization
import CFSG.LieType.Steinberg.CentralExt.PerfectLift

/-! Over the four-element field the pinned CFSG semilinear realization
has a trivial field factor when the actual perfect lift fixes a nontrivial
cubic scalar. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Matrix CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.Steinberg CFSG.LocalAnalysis.ComponentInitial
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem fourField_aut_eq_one_of_fix {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 4) (ω : Kˣ) (hω : ω ≠ 1) (φ : K ≃+* K)
    (hφ : φ (ω : K) = ω) : φ = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hκ : Nat.card Kˣ = 3 := by rw [Nat.card_units,hK]
  let f := Units.map φ.toMonoidHom
  have hf : f ω = ω := Units.ext hφ
  have hmem (u : Kˣ) : f u = u := by
    obtain ⟨i,hi⟩ := mem_zpowers_of_prime_card hκ hω (g' := u)
    rw [← hi,map_zpow,hf]
  apply RingEquiv.ext
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · exact congrArg Units.val (hmem (Units.mk0 x hx))

/-- The pinned projective semilinear theorem lifts to the actual
ordinary perfect group, without a choice of nontrivial scalar. -/
theorem primeForm_automorphism_is_semilinear
    {K : Type} [Field K] [Finite K] (h : UnitaryFieldData 2 1 K)
    {n : ℕ} (hn : 4 ≤ n) {C : GL (Fin n) K} (hC : IsPrimeFormGram C)
    [Group.IsPerfect (gramSU h (C : Matrix (Fin n) (Fin n) K))]
    (hZ : normOneScalars h (gramSU h (C : Matrix (Fin n) (Fin n) K)) n =
      Subgroup.center (gramSU h (C : Matrix (Fin n) (Fin n) K)))
    (α : MulAut (gramSU h (C : Matrix (Fin n) (Fin n) K))) :
    ∃ (φ : K ≃+* K) (A : primeFormUnitary h (C : Matrix (Fin n) (Fin n) K)),
      α = primeFormConjSU h (C : Matrix (Fin n) (Fin n) K) A * primeFormFieldSU h hC φ := by
  let M := (C : Matrix (Fin n) (Fin n) K)
  let H := gramSU h M
  let S := normOneScalars h H n
  let π := QuotientGroup.mk' S
  have hSmap : S.map α.toMonoidHom = S := by
    change (normOneScalars h H n).map α.toMonoidHom = normOneScalars h H n
    rw [hZ]
    exact Subgroup.map_center_eq α
  let αbar : MulAut (primeFormP h M) := QuotientGroup.congr S S α hSmap
  have hsmall : ¬(n = 3 ∧ (2 : ℕ) ^ 1 = 2) := fun hh => by omega
  obtain ⟨φ,⟨A,hA⟩,_⟩ := existsUnique_primeFormFieldFactor h hC (by omega) hsmall αbar
  let β := primeFormConjSU h M A * primeFormFieldSU h hC φ
  have hCen : π.ker ≤ Subgroup.center H := by
    rw [show π.ker = S from QuotientGroup.ker_mk' S]
    exact normOneScalars_le_center h H n
  have hαβ : α.toMonoidHom = β.toMonoidHom := by
    apply eq_of_comp_eq_of_isPerfect hCen
    ext g
    change π (α g) = π (β g)
    have he := congrArg (fun F : MulAut (primeFormP h M) => F (π g)) hA
    change αbar (π g) =
      (primeFormConjHom h M A * primeFormFieldHom h hC φ) (π g) at he
    rw [MulAut.mul_apply] at he
    change (QuotientGroup.congr S S α hSmap) (g : primeFormP h M) =
      primeFormConjAut h M A (primeFormFieldAut h hC φ (g : primeFormP h M)) at he
    rw [QuotientGroup.congr_mk,primeFormFieldAut_mk,primeFormConjAut_mk] at he
    exact he
  exact ⟨φ,A,MulEquiv.ext fun g => DFunLike.congr_fun hαβ g⟩

/-- The finite projective semilinear theorem yields an actual general
unitary conjugator on the perfect special unitary group as soon as an
ordinary automorphism fixes a nontrivial scalar. The scalar quotient is
identified with the center in the stated model. -/
theorem primeForm_centerFixed_automorphism_is_unitary
    {K : Type} [Field K] [Finite K] (h : UnitaryFieldData 2 1 K)
    {n : ℕ} (hn : 4 ≤ n) {C : GL (Fin n) K} (hC : IsPrimeFormGram C)
    [Group.IsPerfect (gramSU h (C : Matrix (Fin n) (Fin n) K))]
    (hZ : normOneScalars h (gramSU h (C : Matrix (Fin n) (Fin n) K)) n =
      Subgroup.center (gramSU h (C : Matrix (Fin n) (Fin n) K)))
    (α : MulAut (gramSU h (C : Matrix (Fin n) (Fin n) K)))
    (ω : Kˣ) (hω : ω ≠ 1)
    (z : gramSU h (C : Matrix (Fin n) (Fin n) K))
    (hz : z.val = GeneralLinearGroup.scalar (Fin n) ω) (hfix : α z = z) :
    ∃ A : primeFormUnitary h (C : Matrix (Fin n) (Fin n) K),
      α = primeFormConjSU h (C : Matrix (Fin n) (Fin n) K) A := by
  let M := (C : Matrix (Fin n) (Fin n) K)
  let H := gramSU h M
  let S := normOneScalars h H n
  let π := QuotientGroup.mk' S
  have hSmap : S.map α.toMonoidHom = S := by
    change (normOneScalars h H n).map α.toMonoidHom = normOneScalars h H n
    rw [hZ]
    exact Subgroup.map_center_eq α
  let αbar : MulAut (primeFormP h M) := QuotientGroup.congr S S α hSmap
  have hsmall : ¬(n = 3 ∧ (2 : ℕ) ^ 1 = 2) := fun hh => by omega
  obtain ⟨φ,⟨A,hA⟩,_⟩ := existsUnique_primeFormFieldFactor h hC (by omega) hsmall αbar
  let β := primeFormConjSU h M A * primeFormFieldSU h hC φ
  have hCen : π.ker ≤ Subgroup.center H := by
    rw [show π.ker = S from QuotientGroup.ker_mk' S]
    exact normOneScalars_le_center h H n
  have hαβ : α.toMonoidHom = β.toMonoidHom := by
    apply eq_of_comp_eq_of_isPerfect hCen
    ext g
    change π (α g) = π (β g)
    have he := congrArg (fun F : MulAut (primeFormP h M) => F (π g)) hA
    change αbar (π g) =
      (primeFormConjHom h M A * primeFormFieldHom h hC φ) (π g) at he
    rw [MulAut.mul_apply] at he
    change (QuotientGroup.congr S S α hSmap) (g : primeFormP h M) =
      primeFormConjAut h M A (primeFormFieldAut h hC φ (g : primeFormP h M)) at he
    rw [QuotientGroup.congr_mk, primeFormFieldAut_mk, primeFormConjAut_mk] at he
    exact he
  have hβ : β z = z := by
    have he := congrArg (fun f : H →* H => f z) hαβ
    change α z = β z at he
    exact he.symm.trans hfix
  have hCφ : glAut φ z.val = GeneralLinearGroup.scalar (Fin n) (Units.map φ.toMonoidHom ω) := by
    apply Units.ext
    rw [hz,coe_glAut,GeneralLinearGroup.coe_scalar,GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply,Matrix.scalar_apply,Matrix.diagonal_map (map_zero φ), Units.coe_map]
    rfl
  have heq := congrArg Subtype.val hβ
  change A.val * glAut φ z.val * A.val⁻¹ = z.val at heq
  rw [hCφ, ← GeneralLinearGroup.scalar_commute, mul_assoc, mul_inv_cancel, mul_one, hz] at heq
  let i : Fin n := ⟨0, by omega⟩
  have hscalar := congrArg (fun T : GL (Fin n) K => T i i) heq
  have hφ : φ = 1 := fourField_aut_eq_one_of_fix (by simpa using h.card) ω hω φ
    (by simpa [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply_eq] using hscalar)
  refine ⟨A,?_⟩
  apply MulEquiv.ext
  intro g
  have e := congrArg (fun f : H →* H => f g) hαβ
  change α g = primeFormConjSU h M A (primeFormFieldSU h hC φ g) at e
  rw [hφ] at e
  have he : primeFormFieldSU h hC (1 : K ≃+* K) g = g := by
    apply Subtype.ext
    change glAut 1 g.val = g.val
    rw [map_one]
    rfl
  simpa only [he] using e

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
