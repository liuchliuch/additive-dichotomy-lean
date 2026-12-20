import AdditiveDichotomyRebuild.NativePauliRankThreeCore
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSemilinear
import CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.Bridge
import CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.SmallCases
import CFSG.LocalAnalysis.GLTheoremB.UniqDefs

/-! Specialization of the affine rank-three alternatives to the rank
ranges in the Pauli argument. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.LocalAnalysis.GLTheoremB CFSG.Assembly.LowTwoRank
open scoped commutatorElement

noncomputable section

variable {V K : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype V] [DecidableEq V] [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-- The natural unitary subgroup is normal in the actual label group,
with its matrix action transported to the binary labels. -/
def NaturalUnitaryCore (K : Type) [Field K] [Finite K] [CharP K 2]
    (j : ℕ) (Q : Subgroup (V ≃ₗ[ZMod 2] V)) : Prop :=
  ∃ e : V ≃+ (Fin j → K),
    ∃ ρ : naturalSU K j →* Q, Function.Injective ρ ∧ ρ.range.Normal ∧
      ∀ g x, e ((ρ g).val x) = g • e x

/-- The four alternatives needed from the affine rank-three theorem. The semilinear case is an embedding into the actual semilinear group. -/
def RankThreeAlternatives (K : Type) [Field K] [Finite K] [CharP K 2]
    (A : QuadraticForm (ZMod 2) V) (j : ℕ)
    (Q : Subgroup (V ≃ₗ[ZMod 2] V)) : Prop :=
  elementaryGroup A ≤ Q ∨
    (∃ ρ : Q →* gammaL1 (2*j), Function.Injective ρ) ∨
      NaturalUnitaryCore K j Q ∨ j = 3 ∨ j = 4

omit [Fintype V] [DecidableEq V] in
/-- The standard orthogonal core in its actual action on labels. -/
theorem orthogonal_core_of_containment {k : ℕ} (hk : 2 ≤ k) {ε : Bool}
    (A : QuadraticForm (ZMod 2) V) (hstd : IsStdSpace ε A (k+1))
    (Q : Subgroup (V ≃ₗ[ZMod 2] V))
    (hA : ∀ (g : Q) (x : V), A (g.val x) = A x)
    (hΩ : elementaryGroup A ≤ Q) :
    ((elementaryGroup A).subgroupOf Q).Normal ∧
      IsOmegaTwo ε (k+1) ↥(elementaryGroup A) ∧
      IsSimpleGroup ↥(elementaryGroup A) ∧
      (∃ a b : ↥(elementaryGroup A), a*b ≠ b*a) := by
  have hn : ((elementaryGroup A).subgroupOf Q).Normal := by
    refine (Subgroup.normal_subgroupOf_iff hΩ).mpr ?_
    intro g h hg hh
    exact conj_mem_elementaryGroup
      (show h ∈ TauCeti.QuadraticMap.orthogonalGroup A from hA ⟨h,hh⟩) hg
  have hmodel : IsOmegaTwo ε (k+1) ↥(elementaryGroup A) := by
    cases ε
    · obtain ⟨e,he⟩ := hstd
      exact ⟨(Subgroup.equivMapOfInjective _ (conjAut e).toMonoidHom (conjAut e).injective).trans
        ((MulEquiv.subgroupCongr (statedOmega_map_glEquiv_minus (by omega) e he).symm).trans
          (Subgroup.equivMapOfInjective _ (glEquivStd _).toMonoidHom (glEquivStd _).injective).symm)⟩
    · obtain ⟨e,he⟩ := hstd
      exact ⟨(Subgroup.equivMapOfInjective _ (conjAut e).toMonoidHom (conjAut e).injective).trans
        ((MulEquiv.subgroupCongr (statedOmega_map_glEquiv_plus (by omega) e he).symm).trans
          (Subgroup.equivMapOfInjective _ (glEquivStd _).toMonoidHom (glEquivStd _).injective).symm)⟩
  obtain ⟨hfd,hd,hnd⟩ : FiniteDimensional (ZMod 2) V ∧ Module.finrank (ZMod 2) V = 2*(k+1) ∧
      (QuadraticMap.polarBilin A).Nondegenerate := by
    cases ε
    · obtain ⟨e,he⟩ := hstd
      exact isometry_minus_facts (by omega) e he
    · obtain ⟨e,he⟩ := hstd
      exact isometry_plus_facts e he
  let _ := hfd
  have hsimple := isSimpleGroup_elementaryGroup_of_six_le_finrank hnd (by omega)
  refine ⟨hn,hmodel,hsimple,?_⟩
  by_contra! hc
  let _ := hsimple.toNontrivial
  obtain ⟨x,hx⟩ := exists_ne (1 : elementaryGroup A)
  have he := commutator_elementaryGroup_eq_top_f2 hnd (by omega)
  have hx' : x ∈ commutator ↥(elementaryGroup A) := he ▸ Subgroup.mem_top x
  have hle : commutator ↥(elementaryGroup A) ≤ ⊥ := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hc g h
  exact hx (Subgroup.mem_bot.mp (hle hx'))

omit [DecidableEq K] in
/-- The semilinear and exceptional alternatives are excluded in all
three stated rank ranges. -/
theorem omega_or_naturalUnitary_of_rank_three_alternatives
    {k : ℕ} (hk : 4 ≤ k) (hr : Odd (k+1) ∨ ∃ a, 4 ≤ a ∧ k+1 = 2^a)
    {ε : Bool} (A : QuadraticForm (ZMod 2) V) (hstd : IsStdSpace ε A (k+1))
    (Q : Subgroup (V ≃ₗ[ZMod 2] V))
    (hA : ∀ (g : Q) (x : V), A (g.val x) = A x)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (halt : RankThreeAlternatives K A (k+1) Q) :
    elementaryGroup A ≤ Q ∨ NaturalUnitaryCore K (k+1) Q := by
  classical
  rcases halt with hΩ | hg | hSU | hsmall
  · exact Or.inl hΩ
  · let _ : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective
      (fun g : V ≃ₗ[ZMod 2] V => (g : V → V)) DFunLike.coe_injective
    let _ : Fintype Q := Fintype.ofFinite Q
    obtain ⟨ρ,hρ⟩ := hg
    have horder := dvd_semilinear_order_of_injective (by omega : 2*(k+1) ≠ 0) ρ hρ
    rw [Nat.card_eq_fintype_card] at horder
    obtain ⟨_,p,hp⟩ := exists_quadratic_level_witnesses (by omega) hstd
    have hp0 : p ≠ 0 := fun h => hp (h ▸ map_zero A)
    have hNZ : ∀ x, A x ≠ 0 → ∃ g : Q, g.val p = x := by
      intro x hx
      have hx0 : x ≠ 0 := fun h => hx (h ▸ map_zero A)
      exact htrans p x hp0 hx0 ((zero_or_one_zmod (A p)).resolve_left hp |>.trans
        ((zero_or_one_zmod (A x)).resolve_left hx).symm)
    exfalso
    rcases hr with hodd | ⟨a,ha,hpow⟩
    · exact no_semilinear_order_of_odd_model hk hodd A hstd Q.subtype hA p hp hNZ horder
    · exact no_semilinear_order_of_power_two_model ha hpow A hstd Q.subtype hA p hp hNZ horder
  · exact Or.inr hSU
  · omega

/-- In odd plus rank the natural unitary alternative is excluded, so
containment of the actual normal simple orthogonal core follows. -/
theorem omega_of_odd_plus_rank_three_alternatives
    {k : ℕ} (hk : 4 ≤ k) (hodd : Odd (k+1)) (hK : Fintype.card K = 4)
    (A : QuadraticForm (ZMod 2) V) (hstd : IsStdSpace true A (k+1))
    (Q : Subgroup (V ≃ₗ[ZMod 2] V))
    (hA : ∀ (g : Q) (x : V), A (g.val x) = A x)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (halt : RankThreeAlternatives K A (k+1) Q) : elementaryGroup A ≤ Q := by
  rcases omega_or_naturalUnitary_of_rank_three_alternatives hk (Or.inl hodd) A hstd Q hA htrans
    halt with hΩ | ⟨e,ρ,_,_,he⟩
  · exact hΩ
  · exact (no_naturalSU_odd_plus hk hodd hK A hstd e.toEquiv e.map_zero (Q.subtype.comp ρ) he
      (fun g x => hA (ρ g) x)).elim

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
