import AdditiveDichotomyRebuild.NativeParityActualRankThree
import AdditiveDichotomyRebuild.NativeParityLabelIrreducibility
import AdditiveDichotomyRebuild.NativeMultiplicityMoments
import AdditiveDichotomyRebuild.NativePauliInvariantQuadratic

/-! The binary commutator form refines canonically when the actual
operators are bilinear similitudes. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeExtraspecialOperatorBasis
open NativeExtraspecialPauliFrameProjective NativeExtraspecialPauliFrameBilinear
open NativeSymplecticPauliNormalization
open NativePauliNormalizerTrace QuadraticMap
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration (zero_or_one_zmod)
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.LocalAnalysis.GLTheoremB NativeMultiplicityMoments Representation
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable {d : ℕ} {Γ : Type} [Group Γ] [Fintype Γ]

local instance quadraticFormBinaryLabel : Fact (∀ p : Label d, p*p = 1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd
    (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

/-- A normalized source form provides the actual invariant quadratic form
on the original binary quotient, in the original label coordinates. -/
theorem canonicalLabelQuotient_preserves_refinement
    (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hs : ∀ p, labelProjective s p ∈ sectorImage u)
    (F : SourceFormNormalization.SourceData Γ ι) (hF : F.representation = u)
    (hnd : FiniteMoment.IsNondegenerateForm F.form) :
    ∃ Q : QuadraticForm (ZMod 2) (HyperbolicSpace d),
      canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup Q ∧
      (polarBilin Q).Nondegenerate ∧
      (∀ p q : Label d, binaryValue s p q = polar Q p.toAdd q.toAdd) ∧
      ∀ e : ℂ, F.form.transpose = e • F.form →
        (cs Q : ℂ) = e * (Fintype.card ι : ℂ) := by
  let α : HyperbolicLinear d →* MulAut (Label d) :=
    { toFun := labelAut
      map_one' := MulEquiv.ext fun _ => rfl
      map_mul' _ _ := MulEquiv.ext fun _ => rfl }
  let a := α.comp (canonicalLabelAction s u hn)
  have ha (g : Γ) : RealizesAction s (u g) (a g) := by
    change RealizesAction s (u g) (labelAut (canonicalLabelAction s u hn g))
    exact canonicalLabelProjection_realizes s u hn g
  have hbu : IsUnit F.form :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr hnd)
  have hpres₀ : FormMultiplierCharacter.PreservesFormProjectively u F.form := by
    rw [← hF]
    exact F.projective_form
  have hpres₁ : FormMultiplierCharacter.PreservesFormProjectively u hbu.unit.val := by
    rw [hbu.unit_spec]
    exact hpres₀
  obtain ⟨Q,hQ,hpres,htrace⟩ := exists_invariant_pauli_refinement s u a ha hs hbu.unit hpres₁
  let e := NativePauliEvenToUnary.naturalLabelEquiv d
  let Q' := Q.comp e.symm.toLinearMap
  have hp (x y : HyperbolicSpace d) :
      polarBilin Q' x y = form s (e.symm x) (e.symm y) := by
    rw [polarBilin_comp,hQ]
    rfl
  refine ⟨Q',?_,⟨?_,?_⟩,(fun p q => ?_),?_⟩
  · rintro _ ⟨g,rfl⟩
    exact TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr
      (fun x => hpres g (e.symm x).toMul)
  · intro x hx
    have hz := (form_nondegenerate s).1 (e.symm x) (fun y => by
      obtain ⟨z,rfl⟩ := e.symm.surjective y
      rw [← hp,hx])
    exact e.symm.injective (hz.trans (map_zero e.symm).symm)
  · intro x hx
    have hz := (form_nondegenerate s).2 (e.symm x) (fun y => by
      obtain ⟨z,rfl⟩ := e.symm.surjective y
      rw [← hp,hx])
    exact e.symm.injective (hz.trans (map_zero e.symm).symm)
  · rw [← polarBilin_apply_apply,hp]
    rfl
  · intro ε hε
    have h₁ := bilinearAdjoint_trace_of_transpose hbu.unit ε (by simpa only [hbu.unit_spec] using hε)
    rw [htrace] at h₁
    rw [cs_eq_sum,Int.cast_sum]
    let f : Label d ≃ HyperbolicSpace d :=
      (Equiv.refl (Label d)).trans e.toEquiv
    calc
      _ = ∑ x : HyperbolicSpace d, sign (Q' x) := by
        apply Finset.sum_congr rfl
        intro x _
        rcases zero_or_one_zmod (Q' x) with hx | hx <;> norm_num [hx,show (1 : ZMod 2).val = 1 by decide]
      _ = ∑ p : Label d, sign (Q (Additive.ofMul p)) := by
        exact Fintype.sum_equiv f.symm _ _ (fun x => rfl)
      _ = _ := h₁

/-- The orthogonal or symplectic type of the original form is exactly
the Arf sign of the induced binary Pauli quadratic form. -/
theorem canonical_classical_quadratic
    (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hs : ∀ p, labelProjective s p ∈ sectorImage u)
    (F : SourceFormNormalization.SourceData Γ ι) (hF : F.representation = u)
    (hnd : FiniteMoment.IsNondegenerateForm F.form)
    (hcard : Fintype.card ι = 2^d) (ε : Bool)
    (hε : F.form.transpose = (if ε then (1 : ℂ) else -1) • F.form) :
    ∃ Q : QuadraticForm (ZMod 2) (HyperbolicSpace d),
      IsStdSpace ε Q d ∧
      canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup Q ∧
      ∀ p q : Label d, binaryValue s p q = polar Q p.toAdd q.toAdd := by
  obtain ⟨Q,hO,hQ,hpair,htrace⟩ := canonicalLabelQuotient_preserves_refinement s u hn hs F hF hnd
  have hPolar : PolarNondeg Q := PolarNondeg.of_forall fun x hx =>
    hQ.1 x (fun y => by simpa only [polarBilin_apply_apply] using hx y)
  obtain ⟨δ,m,hS,hm⟩ := exists_isStdSpace Q hPolar
  have he := finrank_of_isStdSpace_arf hS hm
  have hdim : Module.finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  rw [hdim] at he
  have hmd : m = d := by omega
  subst m
  have ht := htrace _ hε
  rw [cs_of_isStdSpace hS hm,hcard] at ht
  have hnz : (2 : ℂ)^d ≠ 0 := pow_ne_zero _ (by norm_num)
  have hδε : δ = ε := by
    cases δ <;> cases ε
    · rfl
    · have heq : -(2 : ℂ)^d = (2 : ℂ)^d := by push_cast at ht; simpa using ht
      exact (hnz (neg_eq_self.mp heq)).elim
    · have heq : -(2 : ℂ)^d = (2 : ℂ)^d := by push_cast at ht; simpa using ht.symm
      exact (hnz (neg_eq_self.mp heq)).elim
    · rfl
  exact ⟨Q,hδε ▸ hS,hO,hpair⟩

/-- The original normalized fourth-moment-three sector with a represented
Pauli system has an irreducible binary action, without choosing a simple core. -/
theorem canonicalLabel_irr_of_form_moment_three {k : ℕ} (hk : 1 ≤ k)
    (s : System (Label (k+1)) ι) (ρ : Γ →* Matrix.unitaryGroup ι ℂ)
    (hn : ∀ g, project (NativeMultiplicityMoments.matrixUnits ρ g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hs : ∀ p, labelProjective s p ∈ sectorImage (NativeMultiplicityMoments.matrixUnits ρ))
    (hF : NormalizedFiniteFormImage ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    IsIrreducible (labelRepresentation (canonicalLabelQuotient s
      (NativeMultiplicityMoments.matrixUnits ρ) hn)) := by
  let u := NativeMultiplicityMoments.matrixUnits ρ
  obtain ⟨F,hF,hFn,-⟩ := hF
  obtain ⟨Q,hO,hnd,_,_⟩ := canonicalLabelQuotient_preserves_refinement s u hn hs F hF hFn
  have hPolar : PolarNondeg Q := PolarNondeg.of_forall fun x hx =>
    hnd.1 x (fun y => by simpa only [polarBilin_apply_apply] using hx y)
  obtain ⟨ε,a,hA,ha⟩ := exists_isStdSpace Q hPolar
  have he := finrank_of_isStdSpace_arf hA ha
  rw [Module.finrank_prod] at he
  have hdim : Module.finrank (ZMod 2) (BinarySpace (k+1)) = k+1 := by simp [BinarySpace]
  change Module.finrank (ZMod 2) (BinarySpace (k+1)) +
    Module.finrank (ZMod 2) (BinarySpace (k+1)) = 2*a at he
  rw [hdim] at he
  have hka : a = k+1 := by omega
  subst a
  exact labelRepresentation_irreducible_of_rank_three hk hA
    (canonical_rank_three_transitive_of_moment_three hk hA s u hn hO
      (fun g => ⟨Matrix.mem_unitaryGroup_iff'.mp (ρ g).property,
        Matrix.mem_unitaryGroup_iff.mp (ρ g).property⟩) hm)

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
