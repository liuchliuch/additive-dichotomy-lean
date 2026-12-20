import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenPointSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpFourEvenPointSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenDyadicArithmetic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixedIrreducible

/-! Both actual dyadic fourth-moment branches exclude the even
extension-field symplectic family, including its rank-two graph action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem even_psp_scaled_point_trace_dyadic [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hd : Fintype.card ι = 2^j)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation] (hW : 2 < finrank ℂ W.toSubmodule)
    (hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a f : ℕ} (ha : 2 ≤ a) (hf : 2 ≤ f)
    (hK : LieModel K .PSp a 2 f) :
    let q := (2:ℂ)^f
    let x := q^a
    let N := (x^2-1)/(q-1)
    let D := (finrank ℂ W.toSubmodule:ℂ)
    ∃ b : ℕ, D=(b:ℂ)*(N-1) ∨ 2*D=(b:ℂ)*(N-1+x) ∨ 2*D=(b:ℂ)*(N-1-x) := by
  by_cases ha₂ : a=2
  · subst a
    obtain ⟨b,-,hb⟩ := psp_four_even_point_trace_cases_of_component_at_odd_or_dyadic_degree
      ρ hρ (Or.inr ⟨j,hd⟩) W hW hmem A e hf hK
    exact ⟨b,hb⟩
  · obtain h := psp_even_extension_point_trace_cases_of_component_at_odd_or_dyadic_degree
      ρ hρ (Or.inr ⟨j,hd⟩) W (by omega) hmem A e (by omega) hf hK
    refine ⟨1,?_⟩
    simpa only [Nat.cast_one,one_mul] using h

/-- No even extension-field PSp socle occurs in the actual unitary
fourth-moment-two dyadic representation. -/
theorem no_psp_even_extension_socle_of_moment_two_dyadic
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 1 ≤ j) (hd : Fintype.card ι = 2^j)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a f : ℕ} (ha : 2 ≤ a) (hf : 2 ≤ f)
    (hK : LieModel K .PSp a 2 f) : False := by
  have hd₂ : 2 ≤ Fintype.card ι := by
    rw [hd]
    exact (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) hj)
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have : IsIrreducible W.toRepresentation := traceZero_irreducible ρ hd₂ hm
  have hW : 2 < finrank ℂ W.toSubmodule := by
    change 2 < finrank ℂ (TraceZero ι)
    rw [finrank_traceZero]
    have h := Nat.pow_le_pow_left hd₂ 2
    omega
  obtain ⟨b,h⟩ := even_psp_scaled_point_trace_dyadic ρ hρ hd W hW
    (fun β v => (traceFree (rootAverage ρ β v)).property) A e ha hf hK
  have hdim : (finrank ℂ W.toSubmodule:ℂ)=((2:ℂ)^j)^2-1 := by
    change (finrank ℂ (TraceZero ι):ℂ)=_
    rw [finrank_traceZero,Nat.cast_sub (by have := Nat.pow_le_pow_left hd₂ 2; omega),hd]
    push_cast
    rfl
  rw [hdim] at h
  exact no_even_psp_scaled_point_trace_of_dyadic_degree (by omega : 1 ≤ a) hf hj b h

/-- The same exclusion for the actual form-preserving dyadic image,
with either invariant bilinear sign. -/
theorem no_psp_even_extension_socle_of_moment_three_dyadic
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 3 ≤ j) (hd : Fintype.card ι = 2^j)
    (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a f : ℕ} (ha : 2 ≤ a) (hf : 2 ≤ f)
    (hK : LieModel K .PSp a 2 f) : False := by
  have hd₈ : 8 ≤ Fintype.card ι := by
    rw [hd]
    exact (by decide : 8 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) hj)
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨u,rfl⟩,hsgn⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB hm
  obtain ⟨s,hs,hsB⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧
      (u:Mat ι).transpose=(s:ℂ) • (u:Mat ι) := by
    rcases hsgn with h|h
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one,one_smul] using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using h⟩
  have hsC : (s:ℂ)=1 ∨ (s:ℂ)= -1 := by rcases hs with rfl|rfl <;> norm_num
  have hsC2 : (s:ℂ)^2=1 := by rcases hs with rfl|rfl <;> norm_num
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) u hB
  have : IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ (by omega) u hsC hsB hB hm
  have hdim : (finrank ℂ W.toSubmodule:ℂ) =
      (Fintype.card ι:ℂ)*((Fintype.card ι:ℂ)+(s:ℂ))/2-1 := finrank_formFixedTraceless u hsC2 hsB
  have hW : 2 < finrank ℂ W.toSubmodule := by
    have hc : 2*((finrank ℂ W.toSubmodule:ℂ)+1)=(Fintype.card ι:ℂ)*((Fintype.card ι:ℂ)+(s:ℂ)) := by
      rw [hdim]
      ring
    have hI : 2*((finrank ℂ W.toSubmodule:ℤ)+1) =
        (Fintype.card ι:ℤ)*((Fintype.card ι:ℤ)+s) := by exact_mod_cast hc
    have hd' : (8:ℤ) ≤ (Fintype.card ι:ℤ) := by exact_mod_cast hd₈
    have he' : (7:ℤ) ≤ (Fintype.card ι:ℤ)+s := by rcases hs with rfl|rfl <;> omega
    have hmin := mul_le_mul hd' he' (by norm_num : (0:ℤ) ≤ 7) (by omega : 0 ≤ (Fintype.card ι:ℤ))
    omega
  have hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule := by
    intro F _ _ a β v
    change (traceFree (rootAverage ρ β v)).val ∈ formFixedTraceless u
    apply (mem_formFixedTraceless u _).mpr
    refine ⟨(traceFree _).property,?_⟩
    have hA : formAdjoint u (rootAverage ρ β v)=rootAverage ρ β v := by
      let z := matrixUnitHom ρ
      have hterm (t : F) : formAdjoint u (ρ (β (spTransvection v t))).val =
          (ρ (β (spTransvection v (-t)))).val := by
        change formAdjoint u (z (β (spTransvection v t)):Mat ι) =
          (z (β (spTransvection v (-t))):Mat ι)
        rw [formAdjoint_representation z u hB,←map_inv β,spTransvection_inv]
      unfold rootAverage
      simp only [map_smul,map_sum,hterm]
      congr 1
      exact Function.Bijective.sum_comp (Equiv.neg F).bijective
        (fun t : F => (ρ (β (spTransvection v t))).val)
    let M := rootAverage ρ β v
    change formAdjoint u (M-(Matrix.trace M/(Fintype.card ι:ℂ)) • 1) =
      M-(Matrix.trace M/(Fintype.card ι:ℂ)) • 1
    rw [map_sub,map_smul,formAdjoint_one,show formAdjoint u M = M from hA]
  obtain ⟨b,h⟩ := even_psp_scaled_point_trace_dyadic ρ hρ hd W hW hmem A e ha hf hK
  rw [hdim,hd] at h
  push_cast at h
  exact no_even_psp_scaled_form_trace_of_dyadic_degree (by omega : 1 ≤ a) hf hj hs b h

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
