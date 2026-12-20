import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingTripleBound
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingTripleSeparation

/-! The actual odd-dimensional unitary fourth-moment-two image cannot
have an alternating simple socle. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv NativeResidualAlmostSimple
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives FiniteMomentCommutant
open Representation Module
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : AlmostSimpleData (G ⧸ Subgroup.center G)}
variable {n : ℕ} {e : A.simpleSubgroup ≃* AltGroup n}

private theorem conjugation_mul_action
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (g : G) (P Q : Mat ι) :
    conjugationRepresentation (matrixUnitHom ρ) g (P * Q) =
      conjugationRepresentation (matrixUnitHom ρ) g P *
        conjugationRepresentation (matrixUnitHom ρ) g Q := by
  let u := matrixUnitHom ρ g
  let U : Mat ι := u.val
  let V : Mat ι := (u⁻¹).val
  have hv : V * U = 1 := u.inv_val
  change U * (P * Q) * V = (U * P * V) * (U * Q * V)
  symm
  calc
    _ = U * P * (V * U) * Q * V := by simp only [mul_assoc]
    _ = _ := by rw [hv, mul_one]; simp only [mul_assoc]

private theorem plus_minus_trace_zero [Fintype G]
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ) (hn : 8 ≤ n)
    (x y : AlternatingThreeCycles n) :
    Matrix.trace ((alternatingCycleTracelessPlus s ρ x).val *
      alternatingCycleMinus s ρ y) = 0 := by
  obtain ⟨p,hp₁,hp₂⟩ := alternatingTriple_separating_permutation hn x y
  let g := s.lift p
  let u := matrixUnitHom ρ g
  let σ := conjugationRepresentation (matrixUnitHom ρ)
  let P := (alternatingCycleTracelessPlus s ρ x).val
  let D := alternatingCycleMinus s ρ y
  have hgp : s.conjugation g = p.val := s.conjugation_lift p
  have hP : σ g P = P := by
    have h := alternating_tracelessPlus_conjugation s ρ g x
    rw [hgp] at h
    rcases AlternatingThreeCycles.same_support hp₁.symm with h₁ | h₁
    · rwa [h₁] at h
    · rwa [h₁, alternating_tracelessPlus_reverse] at h
  have hD : σ g D = -D := by
    have h := alternatingCycleMinus_conjugate s ρ g y
    rwa [hgp, hp₂, alternatingCycleMinus_reverse] at h
  have h := conjugation_mul_action ρ g P D
  change σ g (P * D) = σ g P * σ g D at h
  rw [hP, hD, mul_neg] at h
  have ht := congrArg Matrix.trace h
  change Matrix.trace ((u : Mat ι) * (P * D) * (↑u⁻¹ : Mat ι)) = _ at ht
  rw [Matrix.trace_units_conj, Matrix.trace_neg] at ht
  linear_combination ht / 2

/-- The actual signs of the triple cycle operators obstruct an
irreducible trace-zero conjugation representation. -/
theorem no_alternating_socle_of_moment_two_of_lift [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hd : 2 ≤ Fintype.card ι) (hn : 8 ≤ n)
    (s : AlternatingSocleLift A n e)
    (hPlus : ∀ x, alternatingCycleTracelessPlus s ρ x ≠ 0) : False := by
  obtain ⟨y⟩ := threeCycles_nonempty (n := n) (by omega)
  let σ := (traceZeroSubrepresentation (matrixUnitHom ρ)).toRepresentation
  let : IsIrreducible σ := traceZero_irreducible ρ (by omega) hm
  have hc (g : G) (x : AlternatingThreeCycles n) :
      σ g (alternatingCycleTracelessPlus s ρ x) =
        alternatingCycleTracelessPlus s ρ (x.conjugate (s.conjugation g)) :=
    Subtype.ext (alternating_tracelessPlus_conjugation s ρ g x)
  have hspan := span_cycles_eq_top σ s.conjugation (alternatingCycleTracelessPlus s ρ)
    hc ⟨y, hPlus y⟩
  let D := alternatingCycleMinus s ρ y
  let T : TraceZero ι →ₗ[ℂ] ℂ :=
    { toFun := fun M => Matrix.trace (M.val * D)
      map_add' := fun X Y => by simp only [Submodule.coe_add, add_mul, Matrix.trace_add]
      map_smul' := fun c X => by simp only [RingHom.id_apply, Submodule.coe_smul, Matrix.smul_mul, Matrix.trace_smul] }
  have htrace : Matrix.trace D = 0 := alternatingCycleMinus_trace_zero s ρ (by omega) y
  have hsub : Submodule.span ℂ (Set.range (alternatingCycleTracelessPlus s ρ)) ≤ T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact plus_minus_trace_zero s ρ hn x y
  rw [hspan] at hsub
  have hAll (M : Mat ι) : Matrix.trace (M * D) = 0 := by
    let c := Matrix.trace M / (Fintype.card ι : ℂ)
    let M' : TraceZero ι := ⟨M - c • 1, by
      change Matrix.trace (M - c • 1) = 0
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      dsimp only [c]
      rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]⟩
    have h := hsub (show M' ∈ (⊤ : Submodule ℂ (TraceZero ι)) from Submodule.mem_top)
    change Matrix.trace ((M - c • 1) * D) = 0 at h
    rwa [sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, htrace, smul_zero, sub_zero] at h
  have hD : D = 0 := Matrix.ext_iff_trace_mul_left.mpr (fun M => by
    rw [hAll, mul_zero, Matrix.trace_zero])
  exact alternatingCycleMinus_ne_zero s ρ hf y hD

/-- An actual faithful odd-dimensional moment-two representation has
no alternating simple socle at degree at least 32. The signed and
unsigned 3-cycle operators are orthogonal under the trace pairing. -/
theorem no_alternating_socle_of_moment_two_odd [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (ho : Odd (Fintype.card ι)) (hd : 32 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {n : ℕ}
    (e : A.simpleSubgroup ≃* AltGroup n) : False := by
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hm]; norm_num
  by_cases hn : 8 ≤ n
  · obtain ⟨s⟩ := nonempty_alternatingSocleLift_odd ρ hf hM ho A hn e
    exact no_alternating_socle_of_moment_two_of_lift ρ hf hm (by omega) hn s
      (alternatingCycleTracelessPlus_ne_zero s ρ (by omega) ho hf)
  · exact no_small_alternating_socle_of_small_fourth_moment ρ hM hd A (by omega) e

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
