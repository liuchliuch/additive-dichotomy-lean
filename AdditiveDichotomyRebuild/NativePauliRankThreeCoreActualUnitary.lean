import AdditiveDichotomyRebuild.NativeParityActualRankThree
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOrbitDivisor
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEvenUnitaryParameters
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreUnitaryDegree
import CFSG.LocalAnalysis.ComponentInitial.BinaryNonsingularStabilizer

/-! Verify the surviving even unitary parameters inside the original
rank-three Pauli quotient, using the actual degree of its binary action. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module QuadraticMap
open NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds CFSG.Timmesfeld

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- Identify the actual even projective unitary parameters once the
sign-dependent primitive orbit period occurs in the automorphism group. -/
theorem rank_three_even_unitary_socle_parameters_of_primitive
    {k : ℕ} (hk : 4 ≤ k) (hp : (k+1).Prime) {ε : Bool}
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (Q : Subgroup (HyperbolicLinear (k+1))) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (N : Subgroup Q)
    (hAut : ∀ r, IsPrimitivePrimeDivisor r (if ε then k+1 else 2*(k+1)) →
      r ∣ Nat.card (MulAut N))
    {n f : ℕ} (hmodel : LieModel N .PSU n 2 f) :
    ε = false ∧ f = 1 ∧ n = k+1 := by
  classical
  let : Finite (HyperbolicSpace (k+1)) := Module.finite_of_finite (ZMod 2)
  let : Finite N := Subtype.finite
  let B := polarBilin A
  have hAlt : B.IsAlt := by
    intro v
    change polarBilin A v v = 0
    rw [polarBilin_apply_apply,polar_self]
    exact (show ∀ t : ZMod 2, 2 • t = 0 by decide) (A v)
  let J := TauCeti.BilinForm.isometryGroup B
  have hle : Q ≤ J := by
    intro g hg
    apply TauCeti.BilinForm.mem_isometryGroup_iff.mpr
    intro v w
    have he := TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO hg)
    simp only [B,polarBilin_apply_apply,polar,← map_add g,he]
  have hdim : finrank (ZMod 2) (HyperbolicSpace (k+1)) = 2*(k+1) := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  have hnd := standard_quadratic_nondegenerate (by omega : 1 ≤ k) hA
  obtain ⟨EJ⟩ := BinaryStabilizer.nonempty_isometryGroup_mulEquiv_statedSp hAlt hnd hdim
  let j := (Subgroup.inclusion hle).comp N.subtype
  have hSp : Nat.card N ∣ Nat.card (StatedSp (k+1) (ZMod 2)) := by
    rw [← Nat.card_congr EJ.toEquiv]
    exact Subgroup.card_dvd_of_injective j ((Subgroup.inclusion_injective hle).comp N.subtype_injective)
  obtain ⟨-,hf,hn',hsmall⟩ := hmodel.admissible
  obtain ⟨he,hf',hr | hr⟩ := even_unitary_parameters_of_rank_three_primitive hp (by omega) hn' hf
    hmodel (fun h => hsmall (Prod.ext h.1 h.2)) hSp hAut
  · exact ⟨he,hf',hr⟩
  · exfalso
    subst n
    subst f
    obtain ⟨-,K,hKfield,hKfin,hK,⟨E⟩⟩ := hmodel.statedClassicalModel_of_ne_zero (by omega)
    let : Field K := hKfield
    let : Finite K := hKfin
    have hK4 : Nat.card K = 4 := by simpa using hK
    let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two
      (by decide : 1 ≤ 2) hK4
    let L : (HyperbolicSpace (k+1) ≃ₗ[ZMod 2] HyperbolicSpace (k+1)) →*
        Module.End (ZMod 2) (HyperbolicSpace (k+1)) :=
      { toFun := fun g => g.toLinearMap
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let ρ := L.comp (Q.subtype.comp (N.subtype.comp E.symm.toMonoidHom))
    have hρ : Function.Injective ρ := LinearEquiv.toLinearMap_injective.comp
      (Q.subtype_injective.comp (N.subtype_injective.comp E.symm.injective))
    exact no_psu_at_even_degree_one_above_binary_half_rank (d := k+1) (by omega)
      (hp.odd_of_ne_two (by omega)) hK4 ρ hρ hdim


/-- An even-characteristic projective unitary socle model can only have the
minus sign and the original logical degree, over the field of four elements. -/
theorem canonical_rank_three_even_unitary_socle_parameters
    {k : ℕ} (hk : 4 ≤ k) (hp : (k+1).Prime) {ε : Bool}
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal :
      canonicalLabelQuotient s u hn →* MulAut N))
    {n f : ℕ} (hmodel : LieModel N .PSU n 2 f) : ε = false ∧ f = 1 ∧ n = k+1 := by
  classical
  let Q := canonicalLabelQuotient s u hn
  let : Fintype Q := Fintype.ofSurjective (canonicalLabelProjection s u hn)
    (canonicalLabelProjection_surjective s u hn)
  let : Finite N := Subtype.finite
  have hpres (g : Q) (v : HyperbolicSpace (k+1)) : A (g.val v) = A v :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) v
  have hT := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k) hA s u hn hO hU hm
  have htrans (x y : HyperbolicSpace (k+1)) (hx : A x ≠ 0) (hy : A y ≠ 0) :
      ∃ g : Q, g.val x = y :=
    hT x y (fun h => hx (h ▸ map_zero A)) (fun h => hy (h ▸ map_zero A))
      (((zero_or_one_zmod (A x)).resolve_left hx).trans
        ((zero_or_one_zmod (A y)).resolve_left hy).symm)
  have hAut := (sign_factor_dvd_card_of_nonsingular_transitive hA Q.subtype hpres htrans).trans
    (Subgroup.card_dvd_of_injective _ hfaith)
  apply rank_three_even_unitary_socle_parameters_of_primitive hk hp A hA Q hO N _ hmodel
  intro r hr
  cases ε
  · have hr' : IsPrimitivePrimeDivisor r (2*(k+1)) := hr
    exact ((hr'.dvd_add_one_iff (by omega) (k+1)).mpr
      ⟨dvd_rfl,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩).trans (by simpa using hAut)
  · have hr' : IsPrimitivePrimeDivisor r (k+1) := hr
    exact hr'.dvd.trans (by simpa using hAut)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
