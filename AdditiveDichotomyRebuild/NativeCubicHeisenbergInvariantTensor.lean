import AdditiveDichotomyRebuild.NativeCubicHeisenbergMovedWeights
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormAdjoint

/-! The original nondegenerate invariant tensor conjugates the two
nontrivial central eigenspaces of the actual unitary action. -/
namespace AdditiveDichotomyRebuild.NativeCubicHeisenbergMovedWeights

open NativeExtraspecialOperatorBasis NativeFiniteFourthMomentAlmostSimple
open Matrix Module
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_form_antilinear_symmetry
    {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (T : Mat ι)
    (hT : IsUnit T) (hPres : ∀ g, (ρ g).val * T * (ρ g).val.transpose = T) :
    ∃ A : (ι → ℂ) → (ι → ℂ),
      Function.Injective A ∧ A 0 = 0 ∧
      (∀ c v, A (c • v) = starRingEnd ℂ c • A v) ∧
      ∀ g v, A (MultiplicityBellForms.representation ρ g v) =
        MultiplicityBellForms.representation ρ g (A v) := by
  obtain ⟨U,rfl⟩ := hT
  let conj := starRingEnd ℂ
  let A (x : ι → ℂ) : ι → ℂ := (U : Mat ι) *ᵥ (conj ∘ x)
  refine ⟨A,?_,?_,?_,?_⟩
  · intro x y h
    have hInv (z : ι → ℂ) : (U⁻¹ : (Mat ι)ˣ).val *ᵥ A z = conj ∘ z := by
      change (U⁻¹ : (Mat ι)ˣ).val *ᵥ (U.val *ᵥ (conj ∘ z)) = _
      rw [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec]
    apply funext
    intro i
    have he := congrArg (fun z : ι → ℂ => ((U⁻¹ : (Mat ι)ˣ).val *ᵥ z) i) h
    rw [hInv,hInv] at he
    exact star_injective he
  · have h : conj ∘ (0 : ι → ℂ) = 0 := by ext i; exact conj.map_zero
    change U.val *ᵥ (conj ∘ (0 : ι → ℂ)) = 0
    rw [h,Matrix.mulVec_zero]
  · intro c v
    have h : conj ∘ (c • v) = conj c • (conj ∘ v) := by
      ext i
      exact conj.map_mul c (v i)
    change U.val *ᵥ (conj ∘ (c • v)) = conj c • (U.val *ᵥ (conj ∘ v))
    rw [h,Matrix.mulVec_smul]
  · intro g v
    let V : Mat ι := (ρ g).val
    have hV : V.transpose * V.map conj = 1 := by
      have he : V.conjTranspose * V = 1 := (ρ g).property.1
      have ht := congrArg Matrix.transpose he
      rw [Matrix.transpose_mul,Matrix.conjTranspose_transpose,Matrix.transpose_one] at ht
      exact ht
    have hVT : V * U.val = U.val * V.map conj := by
      have he := congrArg (fun X : Mat ι => X * V.map conj) (hPres g)
      change (V * U.val * V.transpose) * V.map conj = U.val * V.map conj at he
      rwa [mul_assoc (V * U.val),hV,mul_one] at he
    have hvec : conj ∘ (V *ᵥ v) = V.map conj *ᵥ (conj ∘ v) := by
      ext i
      exact RingHom.map_mulVec conj V v i
    change U.val *ᵥ (conj ∘ (V *ᵥ v)) = V *ᵥ (U.val *ᵥ (conj ∘ v))
    rw [hvec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hVT]

end
end AdditiveDichotomyRebuild.NativeCubicHeisenbergMovedWeights
