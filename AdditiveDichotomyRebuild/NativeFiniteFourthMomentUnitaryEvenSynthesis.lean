import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryOppositionRank

/-! The even opponent operator on the quotient controls the span of
actual center-pair sums with coefficients of sum zero. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {P Q W : Type*} [Group P] [Group Q] [Fintype Q] [DecidableEq Q]
  [AddCommGroup W] [Module ℂ W]

/-- Coefficients with their constant component removed. -/
def oppositionAugmentation (Q : Type*) [Fintype Q] : Submodule ℂ (Q → ℂ) :=
  (∑ q : Q, (LinearMap.proj q : (Q → ℂ) →ₗ[ℂ] ℂ)).ker

omit [Group Q] [DecidableEq Q] in
@[simp] theorem mem_oppositionAugmentation (v : Q → ℂ) :
    v ∈ oppositionAugmentation Q ↔ ∑ q, v q=0 := by
  simp [oppositionAugmentation,LinearMap.mem_ker,LinearMap.sum_apply]

/-- Coefficients of sum zero have codimension one. -/
theorem finrank_oppositionAugmentation : finrank ℂ (oppositionAugmentation Q) = Fintype.card Q-1 := by
  classical
  let f : (Q → ℂ) →ₗ[ℂ] ℂ := ∑ q, LinearMap.proj q
  have hf : Function.Surjective f := by
    intro z
    refine ⟨Pi.single (1:Q) z,?_⟩
    simp [f,LinearMap.sum_apply,Pi.single_apply]
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,finrank_self,Module.finrank_fintype_fun_eq_card] at h
  change finrank ℂ (oppositionAugmentation Q)=Fintype.card Q-1
  change 1+finrank ℂ (oppositionAugmentation Q)=Fintype.card Q at h
  omega

omit [Fintype Q] in
/-- A center pair of lifts contributes exactly the diagonal entry of the
quotient. -/
theorem center_pair_indicator [DecidableEq P] (π : P →* Q) (z : P)
    (hzne : z ≠ 1) (hz : π z=1)
    (hker : ∀ g, π g=1 → g=1 ∨ g=z) (w : Q → P) (hw : ∀ q, π (w q)=q)
    (g : P) (q : Q) :
    ((if g=w q then 1 else 0):ℂ)+(if g=z*w q then 1 else 0) =
      (if π g=q then 1 else 0) := by
  have hne : w q ≠ z*w q := fun he => hzne (mul_right_cancel (he.symm.trans (one_mul _).symm))
  by_cases hq : π g=q
  · have h : π (g*(w q)⁻¹)=1 := by rw [map_mul,map_inv,hw,hq,mul_inv_cancel]
    rcases hker _ h with he | he
    · have hg : g=w q := mul_inv_eq_one.mp he
      simp only [hg,hw,ite_true,ite_eq_right hne,add_zero]
    · have hg : g=z*w q := mul_inv_eq_iff_eq_mul.mp he
      rw [ite_eq_left hq,ite_eq_left hg,ite_eq_right (hg ▸ hne.symm),zero_add]
  · have h₁ : g ≠ w q := fun he => hq (he ▸ hw q)
    have h₂ : g ≠ z*w q := fun he => hq (by rw [he,map_mul,hz,hw,one_mul])
    simp only [ite_eq_right hq,ite_eq_right h₁,ite_eq_right h₂,add_zero]

/-- A family synthesized from center-pair sums. -/
def evenOppositionSynthesis (z : P) (w : Q → P) (R : P → W) :
    (Q → ℂ) →ₗ[ℂ] W :=
  ∑ q : Q, (LinearMap.proj q : (Q → ℂ) →ₗ[ℂ] ℂ).smulRight (R (w q)+R (z*w q))

omit [Group Q] [DecidableEq Q] in
@[simp] theorem evenOppositionSynthesis_apply (z : P) (w : Q → P) (R : P → W) (v : Q → ℂ) :
    evenOppositionSynthesis z w R v = ∑ q, v q • (R (w q)+R (z*w q)) := by
  simp [evenOppositionSynthesis,LinearMap.sum_apply]

/-- Injectivity of the quotient adjacency implies injectivity of the
actual center-pair operator synthesis on coefficients of sum zero. -/
theorem even_opposition_synthesis_injective [DecidableEq P]
    (π : P →* Q) (hπ : Function.Surjective π) (z : P)
    (hnz : z ≠ 1) (hz : π z=1) (hker : ∀ g, π g=1 → g=1 ∨ g=z)
    (w : Q → P) (hw : ∀ q, π (w q)=q)
    (R : P → W) (B : P → W →ₗ[ℂ] ℂ)
    (C : Matrix P P ℂ) (CQ : Matrix Q Q ℂ) (x α β : ℂ) (hα : α ≠ 0)
    (hK : ∀ g k, B g (R k)=α*(x*(if g=k then 1 else 0)-C g k)+β)
    (hC : ∀ g k, CQ (π g) (π k)=C g k+C g (z*k))
    (hinj : ∀ v : Q → ℂ, (∑ q, v q=0) →
      (x • (1:Matrix Q Q ℂ)-CQ) *ᵥ v=0 → v=0) :
    Function.Injective ((evenOppositionSynthesis z w R).comp (oppositionAugmentation Q).subtype) := by
  classical
  let M := x • (1:Matrix Q Q ℂ)-CQ
  let E := (evenOppositionSynthesis z w R).comp (oppositionAugmentation Q).subtype
  have hb (g : P) (q : Q) : B g (R (w q)+R (z*w q))=α*M (π g) q+2*β := by
    rw [map_add,hK,hK]
    have hc : CQ (π g) q=C g (w q)+C g (z*w q) := by simpa only [hw q] using hC g (w q)
    have hi := center_pair_indicator π z hnz hz hker w hw g q
    change _ = α*(x*(if π g=q then 1 else 0)-CQ (π g) q)+2*β
    linear_combination α*x*hi+α*hc
  apply LinearMap.ker_eq_bot.mp
  ext v
  rw [LinearMap.mem_ker,Submodule.mem_bot]
  refine ⟨fun hzero => ?_,fun hv => by simp [hv]⟩
  have hvsum : ∑ q, v.val q=0 := (mem_oppositionAugmentation _).mp v.property
  have hm : M *ᵥ v.val=0 := by
    ext q
    obtain ⟨g,rfl⟩ := hπ q
    have h := congrArg (B g) hzero
    change B g (evenOppositionSynthesis z w R v.val)=B g 0 at h
    simp only [evenOppositionSynthesis_apply,map_sum,map_smul,map_zero,smul_eq_mul,hb] at h
    have hcalc : (∑ j, v.val j*(α*M (π g) j+2*β)) = α*(M*ᵥv.val) (π g) := by
      change _ = α*(∑ j, M (π g) j*v.val j)
      simp_rw [mul_add,Finset.sum_add_distrib]
      have h₁ (j : Q) : v.val j*(α*M (π g) j)=α*(M (π g) j*v.val j) := by ring
      have h₂ (j : Q) : v.val j*(2*β)=(2*β)*v.val j := mul_comm _ _
      simp only [h₁,h₂,←Finset.mul_sum,hvsum,mul_zero,add_zero]
    rw [hcalc] at h
    exact (mul_eq_zero.mp h).resolve_left hα
  exact Subtype.ext (hinj v.val hvsum hm)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
