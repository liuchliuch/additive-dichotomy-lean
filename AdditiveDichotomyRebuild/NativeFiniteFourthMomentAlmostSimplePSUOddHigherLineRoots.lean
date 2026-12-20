import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherPrimeFormTransport
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSULineTransvection
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherSemilinearAut

/-! Transport of the full trace-zero root, including its odd field coefficients. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open Matrix Module
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped MatrixGroups Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {K : Type} [Field K] {p f r ε : ℕ} (h : UnitaryFieldData p f K)
local notation "V" => (HypIndex r ε → K)

def semiVector (u : semilinearSimilitudes h r ε) (v : V) : V :=
  (u.val.left : Matrix (HypIndex r ε) (HypIndex r ε) K) *ᵥ fun x => u.val.right (v x)

theorem semiVector_bijective (u : semilinearSimilitudes h r ε) :
    Function.Bijective (semiVector h u) := by
  let c : V ≃ V := Equiv.piCongrRight fun _ => u.val.right.toEquiv
  let a := DistribMulAction.toLinearEquiv K V u.val.left
  exact (c.trans a.toEquiv).bijective

theorem semiVector_zero (u : semilinearSimilitudes h r ε) : semiVector h u 0 = 0 := by
  unfold semiVector
  rw [show (fun x => u.val.right ((0 : V) x)) = (0 : V) by
    funext x
    exact map_zero u.val.right]
  exact Matrix.mulVec_zero _

theorem semiVector_hypForm (u : semilinearSimilitudes h r ε) :
    ∃ μ : K, μ ≠ 0 ∧ h.bar μ = μ ∧ ∀ v w : V,
      hypForm h r ε (semiVector h u v) (semiVector h u w) = μ * u.val.right (hypForm h r ε v w) := by
  obtain ⟨μ,hμ0,hμ,hu⟩ := u.property
  refine ⟨μ,hμ0,hμ,fun v w => ?_⟩
  change gramForm h (hypGram r ε K) _ _ = _
  unfold semiVector
  rw [gramForm_mulVec,hu,gramForm_smul_gram]
  change μ * hypForm h r ε _ _ = _
  rw [hypForm_coord (h := h)]

theorem semiVector_span (u : semilinearSimilitudes h r ε)
    (L : hypIsotropicLines h r ε) (v : V) (hL : (L : Submodule K V) = K ∙ v) :
    (semilinearPointAction h r ε u L : Submodule K V) = K ∙ semiVector h u v := by
  rw [semilinearPointAction_apply,hL,coordImage_span_singleton,gl_smul_span]
  rfl

theorem semiVector_conj_apply (u : semilinearSimilitudes h r ε)
    (g : hypSU h r ε) (x : V) :
    ((⟨_,conj_mem_hypSU u.property g⟩ : hypSU h r ε) • semiVector h u x) =
      semiVector h u (g • x) := by
  let A := u.val.left
  let φ := u.val.right
  let M : Matrix (HypIndex r ε) (HypIndex r ε) K := (g : GL (HypIndex r ε) K)
  let y : V := fun i => φ (x i)
  have hc : (A⁻¹ : GL (HypIndex r ε) K).val *ᵥ (A.val *ᵥ y) = y := by
    rw [mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mulVec]
  have he : M.map φ *ᵥ y = fun i => φ ((M *ᵥ x) i) := by
    funext i
    exact ((φ : K →+* K).map_mulVec M x i).symm
  change ((A * glAut φ g.val * A⁻¹ : GL (HypIndex r ε) K).val) *ᵥ (A.val *ᵥ y) =
    A.val *ᵥ (fun i => φ ((M *ᵥ x) i))
  rw [Units.val_mul,Units.val_mul,← mulVec_mulVec,← mulVec_mulVec,hc,coe_glAut,he]

theorem semiVector_add_smul (u : semilinearSimilitudes h r ε) (x v : V) (c : K) :
    semiVector h u (x+c • v) = semiVector h u x + u.val.right c • semiVector h u v := by
  unfold semiVector
  rw [show (fun i => u.val.right ((x+c • v) i)) =
      (fun i => u.val.right (x i)) + u.val.right c • (fun i => u.val.right (v i)) by
    funext i
    simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul],mulVec_add,mulVec_smul]

/-- The actual projective long-root elements with a given isotropic image line. -/
def lineRootElements (L : hypIsotropicLines h r ε) : Set (hypPSU h r ε) :=
  {a | ∃ (g : hypSU h r ε) (v : V) (c : K),
    v ≠ 0 ∧ (L : Submodule K V) = K ∙ v ∧ c ∈ h.traceZero ∧
    (∀ x : V, g • x = x + (c * hypForm h r ε v x) • v) ∧ hypProj h r ε g = a}

/-- The Axiom semilinear model sends the whole odd-field root set to the actual
image line. A similitude multiplier changes the trace-zero parameter by a unit. -/
theorem image_lineRootElements_of_admissible (hr : 1 ≤ r) (hε : ε ≤ 1)
    (hn : 3 ≤ 2*r+ε) (hq : ¬(2*r+ε=3 ∧ p^f=2)) (α : MulAut (hypPSU h r ε)) (L : hypIsotropicLines h r ε) :
    α '' lineRootElements h L = lineRootElements h (linePerm h hr hε α L) := by
  have hsubset (α : MulAut (hypPSU h r ε)) (L : hypIsotropicLines h r ε) :
      α '' lineRootElements h L ⊆ lineRootElements h (linePerm h hr hε α L) := by
    obtain ⟨u,rfl⟩ := semilinearAutHom_surjective_of_admissible h hr hε hn hq α
    rw [linePerm_semilinearAutHom]
    rintro _ ⟨_,⟨g,v,c,hv0,hv,hc,hgx,rfl⟩,rfl⟩
    obtain ⟨μ,hμ0,hμ,hform⟩ := semiVector_hypForm h u
    let φ := u.val.right
    let w := semiVector h u v
    let t := φ c / μ
    let g' : hypSU h r ε := ⟨_,conj_mem_hypSU u.property g⟩
    refine ⟨g',w,t,fun hw => hv0 ((semiVector_bijective h u).injective
      (hw.trans (semiVector_zero h u).symm)),semiVector_span h u L v hv,
      ?_,?_,?_⟩
    · have hc₀ := (h.mem_traceZero).mp hc
      have hcomm : h.bar (φ c) = φ (h.bar c) := by
        rw [h.bar_apply,h.bar_apply,map_pow]
      apply (h.mem_traceZero).mpr
      rw [UnitaryFieldData.trace,map_div₀,hμ,hcomm,← add_div,← map_add,
        show c+h.bar c=0 from hc₀,map_zero,zero_div]
    · intro y
      obtain ⟨x,rfl⟩ := (semiVector_bijective h u).surjective y
      rw [show g' • semiVector h u x = semiVector h u (g • x) from
          semiVector_conj_apply h u g x,
        hgx,semiVector_add_smul,hform,map_mul]
      change _ = _ + (φ c / μ * (μ * φ (hypForm h r ε v x))) • w
      congr 2
      dsimp only [φ]
      field_simp [hμ0]
    · rw [semilinearAutHom_apply]
  refine Set.Subset.antisymm (hsubset α L) ?_
  intro g hg
  refine ⟨α.symm g, ?_, α.apply_symm_apply g⟩
  have hr' := hsubset α.symm (linePerm h hr hε α L) ⟨g,hg,rfl⟩
  rwa [show linePerm h hr hε α.symm (linePerm h hr hε α L) = L by
    change (linePerm h hr hε α.symm * linePerm h hr hε α) L = L
    rw [← map_mul,show α.symm*α = 1 from inv_mul_cancel α,map_one]; rfl] at hr'

/-- The odd-field specialization of root-set equivariance. -/
theorem image_lineRootElements (hp : p ≠ 2) (hr : 1 ≤ r) (hε : ε ≤ 1)
    (hn : 3 ≤ 2*r+ε) (α : MulAut (hypPSU h r ε)) (L : hypIsotropicLines h r ε) :
    α '' lineRootElements h L = lineRootElements h (linePerm h hr hε α L) := by
  apply image_lineRootElements_of_admissible h hr hε hn _ α L
  rintro ⟨-,hq⟩
  have hpdvd : p ∣ 2 := by rw [← hq]; exact dvd_pow_self p (by have := h.one_le; omega)
  exact hp (((Nat.dvd_prime Nat.prime_two).mp hpdvd).resolve_left h.prime.ne_one)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
