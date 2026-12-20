import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedLevi
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedChart
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedOrbit
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherRankOneRoot

/-! The signed polar projection spectrum over the field of nine elements. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open CFSG.ClassicalGroups.UnitaryFlag CFSG.LinearGroups CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher Matrix Module
open scoped Matrix Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option autoImplicit false

variable {F : Type} [Field F] (h : UnitaryFieldData 3 1 F) {r ε : ℕ}
local notation "I" => hypIsotropicLines h r ε
local notation "V" => (HypIndex r ε → F)
local notation "B" => hypForm h r ε

theorem _root_.AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher.exists_unitary_point_scale
    (v : hypIsotropicLines h r ε → HypIndex r ε → F)
    (hv₀ : ∀ x : hypIsotropicLines h r ε, v x≠0)
    (hv : ∀ x : hypIsotropicLines h r ε,
      (x : Submodule F (HypIndex r ε → F))=F ∙ v x)
    (g : hypSU h r ε) (x : hypIsotropicLines h r ε) :
    ∃ c : F, c≠0 ∧ g • v x=c • v (g • x) := by
  have hmem : v x∈(x : Submodule F V) := by rw [hv x]; exact Submodule.mem_span_singleton_self _
  have hg := Submodule.smul_mem_pointwise_smul (v x) g (x : Submodule F V) hmem
  change g • v x∈((g • x : I) : Submodule F V) at hg
  rw [hv (g • x)] at hg
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hg
  refine ⟨c,?_,hc.symm⟩
  intro hzero
  have hh : g • v x=0 := by rw [← hc,hzero,zero_smul]
  have he := congrArg (fun w : V => g⁻¹ • w) hh
  exact hv₀ x (by simpa using he)

noncomputable def unitaryPointScale (v : I → V) (hv₀ : ∀ x : I, v x≠0)
    (hv : ∀ x : I, (x : Submodule F V)=F ∙ v x)
    (g : hypSU h r ε) (x : I) : F :=
  (exists_unitary_point_scale h v hv₀ hv g x).choose

theorem unitaryPointScale_spec (v : I → V) (hv₀ : ∀ x : I, v x≠0)
    (hv : ∀ x : I, (x : Submodule F V)=F ∙ v x)
    (g : hypSU h r ε) (x : I) :
    unitaryPointScale h v hv₀ hv g x≠0 ∧
      g • v x=unitaryPointScale h v hv₀ hv g x • v (g • x) :=
  (exists_unitary_point_scale h v hv₀ hv g x).choose_spec

noncomputable def signedUnitaryPointScale (v : I → V) (hv₀ : ∀ x : I, v x≠0)
    (hv : ∀ x : I, (x : Submodule F V)=F ∙ v x)
    (g : hypSU h r ε) (x : I) : ℂ :=
  fieldThreeNormSign h (unitaryPointScale h v hv₀ hv g x)

private theorem point_fixed_of_eigenvector (v : I → V)
    (hv : ∀ x : I, (x : Submodule F V)=F ∙ v x)
    {g : hypSU h r ε} {x : I} {a : F}
    (ha : a≠0) (hA : g • v x=a • v x) : g • x=x := by
  apply Subtype.ext
  change g.val • (x : Submodule F V)=(x : Submodule F V)
  rw [hv x,gl_smul_span]
  change g.val.val *ᵥ v x=a • v x at hA
  rw [hA]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha) (v x)

/-- The actual invariant matrix in the signed root action has one of
the two root-line dimensions or their sum. -/
theorem unitary_signed_polar_projection_data (v : I → V) (hv₀ : ∀ x : I, v x≠0)
    (hv : ∀ x : I, (x : Submodule F V)=F ∙ v x)
    [Fintype F] [Fintype I] [DecidableEq I]
    (hr : 2 ≤ r) (hε : ε≤1) (hn : 5≤2*r+ε)
    (L M : I) (hab : B (v L) (v M)=1)
    (P : Matrix I I ℂ) (hPP : P*P=P) (htr : P.trace≠0)
    (hP : IsSignedInvariant (signedUnitaryPointScale h v hv₀ hv) P) :
    let N := (Fintype.card I : ℂ)
    let A := signedPolarIncidence h v
    let z := (-1:ℂ)^(2*r+ε-2)*(3:ℂ)^(2*r+ε-2)
    A*A=(3*z^2) • 1+(2*z) • A ∧
      (∃ u w : ℂ, P=u • 1+w • A) ∧
      (P.trace=N ∨ 4*P.trace=N ∨ 4*P.trace=3*N) := by
  classical
  let A := signedPolarIncidence h v
  let c := signedUnitaryPointScale h v hv₀ hv
  let n := 2*r+ε
  let z := (-1:ℂ)^(n-2)*(3:ℂ)^(n-2)
  have hs (x : I) : B (v x) (v x)=0 := by
    have hmem : v x∈(x : Submodule F V) := by rw [hv x]; exact Submodule.mem_span_singleton_self _
    exact lineOrth_self h x _ hmem _ hmem
  have hA : IsSignedInvariant c A := by
    intro g x y
    exact signedPolarIncidence_covariant h v g x y (unitaryPointScale_spec h v hv₀ hv g x).1
      (unitaryPointScale_spec h v hv₀ hv g y).1 (unitaryPointScale_spec h v hv₀ hv g x).2
      (unitaryPointScale_spec h v hv₀ hv g y).2
  have horth (x y : I) : LineOrth h x y ↔ B (v x) (v y)=0 := by
    change SubOrtho B (x : Submodule F V) (y : Submodule F V) ↔ _
    rw [hv x,hv y]
    exact orth_span_iff _ _
  have hA0 (x y : I) : A x y=0 ↔ LineOrth h x y := by
    unfold A signedPolarIncidence
    rw [horth]
    by_cases hxy : B (v x) (v y)=0
    · simp [hxy]
    · simp [hxy,fieldThreeNormSign_ne_zero h]
  have hALM : A L M=1 := by simp [A,signedPolarIncidence,hab,fieldThreeNormSign,UnitaryFieldData.norm]
  have hLM : ¬ LineOrth h L M := fun hh => one_ne_zero (hab.symm.trans ((horth _ _).mp hh))
  have hLMne : L≠M := fun he => hLM (he ▸ lineOrth_self h L)
  have hdiag (x : I) : A x x=0 := (hA0 _ _).mpr (lineOrth_self h _)
  have hdiag₂ (x : I) : (A*A) x x=3*z^2 := by
    rw [signedPolarIncidence_sq_diag h v hr hv]
    dsimp only [z]
    have he : (((-1 : ℂ)^(n-2))^2)=1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    rw [mul_pow,he,one_mul,← pow_mul,show 2*(2*r+ε)-3=(n-2)*2+1 by dsimp [n]; omega,
      pow_succ,mul_comm]
  have hoff : (A*A) L M=2*z*A L M := by
    rw [hALM,mul_one]
    simpa only [A,z,n,mul_assoc] using
      signedPolarIncidence_sq_hyperbolic_pair h (v L) (v M) (hs L) (hs M) hab
        hr (hv L) (hv M) v (fun T => ⟨hv₀ T,hv T⟩) rfl rfl
  have htrans (x : I) : ∃ g : hypSU h r ε, g • L=x := by
    obtain ⟨y,hy⟩ := exists_nonorthogonal_unitary_line h hr x
    have hne : x≠y := fun he => hy (he ▸ lineOrth_self h x)
    obtain ⟨g,hg,-⟩ := (hyp_pair_orbits h hLMne hne).mpr (iff_of_false hLM hy)
    exact ⟨g,hg⟩
  have hnonorb (x y : I) (hxy : A x y≠0) : ∃ g : hypSU h r ε, g • L=x ∧ g • M=y := by
    have hnO : ¬ LineOrth h x y := fun hh => hxy ((hA0 _ _).mpr hh)
    have hne : x≠y := by
      intro he
      subst y
      exact hnO (lineOrth_self h x)
    exact (hyp_pair_orbits h hLMne hne).mpr
      (iff_of_false hLM hnO)
  have hflip (x y : I) (hxy : x≠y) (h0 : A x y=0) :
      ∃ g : hypSU h r ε, g•x=x ∧ g•y=y ∧ c g x*c g y = -1 := by
    have hMem (T : I) : v T∈(T : Submodule F V) := by
      rw [hv T]; exact Submodule.mem_span_singleton_self _
    obtain ⟨g,a,ha,hgx,hgy⟩ :=
      exists_unitary_signed_flip_of_orthogonal h hr hε hn hxy ((hA0 _ _).mp h0) (hMem x) (hMem y)
    have hx := point_fixed_of_eigenvector h v hv a.ne_zero hgx
    have hy := point_fixed_of_eigenvector h v hv one_ne_zero (by simpa using hgy)
    have hsx : unitaryPointScale h v hv₀ hv g x=(a:F) := by
      apply smul_left_injective F (hv₀ x)
      have he := (unitaryPointScale_spec h v hv₀ hv g x).2
      rw [hx,hgx] at he
      exact he.symm
    have hsy : unitaryPointScale h v hv₀ hv g y=1 := by
      apply smul_left_injective F (hv₀ y)
      have he := (unitaryPointScale_spec h v hv₀ hv g y).2
      rw [hy,hgy] at he
      simpa using he.symm
    letI : CharP F 3 := h.charP
    have hneg : (-1:F)≠1 := by
      intro he
      have hz : (2 : F)=0 := by linear_combination -he
      have := (CharP.cast_eq_zero_iff F 3 2).mp hz
      norm_num at this
    refine ⟨g,hx,hy,?_⟩
    dsimp only [c,signedUnitaryPointScale]
    have hOne : fieldThreeNormSign h (1:F)=1 := by
      simp [fieldThreeNormSign,UnitaryFieldData.norm]
    rw [hsx,hsy,hOne,mul_one]
    simp only [fieldThreeNormSign,ha,if_neg hneg]
  exact field_three_signed_covariant_matrix_data c A P hPP htr
    (fun g x => fieldThreeNormSign_sq h _) hP L M hA hdiag hdiag₂
    (by rw [hALM]; exact one_ne_zero) hoff htrans hnonorb hflip


theorem unitary_signed_polar_projection_trace (v : I → V) (hv₀ : ∀ x : I, v x≠0)
    (hv : ∀ x : I, (x : Submodule F V)=F ∙ v x)
    [Fintype F] [Fintype I] [DecidableEq I]
    (hr : 2 ≤ r) (hε : ε≤1) (hn : 5≤2*r+ε)
    (L M : I) (hab : B (v L) (v M)=1)
    (P : Matrix I I ℂ) (hPP : P*P=P) (htr : P.trace≠0)
    (hP : IsSignedInvariant (signedUnitaryPointScale h v hv₀ hv) P) :
    let N := (Fintype.card I : ℂ)
    P.trace=N ∨ 4*P.trace=N ∨ 4*P.trace=3*N := by
  exact (unitary_signed_polar_projection_data h v hv₀ hv hr hε hn L M hab P hPP htr hP).2.2

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
