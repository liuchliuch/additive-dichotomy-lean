import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedGeometry
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherOpposite

/-! Hyperbolic coordinates for the lines nonorthogonal to both members of a pair. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher CFSG.LinearGroups
open Matrix Module Submodule
open scoped Matrix Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option autoImplicit false

variable {F : Type} [Field F] (h : UnitaryFieldData 3 1 F) {r ε : ℕ}
local notation "I" => hypIsotropicLines h r ε
local notation "V" => (HypIndex r ε → F)
local notation "B" => hypForm h r ε

def signedHyperbolicParameters (a b : V) :=
  {q : F × pairOrth B a b // q.1≠0 ∧ h.trace q.1 = -B (q.2 : V) (q.2 : V)}

def signedHyperbolicVector (a b : V) (q : signedHyperbolicParameters h a b) : V :=
  q.val.1 • a+b+(q.val.2 : V)

private theorem pairOrth_zero_pairing (a b : V) (u : pairOrth B a b) :
    B a u.val=0 ∧ B b u.val=0 ∧ B u.val a=0 ∧ B u.val b=0 := by
  have hu := Submodule.mem_orthogonalBilin.mp u.property
  have ha := hu a (Submodule.subset_span (by simp))
  have hb := hu b (Submodule.subset_span (by simp))
  have hB := hypForm_isSymm h (r := r) (ε := ε)
  refine ⟨ha,hb,?_,?_⟩
  · rw [← hB.eq a u.val,ha,map_zero]
  · rw [← hB.eq b u.val,hb,map_zero]

private theorem signedHyperbolicVector_pairing (a b : V)
    (haa : B a a=0) (hbb : B b b=0) (hab : B a b=1)
    (q : signedHyperbolicParameters h a b) :
    B a (signedHyperbolicVector h a b q)=1 ∧
    B b (signedHyperbolicVector h a b q)=q.val.1 := by
  have ⟨hu,hv,_,_⟩ := pairOrth_zero_pairing h a b q.val.2
  have hba : B b a=1 := by rw [← (hypForm_isSymm h).eq a b,hab,map_one]
  constructor <;> simp [signedHyperbolicVector,map_smul,smul_eq_mul,haa,hbb,hab,hba,hu,hv]

private theorem signedHyperbolicVector_isotropic (a b : V)
    (haa : B a a=0) (hbb : B b b=0) (hab : B a b=1)
    (q : signedHyperbolicParameters h a b) :
    B (signedHyperbolicVector h a b q) (signedHyperbolicVector h a b q)=0 := by
  have hB := hypForm_isSymm h (r := r) (ε := ε)
  have hba : B b a=1 := by rw [← hB.eq a b,hab,map_one]
  have ⟨hu,hv,hw,hz⟩ := pairOrth_zero_pairing h a b q.val.2
  unfold signedHyperbolicVector
  simp only [map_add,LinearMap.add_apply,map_smulₛₗ,LinearMap.smul_apply,
    map_smul,smul_eq_mul,haa,hbb,hab,hba,hu,hv,hw,hz,mul_zero,mul_one,add_zero,zero_add]
  have htrace := q.property.2
  rw [UnitaryFieldData.trace] at htrace
  linear_combination htrace

/-- The radical chart identifies exactly the lines nonorthogonal to both
members of a hyperbolic pair. The coordinate vector is normalized by
the pairing with the first member. -/
noncomputable def _root_.AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher.signedHyperbolicChart
    {L M : hypIsotropicLines h r ε} (a b : HypIndex r ε → F)
    (haa : hypForm h r ε a a=0) (hbb : hypForm h r ε b b=0)
    (hab : hypForm h r ε a b=1)
    (hL : (L : Submodule F (HypIndex r ε → F))=F ∙ a)
    (hM : (M : Submodule F (HypIndex r ε → F))=F ∙ b) :
    Equiv (signedHyperbolicParameters h a b)
      {T : hypIsotropicLines h r ε // ¬ LineOrth h L T ∧ ¬ LineOrth h M T} := by
  classical
  let v := signedHyperbolicVector h a b
  have hv₀ (q) : v q≠0 := fun hh => one_ne_zero (by
    have he := (signedHyperbolicVector_pairing h a b haa hbb hab q).1
    rw [show signedHyperbolicVector h a b q=0 from hh,map_zero] at he
    exact he.symm)
  let Φ : signedHyperbolicParameters h a b → {T : I // ¬ LineOrth h L T ∧ ¬ LineOrth h M T} :=
    fun q => by
      let T : I := ⟨F ∙ v q,span_mem_hypIsotropicLines h (hv₀ q)
        (signedHyperbolicVector_isotropic h a b haa hbb hab q)⟩
      have ⟨hu,hv⟩ := signedHyperbolicVector_pairing h a b haa hbb hab q
      refine ⟨T,?_,?_⟩
      · intro hh
        change SubOrtho B (L : Submodule F V) (F ∙ v q) at hh
        rw [hL,SubOrtho,orth_span_iff] at hh
        exact one_ne_zero (hu.symm.trans hh)
      · intro hh
        change SubOrtho B (M : Submodule F V) (F ∙ v q) at hh
        rw [hM,SubOrtho,orth_span_iff] at hh
        exact q.property.1 (hv.symm.trans hh)
  apply Equiv.ofBijective Φ
  constructor
  · intro q q' hh
    have hcmp : F ∙ v q = F ∙ v q' := congrArg (fun t => t.val.val) hh
    have hmem : v q ∈ F ∙ v q' := hcmp ▸ Submodule.mem_span_singleton_self (v q)
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp hmem
    have he := congrArg (B a) hd
    have hq := signedHyperbolicVector_pairing h a b haa hbb hab q
    have hq' := signedHyperbolicVector_pairing h a b haa hbb hab q'
    rw [map_smul,smul_eq_mul] at he
    rw [show B a (v q')=1 from hq'.1,show B a (v q)=1 from hq.1,mul_one] at he
    rw [he,one_smul] at hd
    have hC : q.val.1=q'.val.1 :=
      hq.2.symm.trans ((congrArg (B b) hd.symm).trans hq'.2)
    apply Subtype.ext
    apply Prod.ext hC
    apply Subtype.ext
    change q.val.2.val=q'.val.2.val
    change q'.val.1 • a+b+q'.val.2.val=q.val.1 • a+b+q.val.2.val at hd
    rw [hC] at hd
    exact (add_left_cancel hd).symm
  · intro T
    obtain ⟨x,hx₀,hx,hT⟩ := exists_eq_span_of_mem_hypIsotropicLines h T.val.property
    have hax : B a x≠0 := by
      intro hh
      apply T.property.1
      change SubOrtho B (L : Submodule F V) (T.val : Submodule F V)
      rw [hL,hT,SubOrtho,orth_span_iff]
      exact hh
    have hbx : B b x≠0 := by
      intro hh
      apply T.property.2
      change SubOrtho B (M : Submodule F V) (T.val : Submodule F V)
      rw [hM,hT,SubOrtho,orth_span_iff]
      exact hh
    let y := (B a x)⁻¹ • x
    have hy : B y y=0 := by simp [y,hx]
    have hay : B a y=1 := by simp [y,smul_eq_mul,inv_mul_cancel₀ hax]
    have hby : B b y≠0 := by simp [y,smul_eq_mul,hax,hbx]
    let U := pairOrth B a b
    let w : U := ⟨y-B b y • a-b,by
      have hp := pairProj_mem h (hypForm_isSymm h) haa hab hbb y
      rwa [hay,one_smul] at hp⟩
    let c := B b y
    have hdec : c • a+b+(w : V)=y := by
      change c • a+b+(y - c • a-b)=y
      abel
    have ht : h.trace c = -B (w : V) (w : V) := by
      have hB := hypForm_isSymm h (r := r) (ε := ε)
      have hba : B b a=1 := by rw [← hB.eq a b,hab,map_one]
      have ⟨hu,hv,hs,ht⟩ := pairOrth_zero_pairing h a b w
      rw [← hdec] at hy
      simp only [map_add,LinearMap.add_apply,map_smulₛₗ,LinearMap.smul_apply,map_smul,
        smul_eq_mul,haa,hbb,hab,hba,hu,hv,hs,ht,mul_zero,mul_one,add_zero,zero_add] at hy
      rw [UnitaryFieldData.trace]
      linear_combination hy
    refine ⟨⟨(c,w),hby,ht⟩,Subtype.ext (Subtype.ext ?_)⟩
    change F ∙ (c • a+b+(w : V)) = T.val.val
    rw [hdec,hT]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hax)) x

theorem signedHyperbolicChart_apply_span {L M : hypIsotropicLines h r ε} (a b : V)
    (haa : B a a=0) (hbb : B b b=0) (hab : B a b=1)
    (hL : (L : Submodule F V)=F ∙ a)
    (hM : (M : Submodule F V)=F ∙ b) (q : signedHyperbolicParameters h a b) :
    ((_root_.AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher.signedHyperbolicChart
      h (L := L) (M := M) a b haa hbb hab hL hM q).val : Submodule F V) =
      F ∙ signedHyperbolicVector h a b q := rfl

private theorem sum_subtype_as_ite {X : Type*} [Fintype X] {M : Type*} [AddCommMonoid M]
    (p : X → Prop) [DecidablePred p] (f : X → M) :
    (∑ x : {x // p x}, f x.val) = ∑ x : X, if p x then f x else 0 := by
  rw [show (Finset.univ : Finset {x // p x}) = (Finset.univ : Finset X).subtype p by ext x; simp]
  rw [Finset.sum_subtype_eq_sum_filter,Finset.sum_filter]

/-- At the normalized nonorthogonal pair, the signed incidence square is
exactly the signed shell sum on the actual hyperbolic complement. -/
theorem signedPolarIncidence_sq_hyperbolic_pair {L M : hypIsotropicLines h r ε} (a b : V)
    (haa : B a a=0) (hbb : B b b=0) (hab : B a b=1) [Fintype F] [Fintype I]
    (hr : 2 ≤ r) (hL : (L : Submodule F V)=F ∙ a) (hM : (M : Submodule F V)=F ∙ b)
    (w : I → V) (hw : ∀ T, w T≠0 ∧ (T : Submodule F V)=F ∙ w T)
    (hwL : w L=a) (hwM : w M=b) :
    (signedPolarIncidence h w * signedPolarIncidence h w) L M =
      2*(-1)^(2*r+ε-2)*(3:ℂ)^(2*r+ε-2) := by
  classical
  let U := pairOrth B a b
  let Q := signedHyperbolicParameters h a b
  let P := {T : I // ¬ LineOrth h L T ∧ ¬ LineOrth h M T}
  let E : Q ≃ P := signedHyperbolicChart h (L := L) (M := M) a b haa hbb hab hL hM
  letI : Fintype U := Fintype.ofFinite _
  letI : Fintype Q := by
    dsimp only [Q,signedHyperbolicParameters]
    infer_instance
  let f (T : I) := signedPolarIncidence h w L T*signedPolarIncidence h w T M
  have hmem (T : I) : w T ∈ (T : Submodule F V) := by
    rw [(hw T).2]
    exact Submodule.mem_span_singleton_self _
  have hterm (T : I) :
      f T = if ¬ LineOrth h L T ∧ ¬ LineOrth h M T then f T else 0 := by
    by_cases h1 : LineOrth h L T
    · have h0 : B (w L) (w T)=0 :=
        h1 (w L) (hmem L) _ (hmem T)
      simp [f,signedPolarIncidence,h0,h1]
    · by_cases h2 : LineOrth h M T
      · have h0 : B (w M) (w T)=0 :=
          h2 (w M) (hmem M) _ (hmem T)
        have h0' : B (w T) (w M)=0 := by
          rw [← (hypForm_isSymm h).eq (w M) (w T),h0,map_zero]
        simp [f,signedPolarIncidence,h0',h2]
      · simp [h1,h2]
  have hcoord (q : Q) : f (E q).val = fieldThreeNormSign h q.val.1 := by
    let u := signedHyperbolicVector h a b q
    let T := (E q).val
    have hT : (T : Submodule F V)=F ∙ u :=
      signedHyperbolicChart_apply_span h a b haa hbb hab hL hM q
    have hMem : w T ∈ F ∙ u := hT ▸ hmem T
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hMem
    have hc0 : c≠0 := by
      intro hz
      exact (hw T).1 (by rw [← hc,hz,zero_smul])
    have hb0 : h.bar c≠0 := fun he => hc0 (by rw [← h.bar_bar c,he,map_zero])
    have hq0 : h.bar q.val.1≠0 := fun he => q.property.1 (by rw [← h.bar_bar q.val.1,he,map_zero])
    have he := signedHyperbolicVector_pairing h a b haa hbb hab q
    have hx : B (w L) (w T)=c := by rw [hwL,← hc,map_smul,show B a u=1 from he.1,smul_eq_mul,mul_one]
    have hy : B (w T) (w M)=h.bar c*h.bar q.val.1 := by
      rw [hwM,← hc,LinearMap.map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,
        ← (hypForm_isSymm h).eq b u,show B b u=q.val.1 from he.2]
    change signedPolarIncidence h w L T*signedPolarIncidence h w T M=_
    simp only [signedPolarIncidence,hx,hy,hc0,mul_ne_zero hb0 hq0,if_false]
    rw [fieldThreeNormSign_mul h hb0 hq0,fieldThreeNormSign_bar h,fieldThreeNormSign_bar h,
      ← mul_assoc,fieldThreeNormSign_sq h,one_mul]
  rw [Matrix.mul_apply]
  change (∑ T : I, f T)=_
  rw [Finset.sum_congr rfl (fun T _ => hterm T),← sum_subtype_as_ite]
  change (∑ T : P, f T.val)=_
  rw [← E.bijective.sum_comp (fun T : P => f T.val)]
  simp_rw [hcoord]
  change (∑ q : {q : F × U // q.1≠0 ∧ h.trace q.1 = -B (q.2:V) (q.2:V)},
      fieldThreeNormSign h q.val.1)=_
  rw [sum_subtype_as_ite
    (fun q : F × U => q.1≠0 ∧ h.trace q.1 = -B (q.2 : V) (q.2 : V))
    (fun q : F × U => fieldThreeNormSign h q.1),Fintype.sum_prod_type_right]
  let m := 2*r+ε-2
  have ha₀ : a≠0 := by
    intro hzero
    have hab' := hab
    rw [hzero,map_zero,LinearMap.zero_apply] at hab'
    exact zero_ne_one hab'
  obtain ⟨-, -, -, hUsep, hUdim⟩ := (hermitian_hyperbolic_splitting h (hypForm_isSymm h)
    (hypForm_separatingLeft h) ha₀ haa).2 b hab hbb
  have hdim : Module.finrank F U=m := by
    dsimp [U,m]
    rw [hUdim,finrank_hypIndex_fun]
  have hn : 1 ≤ m := by dsimp [m]; omega
  have hs := q3_weighted_hermitian_shell_sum h ((hypForm_isSymm h).domRestrict U) hUsep hdim hn
  have hs' := congrArg (Int.cast : ℤ → ℂ) hs
  push_cast at hs'
  simpa [fieldThreeNormSign,m,LinearMap.domRestrict₁₂_apply] using hs'

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
