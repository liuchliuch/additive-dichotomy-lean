import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedGeometry
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherOpposite
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherNormShell

/-! An actual determinant-one torus reverses the sign on one of two orthogonal roots. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open Matrix Module
open scoped Classical Matrix Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] (h : UnitaryFieldData 3 1 F)
variable {r ε : ℕ}
local notation "I" => hypIsotropicLines h r ε
local notation "V" => (HypIndex r ε → F)

private def singleTorusParameter (i : Fin r) (a : Fˣ) : Fin r → Fˣ :=
  fun j => if j=i then a else 1

private theorem torusRatio_singleParameter (i : Fin r) (a : Fˣ) (d : Fin ε → Fˣ) :
    torusRatio h (singleTorusParameter i a) d = (a : F)/h.bar a * ∏ k, (d k : F) := by
  unfold torusRatio
  have hc (j : Fin r) : ((singleTorusParameter i a j : Fˣ) : F) /
        h.bar (singleTorusParameter i a j : Fˣ) =
      if j=i then (a : F)/h.bar a else 1 := by
    dsimp [singleTorusParameter]
    split <;> simp
  simp only [hc,Fintype.prod_ite_eq']

private theorem hypSU_acts_linear (g : hypSU h r ε) (c : F) (v : V) :
    g • (c • v) = c • (g • v) :=
  Matrix.mulVec_smul _ _ _

/-- On the first two coordinate lines the special torus can assign any
nonzero eigenvalue independently to the first while fixing the second. -/
theorem exists_signed_torus_pair (hr : 2 ≤ r) (hε : ε ≤ 1) (hn : 5 ≤ 2*r+ε)
    (t : Fˣ) :
    ∃ g : hypSU h r ε,
      g • (Pi.single (Sum.inl (⟨0,by omega⟩ : Fin r)) (1:F) : V) =
        (t:F) • Pi.single (Sum.inl (⟨0,by omega⟩ : Fin r)) 1 ∧
      g • (Pi.single (Sum.inl (⟨1,by omega⟩ : Fin r)) (1:F) : V) =
        Pi.single (Sum.inl (⟨1,by omega⟩ : Fin r)) 1 := by
  classical
  let i₀ : Fin r := ⟨0,by omega⟩
  let i₁ : Fin r := ⟨1,by omega⟩
  have hbar : h.bar (t : F) ≠ 0 :=
    fun hh => t.ne_zero (by rw [← h.bar_bar (t:F),hh,map_zero])
  have hpar : ∃ (a : Fin r → Fˣ) (d : Fin ε → Fˣ),
      a i₀=t ∧ a i₁=1 ∧ (∀ k, h.norm (d k : F)=1) ∧ torusRatio h a d=1 := by
    by_cases hε₀ : ε=0
    · let i₂ : Fin r := ⟨2,by omega⟩
      let a₀ := singleTorusParameter i₀ t
      let a₂ := singleTorusParameter i₂ t⁻¹
      let d : Fin ε → Fˣ := 1
      have h0 : (a₀*a₂) i₀=t := by simp [a₀,a₂,singleTorusParameter,i₀,i₂]
      have h1 : (a₀*a₂) i₁=1 := by simp [a₀,a₂,singleTorusParameter,i₀,i₁,i₂]
      refine ⟨a₀*a₂,d,h0,h1,fun k => by simp [d,UnitaryFieldData.norm],?_⟩
      unfold d
      rw [show (1 : Fin ε → Fˣ) = 1*1 by simp,torusRatio_mul]
      rw [show a₀=singleTorusParameter i₀ t from rfl,show a₂=singleTorusParameter i₂ t⁻¹ from rfl,
        torusRatio_singleParameter,torusRatio_singleParameter]
      simp only [Pi.one_apply,Units.val_one,Finset.prod_const_one,mul_one,Units.val_inv_eq_inv_val,map_inv₀]
      field_simp [t.ne_zero,hbar]
    · have hε₁ : ε=1 := by omega
      let d₀ := Units.mk0 (h.bar (t:F)/(t:F)) (div_ne_zero hbar t.ne_zero)
      let d : Fin ε → Fˣ := fun _ => d₀
      have hd (k : Fin ε) : h.norm (d k : F)=1 := by
        change h.norm (h.bar (t:F)/(t:F))=1
        rw [UnitaryFieldData.norm,map_div₀,h.bar_bar]
        field_simp [t.ne_zero,hbar]
      let a := singleTorusParameter i₀ t
      refine ⟨a,d,by simp [a,singleTorusParameter],by simp [a,singleTorusParameter,i₀,i₁],hd,?_⟩
      rw [torusRatio_singleParameter]
      simp [d,hε₁,d₀]
  obtain ⟨a,d,ha₀,ha₁,hd,hdet⟩ := hpar
  obtain ⟨g,_,hg⟩ := torusMat_mem_hypSU h a hd hdet
  have he (j : Fin r) :
      g • (Pi.single (.inl j) (1:F) : V) = (a j : F) • Pi.single (.inl j) 1 := by
    change g.val.val *ᵥ Pi.single (.inl j) (1:F) = _
    rw [hg]
    funext k
    rw [Matrix.mulVec_diagonal]
    by_cases hk : k=Sum.inl j
    · subst k
      simp [torusEntries]
    · simp [Pi.single_eq_of_ne hk]
  refine ⟨g,?_,?_⟩
  · simpa only [ha₀] using he i₀
  · simpa only [ha₁,Units.val_one,one_smul] using he i₁

/-- A signed flip for any ordered orthogonal pair in the geometric model. -/
theorem exists_unitary_signed_flip_of_orthogonal
    (hr : 2 ≤ r) (hε : ε ≤ 1) (hn : 5 ≤ 2*r+ε)
    {L M : I} (hne : L≠M) (ho : LineOrth h L M)
    {v w : V} (hv : v∈(L : Submodule F V)) (hw : w∈(M : Submodule F V)) :
    ∃ (g : hypSU h r ε) (a : Fˣ), h.norm (a:F) = -1 ∧ g • v=(a:F) • v ∧ g • w=w := by
  classical
  let i₀ : Fin r := ⟨0,by omega⟩
  let i₁ : Fin r := ⟨1,by omega⟩
  let e₀ : V := Pi.single (.inl i₀) 1
  let e₁ : V := Pi.single (.inl i₁) 1
  have he₀ : e₀≠0 := fun hh => (one_ne_zero : (1:F)≠0)
    (by simpa [e₀] using congrFun hh (Sum.inl i₀))
  have he₁ : e₁≠0 := fun hh => (one_ne_zero : (1:F)≠0)
    (by simpa [e₁] using congrFun hh (Sum.inl i₁))
  have h₀ : hypForm h r ε e₀ e₀=0 := by simp [e₀,hypForm_single_inl]
  have h₁ : hypForm h r ε e₁ e₁=0 := by simp [e₁,hypForm_single_inl]
  let L₀ : I := ⟨F ∙ e₀,span_mem_hypIsotropicLines h he₀ h₀⟩
  let L₁ : I := ⟨F ∙ e₁,span_mem_hypIsotropicLines h he₁ h₁⟩
  have heq : L₀≠L₁ := by
    intro hh
    have hspan : F ∙ e₀ = F ∙ e₁ := congrArg Subtype.val hh
    have hmem : e₀ ∈ F ∙ e₁ := by
      rw [← hspan]
      exact Submodule.mem_span_singleton_self e₀
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hmem
    have hf := congrFun ha (Sum.inl i₀)
    simp [e₀,e₁,i₀,i₁,Pi.smul_apply] at hf
  have ho' : LineOrth h L₀ L₁ := by
    apply (CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher.orth_span_iff
      (B := hypForm h r ε) e₀ e₁).mpr
    simp [e₀,e₁,hypForm_single_inl]
  obtain ⟨u,hu₀,hu₁⟩ := (hyp_pair_orbits h hne heq).mpr (iff_of_true ho ho')
  obtain ⟨a,ha⟩ := CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher.exists_norm_eq
    h (c := (-1:F)) (by simp)
  have ha0 : a≠0 := by rintro rfl; simp [UnitaryFieldData.norm] at ha
  let a' := Units.mk0 a ha0
  obtain ⟨t,ht₀,ht₁⟩ := exists_signed_torus_pair h hr hε hn a'
  have hv' : u • v ∈ F ∙ e₀ := by
    have he := Submodule.smul_mem_pointwise_smul v u (L : Submodule F V) hv
    rwa [show u • (L : Submodule F V) = F ∙ e₀ from congrArg Subtype.val hu₀] at he
  have hw' : u • w ∈ F ∙ e₁ := by
    have he := Submodule.smul_mem_pointwise_smul w u (M : Submodule F V) hw
    rwa [show u • (M : Submodule F V) = F ∙ e₁ from congrArg Subtype.val hu₁] at he
  have ht₀' : t • (u • v) = a • (u • v) := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv'
    rw [← hc,hypSU_acts_linear,show t • e₀=a • e₀ from ht₀,smul_smul,smul_smul,mul_comm]
  have ht₁' : t • (u • w) = u • w := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hw'
    rw [← hc,hypSU_acts_linear,show t • e₁=e₁ from ht₁]
  refine ⟨u⁻¹*t*u,a',ha,?_,?_⟩
  · rw [mul_assoc,mul_smul,mul_smul,ht₀',hypSU_acts_linear,inv_smul_smul]
    rfl
  · rw [mul_assoc,mul_smul,mul_smul,ht₁',inv_smul_smul]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
