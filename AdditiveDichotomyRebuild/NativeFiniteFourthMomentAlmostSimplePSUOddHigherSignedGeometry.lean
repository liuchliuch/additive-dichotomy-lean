import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherIncidence
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherTraceNormThree

/-! The form on two nonorthogonal lines gives the signed polar matrix. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open Matrix Module
open scoped Matrix Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

section NormSigns

variable {F : Type*} [Field F] (h : UnitaryFieldData 3 1 F)

def fieldThreeNormSign (x : F) : ℂ := by
  classical
  exact if h.norm x=1 then 1 else -1

theorem fieldThreeNormSign_sq (x : F) :
    fieldThreeNormSign h x * fieldThreeNormSign h x=1 := by
  classical
  by_cases hx : h.norm x=1 <;> simp [fieldThreeNormSign,hx]

theorem fieldThreeNormSign_ne_zero (x : F) : fieldThreeNormSign h x≠0 := by
  intro hh
  simpa [hh] using fieldThreeNormSign_sq h x

theorem fieldThreeNormSign_bar (x : F) :
    fieldThreeNormSign h (h.bar x)=fieldThreeNormSign h x := by
  classical
  have hh : h.norm (h.bar x)=h.norm x := by
    simp [UnitaryFieldData.norm,h.bar_bar,mul_comm]
  unfold fieldThreeNormSign
  rw [hh]

theorem fieldThreeNorm_cases (x : F) (hx : x≠0) :
    h.norm x=1 ∨ h.norm x = -1 := by
  classical
  letI : Finite F := h.finite
  let K := h.fixedField
  letI : Fintype K := Fintype.ofFinite _
  let e : K ≃+* ZMod 3 :=
    FiniteField.ringEquivOfCardEq (by
      simpa only [Nat.card_eq_fintype_card,ZMod.card,pow_one] using h.card_fixedField)
  let y : K := ⟨h.norm x,h.norm_mem_fixedField x⟩
  have hcases : e y=0 ∨ e y=1 ∨ e y = -1 := by
    have hAll : ∀ a : ZMod 3, a=0 ∨ a=1 ∨ a = -1 := by decide
    exact hAll _
  rcases hcases with h0 | h1 | hn
  · exfalso
    have hy : y=0 := (map_eq_zero_iff e e.injective).mp h0
    have hx' : h.bar x ≠ 0 := fun hh => hx (by rw [← h.bar_bar x,hh,map_zero])
    exact mul_ne_zero hx hx' (congrArg Subtype.val hy)
  · exact Or.inl (congrArg Subtype.val (e.injective (by simpa using h1) : y=1))
  · exact Or.inr (congrArg Subtype.val (e.injective (by simpa using hn) : y=(-1 : K)))

theorem fieldThreeNormSign_mul {x y : F} (hx : x≠0) (hy : y≠0) :
    fieldThreeNormSign h (x*y)=fieldThreeNormSign h x*fieldThreeNormSign h y := by
  have hxy : h.norm (x*y)=h.norm x*h.norm y := by simp only [UnitaryFieldData.norm,map_mul]; ring
  letI : CharP F 3 := h.charP
  have hneg : (-1 : F)≠1 := by
    intro hh
    have h2 : (2 : F)=0 := by linear_combination -hh
    have hd : 3 ∣ 2 := (CharP.cast_eq_zero_iff F 3 2).mp h2
    norm_num at hd
  rcases fieldThreeNorm_cases h x hx with h1 | h1 <;>
    rcases fieldThreeNorm_cases h y hy with h2 | h2 <;>
    simp [fieldThreeNormSign,hxy,h1,h2,hneg]

end NormSigns

variable {F : Type} [Field F] (h : UnitaryFieldData 3 1 F) {r ε : ℕ}
local notation "I" => hypIsotropicLines h r ε
local notation "V" => (HypIndex r ε → F)
local notation "B" => hypForm h r ε
variable (v : I → V)

/-- Signed incidence is zero on orthogonal pairs. On a nonorthogonal
pair it records the quadratic sign of its pairing norm. -/
def signedPolarIncidence (v : I → V) : Matrix I I ℂ :=
  fun L M => by
    classical
    exact if B (v L) (v M)=0 then 0 else fieldThreeNormSign h (B (v L) (v M))

theorem signedPolarIncidence_diag
    (hv : ∀ L : I, v L ∈ (L : Submodule F V)) (L : I) :
    signedPolarIncidence h v L L=0 := by
  simp [signedPolarIncidence,lineOrth_self h L (v L) (hv L) (v L) (hv L)]

theorem _root_.AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher.signedPolarIncidence_swap
    (v : hypIsotropicLines h r ε → HypIndex r ε → F)
    (L M : hypIsotropicLines h r ε) :
    signedPolarIncidence h v L M=signedPolarIncidence h v M L := by
  have hs := (hypForm_isSymm h (r := r) (ε := ε)).eq (v L) (v M)
  have hb (t : F) : h.bar t=0 ↔ t=0 := by
    constructor
    · intro ht
      rw [← h.bar_bar t,ht,map_zero]
    · rintro rfl
      exact map_zero _
  unfold signedPolarIncidence
  rw [← hs,hb,fieldThreeNormSign_bar]

/-- The norm sign is the exact change of orientation of a root under inner conjugation. -/
theorem _root_.AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher.signedPolarIncidence_covariant
    (v : hypIsotropicLines h r ε → HypIndex r ε → F)
    (g : hypSU h r ε) (L M : hypIsotropicLines h r ε) {a c : F} (ha : a≠0) (hc : c≠0)
    (hL : g • v L=a • v (g • L)) (hM : g • v M=c • v (g • M)) :
    signedPolarIncidence h v (g • L) (g • M) =
      (fieldThreeNormSign h a*fieldThreeNormSign h c)*signedPolarIncidence h v L M := by
  classical
  have hb : h.bar a≠0 := fun hh => ha (by rw [← h.bar_bar a,hh,map_zero])
  have hpair : h.bar a*c*B (v (g • L)) (v (g • M))=B (v L) (v M) := by
    have hf := hypForm_smul_smul h g (v L) (v M)
    rw [hL,hM] at hf
    simpa only [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_assoc,mul_left_comm] using hf
  by_cases hLM : B (v (g • L)) (v (g • M))=0
  · have he : B (v L) (v M)=0 := by rw [← hpair,hLM,mul_zero]
    simp [signedPolarIncidence,hLM,he]
  · have he : B (v L) (v M)≠0 := hpair ▸ mul_ne_zero (mul_ne_zero hb hc) hLM
    have hsign : fieldThreeNormSign h (B (v L) (v M)) =
        (fieldThreeNormSign h a*fieldThreeNormSign h c)*
          fieldThreeNormSign h (B (v (g • L)) (v (g • M))) := by
      rw [← hpair,fieldThreeNormSign_mul h (mul_ne_zero hb hc) hLM,
        fieldThreeNormSign_mul h hb hc,fieldThreeNormSign_bar h]
    simp only [signedPolarIncidence,hLM,he,if_false,hsign]
    rw [← mul_assoc,
      show (fieldThreeNormSign h a*fieldThreeNormSign h c)*
          (fieldThreeNormSign h a*fieldThreeNormSign h c)=1 by
        rw [mul_mul_mul_comm,fieldThreeNormSign_sq h,fieldThreeNormSign_sq h,one_mul],one_mul]

/-- The diagonal of the squared signed matrix is the nonorthogonal valency. -/
theorem _root_.AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher.signedPolarIncidence_sq_diag
    (v : hypIsotropicLines h r ε → HypIndex r ε → F)
    [Fintype (hypIsotropicLines h r ε)] (hr : 2 ≤ r)
    (hv : ∀ L : hypIsotropicLines h r ε, (L : Submodule F V)=F ∙ v L)
    (L : hypIsotropicLines h r ε) :
    (signedPolarIncidence (r := r) (ε := ε) h v *
      signedPolarIncidence (r := r) (ε := ε) h v) L L =
      (3 : ℂ)^(2*(2*r+ε)-3) := by
  classical
  have horth (M : I) : LineOrth h L M ↔ B (v L) (v M)=0 := by
    change SubOrtho B (L : Submodule F V) M ↔ _
    rw [hv L,hv M]
    exact orth_span_iff _ _
  have hmul (M : I) :
      signedPolarIncidence h v L M*signedPolarIncidence h v M L =
        if ¬ LineOrth h L M then 1 else 0 := by
    rw [signedPolarIncidence_swap h v M L]
    by_cases he : B (v L) (v M)=0
    · have ho := (horth M).mpr he
      simp [signedPolarIncidence,he,ho]
    · have hn := mt (horth M).mp he
      simp [signedPolarIncidence,he,hn,fieldThreeNormSign_sq]
  rw [Matrix.mul_apply]
  simp_rw [hmul]
  rw [Finset.sum_boole]
  have hc : (Finset.univ.filter fun M : I => ¬ LineOrth h L M).card =
      Nat.card {M : I // ¬ LineOrth h L M} := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype _ (by simp)).symm
  rw [hc,card_not_orth_hypLines h hr L]
  norm_num

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
