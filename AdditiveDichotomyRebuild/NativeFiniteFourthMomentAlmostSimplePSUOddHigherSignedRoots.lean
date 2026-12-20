import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedGeometry
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherGeometricRoots

/-! Actual generators of the geometric roots, with their signed scaling action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open Matrix Module CFSG.LinearGroups
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped Classical Matrix Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {p f r ε : ℕ} {F : Type} [Field F] (h : UnitaryFieldData p f F)
local notation "I" => hypIsotropicLines h r ε
local notation "V" => (HypIndex r ε → F)
local notation "B" => hypForm h r ε

section Three

variable (h₃ : UnitaryFieldData 3 1 F)

theorem traceZero_three_trichotomy (ζ t : h₃.traceZero) (hζ : (ζ:F)≠0) :
    t=0 ∨ t=ζ ∨ t=-ζ := by
  classical
  letI : Finite F := h₃.finite
  let K := h₃.fixedField
  letI : Fintype K := Fintype.ofFinite _
  let e : K ≃+* ZMod 3 :=
    FiniteField.ringEquivOfCardEq (by
      simpa only [Nat.card_eq_fintype_card,ZMod.card,pow_one] using h₃.card_fixedField)
  have hz := (h₃.mem_traceZero).mp ζ.property
  have ht := (h₃.mem_traceZero).mp t.property
  have hζbar : h₃.bar (ζ:F)=-(ζ:F) := by
    change (ζ:F)+h₃.bar (ζ:F)=0 at hz
    linear_combination hz
  have htbar : h₃.bar (t:F)=-(t:F) := by
    change (t:F)+h₃.bar (t:F)=0 at ht
    linear_combination ht
  let a : K := ⟨(t:F)/(ζ:F),by
    change h₃.bar ((t:F)/(ζ:F))=(t:F)/(ζ:F)
    rw [map_div₀,htbar,hζbar,neg_div_neg_eq]⟩
  have ha : (a:F)*(ζ:F)=t := div_mul_cancel₀ _ hζ
  have hAll : ∀ x : ZMod 3, x=0 ∨ x=1 ∨ x = -1 := by decide
  rcases hAll (e a) with h | h | h
  · left
    have he : a=0 := e.injective (by simpa using h)
    apply Subtype.ext
    simpa [he] using ha.symm
  · right; left
    have he : a=1 := e.injective (by simpa using h)
    apply Subtype.ext
    simpa [he] using ha.symm
  · right; right
    have he : a=-1 := e.injective (by simpa using h)
    apply Subtype.ext
    simpa [he] using ha.symm

theorem hypUnitaryRoot_pow_three {v : HypIndex r ε → F} (hv : hypForm h₃ r ε v v=0)
    (ζ : h₃.traceZero) : hypUnitaryRoot h₃ hv ζ ^ 3=1 := by
  letI : CharP F 3 := h₃.charP
  change hypUnitaryRootHom h₃ hv (Multiplicative.ofAdd ζ) ^ 3=1
  rw [← map_pow]
  have hh : (Multiplicative.ofAdd ζ)^3=1 := by
    change 3 • ζ=0
    apply Subtype.ext
    change 3 • (ζ:F)=0
    rw [← Nat.cast_smul_eq_nsmul F,CharP.cast_eq_zero F 3,zero_smul]
  rw [hh,map_one]

/-- The trace-zero root over field order three consists of the identity
and the two opposite nonidentity generators. -/
theorem lineRootElements_three {L : hypIsotropicLines h₃ r ε} {v : HypIndex r ε → F}
    (hv₀ : v≠0) (hv : hypForm h₃ r ε v v=0)
    (hL : (L : Submodule F (HypIndex r ε → F))=F ∙ v)
    (ζ : h₃.traceZero) (hζ : (ζ:F)≠0) :
    ∀ x ∈ lineRootElements h₃ L, x=1 ∨ x=hypProj h₃ r ε (hypUnitaryRoot h₃ hv ζ) ∨
      x=(hypProj h₃ r ε (hypUnitaryRoot h₃ hv ζ))⁻¹ := by
  rw [← range_hypProjectiveUnitaryRoot h₃ hv₀ hv hL]
  rintro _ ⟨c,rfl⟩
  rcases traceZero_three_trichotomy h₃ ζ c hζ with h0 | h1 | hn
  · left
    change hypProj h₃ r ε (hypUnitaryRoot h₃ hv c)=1
    rw [h0,hypUnitaryRoot_zero,map_one]
  · exact Or.inr (Or.inl (by rw [h1]))
  · right; right
    change hypProj h₃ r ε (hypUnitaryRoot h₃ hv c) =
      (hypProj h₃ r ε (hypUnitaryRoot h₃ hv ζ))⁻¹
    have hroot : hypUnitaryRoot h₃ hv (-ζ) = (hypUnitaryRoot h₃ hv ζ)⁻¹ :=
      (hypUnitaryRootHom h₃ hv).map_inv (Multiplicative.ofAdd ζ)
    rw [hn,hroot,map_inv]

theorem hypProjectiveUnitaryRoot_inner_sign {v w : HypIndex r ε → F}
    (hv : hypForm h₃ r ε v v=0) (hw : hypForm h₃ r ε w w=0)
    (g : hypSU h₃ r ε) {a : F} (ha : a≠0) (hg : g • v=a • w) (ζ : h₃.traceZero) :
    let π := hypProj h₃ r ε
    let t := π (hypUnitaryRoot h₃ hw ζ)
    MulAut.conj (π g) (π (hypUnitaryRoot h₃ hv ζ)) =
      if h₃.norm a=1 then t else t⁻¹ := by
  classical
  change (hypProj h₃ r ε g)*(hypProj h₃ r ε (hypUnitaryRoot h₃ hv ζ))*
      (hypProj h₃ r ε g)⁻¹ = _
  rw [← map_inv,← map_mul,← map_mul,hypUnitaryRoot_conjugation]
  simp only [hg]
  rw [hypUnitaryRoot_scale]
  let c : h₃.traceZero := ⟨h₃.norm a*(ζ:F),norm_smul_traceZero h₃ a ζ⟩
  change hypProj h₃ r ε (hypUnitaryRoot h₃ hw c) = _
  rcases fieldThreeNorm_cases h₃ a ha with ha₁ | haₙ
  · have hc : c=ζ := Subtype.ext (by simp [c,ha₁])
    simp [hc,ha₁]
  · have hc : c=-ζ := Subtype.ext (by simp [c,haₙ])
    letI : CharP F 3 := h₃.charP
    have hneg : (-1 : F)≠1 := by
      intro he
      have hTwo : (2 : F)=0 := by linear_combination -he
      have := (CharP.cast_eq_zero_iff F 3 2).mp hTwo
      norm_num at this
    rw [hc,haₙ,if_neg hneg]
    have hroot : hypUnitaryRoot h₃ hw (-ζ) = (hypUnitaryRoot h₃ hw ζ)⁻¹ :=
      (hypUnitaryRootHom h₃ hw).map_inv (Multiplicative.ofAdd ζ)
    rw [hroot,map_inv]

end Three

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
