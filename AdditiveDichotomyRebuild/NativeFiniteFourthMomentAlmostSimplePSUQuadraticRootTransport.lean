import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherGeometricRoots

/-! Fixed-field parameters for the geometric roots, with the actual
semilinear transport under every projective unitary automorphism. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open CFSG.ClassicalGroups.UnitaryFlag CFSG.LinearGroups
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open Matrix Module
open scoped Matrix Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {p f r ε : ℕ} {F : Type} [Field F] (h : UnitaryFieldData p f F)
local notation "K" => h.fixedField
local notation "I" => hypIsotropicLines h r ε
local notation "V" => (HypIndex r ε → F)
local notation "B" => hypForm h r ε

private theorem bar_traceZero (z : h.traceZero) : h.bar (z:F)=-(z:F) := by
  have hz := (h.mem_traceZero).mp z.property
  change (z:F)+h.bar (z:F)=0 at hz
  linear_combination hz

theorem exists_nonzero_traceZero : ∃ ζ : h.traceZero, (ζ:F)≠0 := by
  obtain ⟨x,hx⟩ := h.exists_bar_ne
  refine ⟨⟨x-h.bar x,(h.mem_traceZero).mpr ?_⟩,sub_ne_zero.mpr hx.symm⟩
  unfold UnitaryFieldData.trace
  rw [map_sub,h.bar_bar]
  ring

/-- The root parameter is the coefficient of a nonzero trace-zero vector. -/
def unitaryRootParameter (ζ : h.traceZero) (hζ : (ζ:F)≠0) : K ≃+ h.traceZero where
  toFun t := ⟨(t:F)*(ζ:F),(h.mem_traceZero).mpr (by
    unfold UnitaryFieldData.trace
    rw [map_mul,show h.bar (t:F)=(t:F) from t.property,bar_traceZero h,mul_neg,add_neg_cancel])⟩
  invFun c := ⟨(c:F)/(ζ:F),(h.mem_fixedField).mpr (by
    rw [map_div₀,bar_traceZero h,bar_traceZero h,neg_div_neg_eq])⟩
  left_inv t := Subtype.ext (mul_div_cancel_right₀ _ hζ)
  right_inv c := Subtype.ext (div_mul_cancel₀ _ hζ)
  map_add' x y := Subtype.ext (add_mul _ _ _)

private theorem bar_comm_ringEquiv (τ : F ≃+* F) (x : F) :
    h.bar (τ x)=τ (h.bar x) := by rw [h.bar_apply,h.bar_apply,map_pow]

/-- A field automorphism preserves the fixed subfield of the unitary involution. -/
def fixedFieldAut (τ : F ≃+* F) : K ≃+* K where
  toFun t := ⟨τ t,(h.mem_fixedField).mpr (by
    rw [bar_comm_ringEquiv h,show h.bar (t:F)=t from t.property])⟩
  invFun t := ⟨τ.symm t,(h.mem_fixedField).mpr (by
    rw [bar_comm_ringEquiv h,show h.bar (t:F)=t from t.property])⟩
  left_inv t := Subtype.ext (τ.symm_apply_apply _)
  right_inv t := Subtype.ext (τ.apply_symm_apply _)
  map_mul' t u := Subtype.ext (map_mul τ _ _)
  map_add' t u := Subtype.ext (map_add τ _ _)

/-- Canonical projective map of the ordinary additive root group. -/
def unitaryProjectiveRoot {v : V} (hv : B v v=0) (ζ : h.traceZero) (hζ : (ζ:F)≠0) :
    Multiplicative K →* hypPSU h r ε :=
  (hypProj h r ε).comp ((hypUnitaryRootHom h hv).comp
    (unitaryRootParameter h ζ hζ).toMultiplicative.toMonoidHom)

theorem unitaryProjectiveRoot_injective {v : V} (hv₀ : v≠0) (hv : B v v=0)
    (ζ : h.traceZero) (hζ : (ζ:F)≠0) :
    Function.Injective (unitaryProjectiveRoot h hv ζ hζ) := by
  rw [← MonoidHom.ker_eq_bot_iff,eq_bot_iff]
  intro x hx
  apply Subgroup.mem_bot.mpr
  by_contra hxn
  have hx0 : (x.toAdd : F)≠0 := fun hz => hxn (congrArg Multiplicative.ofAdd (Subtype.ext hz))
  have he : hypProj h r ε (hypUnitaryRoot h hv ((unitaryRootParameter h ζ hζ) x.toAdd))=1 := hx
  exact hypProjectiveUnitaryRoot_ne_one h hv₀ hv _
    (mul_ne_zero hx0 hζ) he

theorem range_unitaryProjectiveRoot {L : I} {v : V} (hv₀ : v≠0) (hv : B v v=0)
    (hL : (L : Submodule F V)=F ∙ v) (ζ : h.traceZero) (hζ : (ζ:F)≠0) :
    Set.range (unitaryProjectiveRoot h hv ζ hζ) = lineRootElements h L := by
  rw [← range_hypProjectiveUnitaryRoot h hv₀ hv hL]
  apply Set.Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨(unitaryRootParameter h ζ hζ) t.toAdd,rfl⟩
  · rintro _ ⟨t,rfl⟩
    obtain ⟨x,rfl⟩ := (unitaryRootParameter h ζ hζ).surjective t
    exact ⟨Multiplicative.ofAdd x,rfl⟩

theorem unitaryProjectiveRoot_pow {v : V} (hv : B v v=0) (ζ : h.traceZero)
    (hζ : (ζ:F)≠0) (x : Multiplicative K) : (unitaryProjectiveRoot h hv ζ hζ x)^p=1 := by
  letI : CharP F p := h.charP
  have hx : x^p=1 := by
    change p • x.toAdd=0
    apply Subtype.ext
    change p • ((x.toAdd : K):F)=0
    rw [← Nat.cast_smul_eq_nsmul F,CharP.cast_eq_zero F p,zero_smul]
  rw [← map_pow,hx,map_one]

/-- In the fixed-field root coordinate, a projective automorphism is a
nonzero scalar followed by a field automorphism. -/
theorem unitaryProjectiveRoot_semilinear
    (hp₂ : p≠2) (hr : 1≤r) (hε : ε≤1) (hn : 3≤2*r+ε)
    (v : I → V) (hv₀ : ∀ L, v L≠0) (hv : ∀ L, B (v L) (v L)=0)
    (hvL : ∀ L : I, (L : Submodule F V)=F ∙ v L)
    (ζ : h.traceZero) (hζ : (ζ:F)≠0)
    (α : MulAut (hypPSU h r ε)) (L : I) :
    ∃ (u : Kˣ) (τ : K ≃+* K), ∀ x : K,
      α (unitaryProjectiveRoot h (hv L) ζ hζ (Multiplicative.ofAdd x)) =
        unitaryProjectiveRoot h (hv (linePerm h hr hε α L)) ζ hζ
          (Multiplicative.ofAdd ((u:K)*τ x)) := by
  obtain ⟨g,rfl⟩ := semilinearAutHom_surjective h hr hε hp₂ hn α
  let φ := g.val.right
  let M := semilinearPointAction h r ε g L
  have heM : linePerm h hr hε (semilinearAutHom h hr hε g) L=M := by rw [linePerm_semilinearAutHom]
  obtain ⟨μ,hμ₀,hμ,hform⟩ := semiVector_hypForm h g
  let w := semiVector h g (v L)
  have hw0 : w≠0 := fun he => hv₀ L ((semiVector_bijective h g).injective
    (he.trans (semiVector_zero h g).symm))
  have hwI : B w w=0 := by rw [show w=semiVector h g (v L) from rfl,hform,hv,map_zero,mul_zero]
  have hM : F ∙ w=F ∙ v M := (semiVector_span h g L (v L) (hvL L)).symm.trans (hvL M)
  have hm : w∈F ∙ v M := hM ▸ Submodule.mem_span_singleton_self w
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
  have ha₀ : a≠0 := fun he => hw0 (by rw [← ha,he,zero_smul])
  let τ := fixedFieldAut h φ
  have hφζ : φ (ζ:F)≠0 := fun he => hζ (φ.injective (by simpa using he))
  have hnorm₀ : h.norm a≠0 := by
    apply mul_ne_zero ha₀
    intro hh
    exact ha₀ (by rw [← h.bar_bar a,hh,map_zero])
  let rootScalar : F := h.norm a*(φ (ζ:F)/(ζ:F))/μ
  have hScalarNe : rootScalar≠0 := div_ne_zero (mul_ne_zero hnorm₀ (div_ne_zero hφζ hζ)) hμ₀
  have hScalarFixed : rootScalar∈K := (h.mem_fixedField).mpr (by
    dsimp [rootScalar]
    rw [map_div₀,map_mul,(h.mem_fixedField).mp (h.norm_mem_fixedField a),map_div₀,
      bar_comm_ringEquiv h,bar_traceZero h,map_neg,neg_div_neg_eq,hμ])
  let u : Kˣ := Units.mk0 ⟨rootScalar,hScalarFixed⟩ (fun he => hScalarNe (congrArg Subtype.val he))
  refine ⟨u,τ,fun x => ?_⟩
  rw [heM]
  let c := unitaryRootParameter h ζ hζ x
  let t : h.traceZero := ⟨φ (c:F)/μ,(h.mem_traceZero).mpr (by
    unfold UnitaryFieldData.trace
    rw [map_div₀,bar_comm_ringEquiv h,bar_traceZero h,map_neg,hμ,neg_div,add_neg_cancel])⟩
  let A := hypUnitaryRoot h (hv L) c
  have hA : (⟨_,conj_mem_hypSU g.property A⟩ : hypSU h r ε) =
      hypUnitaryRoot h hwI t := by
    apply hypSU_eq_of_vector_action h
    intro y
    obtain ⟨x',rfl⟩ := (semiVector_bijective h g).surjective y
    rw [semiVector_conj_apply h g A x',show A • x'=x'+((c:F)*B (v L) x') • v L from
      hypUnitaryRoot_action h (hv L) c x',semiVector_add_smul,
      hypUnitaryRoot_action,show B w (semiVector h g x')=μ*φ (B (v L) x') from hform _ _]
    change _ + φ ((c:F)*B (v L) x') • w =
      _ + ((φ (c:F)/μ)*(μ*φ (B (v L) x'))) • w
    rw [map_mul]
    congr 2
    field_simp [hμ₀]
  have hwEq : hypUnitaryRoot h hwI t =
      hypUnitaryRoot h (hv M) (unitaryRootParameter h ζ hζ ((u:K)*τ x)) := by
    have hScaled : B (a • v M) (a • v M)=0 := by rw [ha]; exact hwI
    have hEqScaled : hypUnitaryRoot h hwI t=hypUnitaryRoot h hScaled t := by
      apply hypSU_eq_of_vector_action h
      intro y
      rw [hypUnitaryRoot_action,hypUnitaryRoot_action,ha]
    rw [hEqScaled,hypUnitaryRoot_scale h (hv M) a t]
    congr 1
    apply Subtype.ext
    change h.norm a*(φ ((x:F)*(ζ:F))/μ) = (rootScalar*φ (x:F))*(ζ:F)
    dsimp [rootScalar]
    rw [map_mul]
    field_simp [hμ₀,hζ]
  change semilinearAutHom h hr hε g (hypProj h r ε A) = _
  rw [semilinearAutHom_apply,hA,hwEq]
  rfl

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
