import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherGeometricRoots
import CFSG.LocalAnalysis.ComponentInitial.FieldUnitaryTrace
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.CharP.Two

/-! Characters of the two dimensional Hermitian radical and their long root kernels. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUEvenHigher

open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open Multiplicative
open scoped Pointwise

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {F : Type} [Field F] {f : ℕ} (h : UnitaryFieldData 2 f F)

/-- The two diagonal coefficients and the upper off-diagonal coefficient. -/
abbrev HermitianRootCoordinates := h.fixedField × F × h.fixedField

/-- Coordinates of a scalar multiple of the Hermitian rank one operator of a vector. -/
def hermitianRootCoordinates (v : F × F) (t : h.fixedField) : HermitianRootCoordinates h :=
  (t * h.normHom v.1, (t : F) * v.1 * h.bar v.2, t * h.normHom v.2)

/-- The relative trace makes the off-diagonal pairing nondegenerate. -/
def hermitianTracePairing (a : HermitianRootCoordinates h) :
    HermitianRootCoordinates h →+ h.fixedField where
  toFun x := a.1 * x.1 + h.traceLin (a.2.1 * x.2.1) + a.2.2 * x.2.2
  map_zero' := by simp
  map_add' x y := by
    change a.1 * (x.1 + y.1) + h.traceLin (a.2.1 * (x.2.1 + y.2.1)) +
        a.2.2 * (x.2.2 + y.2.2) =
      (a.1 * x.1 + h.traceLin (a.2.1 * x.2.1) + a.2.2 * x.2.2) +
        (a.1 * y.1 + h.traceLin (a.2.1 * y.2.1) + a.2.2 * y.2.2)
    simp only [mul_add, map_add]
    ring

private theorem hermitianTracePairing_sub (a b x : HermitianRootCoordinates h) :
    hermitianTracePairing h (a - b) x =
      hermitianTracePairing h a x - hermitianTracePairing h b x := by
  change (a.1 - b.1) * x.1 + h.traceLin ((a.2.1 - b.2.1) * x.2.1) +
      (a.2.2 - b.2.2) * x.2.2 =
    (a.1 * x.1 + h.traceLin (a.2.1 * x.2.1) + a.2.2 * x.2.2) -
      (b.1 * x.1 + h.traceLin (b.2.1 * x.2.1) + b.2.2 * x.2.2)
  simp only [sub_mul, map_sub]
  ring

private theorem hermitianTracePairing_exists_one {a : HermitianRootCoordinates h} (ha : a ≠ 0) :
    ∃ x, hermitianTracePairing h a x = 1 := by
  by_cases h₁ : a.1 = 0
  · by_cases h₂ : a.2.2 = 0
    · have hmid : a.2.1 ≠ 0 := by
        intro hm
        apply ha
        exact Prod.ext h₁ (Prod.ext hm h₂)
      obtain ⟨y, hy⟩ := h.traceLin_surjective 1
      refine ⟨(0, a.2.1⁻¹ * y, 0), ?_⟩
      change a.1 * 0 + h.traceLin (a.2.1 * (a.2.1⁻¹ * y)) + a.2.2 * 0 = 1
      rw [← mul_assoc, mul_inv_cancel₀ hmid, one_mul, hy]
      simp
    · refine ⟨(0, 0, a.2.2⁻¹), ?_⟩
      change a.1 * 0 + h.traceLin (a.2.1 * 0) + a.2.2 * a.2.2⁻¹ = 1
      simp [h₂]
  · refine ⟨(a.1⁻¹, 0, 0), ?_⟩
    change a.1 * a.1⁻¹ + h.traceLin (a.2.1 * 0) + a.2.2 * 0 = 1
    simp [h₁]

theorem exists_hermitianTracePairing_character
    (χ : AddChar (HermitianRootCoordinates h) ℂ) :
    ∃ (ψ : AddChar h.fixedField ℂ) (a : HermitianRootCoordinates h),
      χ = ψ.compAddMonoidHom (hermitianTracePairing h a) := by
  classical
  letI : Finite F := h.finite
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (a := (1 : h.fixedField))).mpr one_ne_zero
  have hψ0 (y : h.fixedField) : ψ y ≠ 0 := by
    intro hz
    have he := ψ.map_add_eq_mul y (-y)
    rw [add_neg_cancel, ψ.map_zero_eq_one, hz, zero_mul] at he
    exact one_ne_zero he
  let A : HermitianRootCoordinates h → AddChar (HermitianRootCoordinates h) ℂ :=
    fun a => ψ.compAddMonoidHom (hermitianTracePairing h a)
  have hA : Function.Injective A := by
    intro a b hab
    by_contra hne
    obtain ⟨x, hx⟩ := hermitianTracePairing_exists_one h (sub_ne_zero.mpr hne)
    have hval := DFunLike.congr_fun hab x
    change ψ (hermitianTracePairing h a x) = ψ (hermitianTracePairing h b x) at hval
    apply hψ
    rw [← hx, hermitianTracePairing_sub, ψ.map_sub_eq_div, hval]
    exact div_self (hψ0 _)
  letI : Fintype (HermitianRootCoordinates h) := Fintype.ofFinite _
  have hsurj : Function.Surjective A :=
    ((Fintype.bijective_iff_injective_and_card A).mpr ⟨hA, by rw [AddChar.card_eq]⟩).2
  obtain ⟨a, ha⟩ := hsurj χ
  exact ⟨ψ, a, ha.symm⟩

private theorem hermitianTracePairing_root_scale (a : HermitianRootCoordinates h)
    (v : F × F) (t : h.fixedField) :
    hermitianTracePairing h a (hermitianRootCoordinates h v t) =
      t * hermitianTracePairing h a (hermitianRootCoordinates h v 1) := by
  have hmul : a.2.1 * ((t : F) * v.1 * h.bar v.2) =
      t • (a.2.1 * (v.1 * h.bar v.2)) := by
    change a.2.1 * ((t : F) * v.1 * h.bar v.2) = (t : F) * (a.2.1 * (v.1 * h.bar v.2))
    ring
  simp only [hermitianTracePairing, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    hermitianRootCoordinates, OneMemClass.coe_one, one_mul, hmul, map_smul, smul_eq_mul]
  ring

private theorem hermitianTracePairing_exists_root_zero (a : HermitianRootCoordinates h) :
    ∃ v : F × F, v ≠ 0 ∧ hermitianTracePairing h a (hermitianRootCoordinates h v 1) = 0 := by
  by_cases hd : a.2.2 = 0
  · refine ⟨(0, 1), fun he => one_ne_zero (congrArg Prod.snd he), ?_⟩
    apply Subtype.ext
    simp [hermitianTracePairing, hermitianRootCoordinates, hd, UnitaryFieldData.normHom,
      UnitaryFieldData.norm]
  · let d : h.fixedField := a.2.2
    let c : F := a.2.1
    let s : F := c / (d : F)
    have hdF : (d : F) ≠ 0 := fun he => hd (Subtype.ext he)
    have hs : (d : F) * s = c := by dsimp [s]; rw [mul_div_cancel₀ _ hdF]
    have hbar_d : h.bar (d : F) = d := d.property
    have hbars : (d : F) * h.bar s = h.bar c := by
      have he := congrArg h.bar hs
      simpa only [map_mul, hbar_d] using he
    obtain ⟨u, hu⟩ := h.normHom_surjective (h.normHom s - a.1 / d)
    let b := u - s
    refine ⟨(1, b), fun he => one_ne_zero (congrArg Prod.fst he), ?_⟩
    have hnorm : (d : F) * h.norm u = (d : F) * h.norm s - (a.1 : F) := by
      have he := congrArg Subtype.val hu
      change h.norm u = h.norm s - (a.1 : F) / (d : F) at he
      rw [he, mul_sub, mul_div_cancel₀ _ hdF]
    apply Subtype.ext
    change ((a.1 * (1 * h.normHom 1) +
      h.traceLin (c * (((1 : h.fixedField) : F) * 1 * h.bar b)) +
      d * (1 * h.normHom b) : h.fixedField) : F) = 0
    simp only [map_one, OneMemClass.coe_one, one_mul, mul_one, Subfield.coe_add,
      Subfield.coe_mul, h.coe_traceLin, h.coe_normHom, ZeroMemClass.coe_zero,
      UnitaryFieldData.trace, UnitaryFieldData.norm, map_mul, h.bar_bar]
    simp only [b, map_sub]
    simp only [UnitaryFieldData.norm] at hnorm
    linear_combination hnorm - (h.bar u - h.bar s) * hs - (u - s) * hbars

/-- Every character of the Hermitian radical is trivial on the long root of a direction. -/
theorem exists_hermitianRootCoordinates_character_trivial
    (χ : AddChar (HermitianRootCoordinates h) ℂ) :
    ∃ v : F × F, v ≠ 0 ∧ ∀ t : h.fixedField, χ (hermitianRootCoordinates h v t) = 1 := by
  obtain ⟨ψ, a, rfl⟩ := exists_hermitianTracePairing_character h χ
  obtain ⟨v, hv, hzero⟩ := hermitianTracePairing_exists_root_zero h a
  refine ⟨v, hv, fun t => ?_⟩
  rw [AddChar.compAddMonoidHom_apply, hermitianTracePairing_root_scale, hzero, mul_zero]
  exact ψ.map_zero_eq_one


open PSUOddHigher

variable {r ε : ℕ}
local notation "V" => (HypIndex r ε → F)
local notation "B" => hypForm h r ε

/-- A coordinate embedding of a totally isotropic plane. -/
structure HermitianRootPlane where
  embedding : (F × F) →ₗ[F] V
  injective : Function.Injective embedding
  orthogonal : ∀ v w, B (embedding v) (embedding w) = 0

/-- The first two hyperbolic coordinate lines give a canonical totally isotropic plane. -/
def standardHermitianRootPlane (hr : 2 ≤ r) : HermitianRootPlane h (r := r) (ε := ε) := by
  classical
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro he
    have hn := congrArg Fin.val he
    norm_num [i, j] at hn
  have hji := Ne.symm hij
  let b (k : Fin r) : V := Pi.single (.inl k) 1
  let E : (F × F) →ₗ[F] V :=
    { toFun := fun v => v.1 • b i + v.2 • b j
      map_add' := by
        intro u v
        change (u.1 + v.1) • b i + (u.2 + v.2) • b j =
          (u.1 • b i + u.2 • b j) + (v.1 • b i + v.2 • b j)
        simp only [add_smul]
        abel
      map_smul' := by
        intro a u
        change (a * u.1) • b i + (a * u.2) • b j = a • (u.1 • b i + u.2 • b j)
        rw [smul_add, mul_smul, mul_smul] }
  refine ⟨E, ?_, ?_⟩
  · intro u v he
    apply Prod.ext
    · have hu := congrFun he (Sum.inl i : HypIndex r ε)
      change (u.1 • b i + u.2 • b j) (.inl i) =
        (v.1 • b i + v.2 • b j) (.inl i) at hu
      simpa [b, hij, hji, Pi.add_apply, Pi.smul_apply] using hu
    · have hu := congrFun he (Sum.inl j : HypIndex r ε)
      change (u.1 • b i + u.2 • b j) (.inl j) =
        (v.1 • b i + v.2 • b j) (.inl j) at hu
      simpa [b, hij, hji, Pi.add_apply, Pi.smul_apply] using hu
  · have hpair (k l : Fin r) : B (b k) (b l) = 0 := by
      simp [b, hypForm_single_left]
    intro u v
    change B (u.1 • b i + u.2 • b j) (v.1 • b i + v.2 • b j) = 0
    simp [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.map_smul,
      LinearMap.smul_apply, hpair]

variable (P : HermitianRootPlane h (r := r) (ε := ε))

/-- In characteristic two the trace-zero parameters are precisely the fixed field. -/
def fixedFieldToTraceZero (a : h.fixedField) : h.traceZero :=
  ⟨a, by
    letI : CharP F 2 := h.charP
    have ha : h.bar (a : F) = a := a.property
    rw [h.mem_traceZero, UnitaryFieldData.trace, ha, ← two_mul, CharTwo.two_eq_zero, zero_mul]⟩

theorem fixedFieldToTraceZero_surjective : Function.Surjective (fixedFieldToTraceZero h) := by
  intro t
  letI : CharP F 2 := h.charP
  have ht := h.mem_traceZero.mp t.property
  change (t : F) + h.bar (t : F) = 0 at ht
  have he : h.bar (t : F) = (t : F) := by
    have ht' : (t : F) + (t : F) = 0 := by rw [← two_mul, CharTwo.two_eq_zero, zero_mul]
    exact add_left_cancel (ht.trans ht'.symm)
  refine ⟨⟨t, h.mem_fixedField.mpr he⟩, ?_⟩
  exact Subtype.ext rfl

private def planeFormCoordinates (x : V) : F × F :=
  (B (P.embedding (1, 0)) x, B (P.embedding (0, 1)) x)

private theorem planeFormCoordinates_add_emb (x : V) (v : F × F) :
    planeFormCoordinates h P (x + P.embedding v) = planeFormCoordinates h P x := by
  apply Prod.ext <;> simp [planeFormCoordinates, P.orthogonal]

private theorem planeForm_apply (v : F × F) (x : V) :
    B (P.embedding v) x = h.bar v.1 * (planeFormCoordinates h P x).1 +
      h.bar v.2 * (planeFormCoordinates h P x).2 := by
  have hs : v = v.1 • ((1, 0) : F × F) + v.2 • (0, 1) := by
    apply Prod.ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  calc
    _ = B (P.embedding (v.1 • ((1, 0) : F × F) + v.2 • (0, 1))) x :=
      congrArg (fun w => B (P.embedding w) x) hs
    _ = _ := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.map_smulₛₗ,
        LinearMap.smul_apply, smul_eq_mul, planeFormCoordinates]

private def planeAction (a : HermitianRootCoordinates h) (x : V) : F × F :=
  let b := planeFormCoordinates h P x
  ((a.1 : F) * b.1 + a.2.1 * b.2, h.bar a.2.1 * b.1 + (a.2.2 : F) * b.2)

private theorem planeAction_add (a b : HermitianRootCoordinates h) (x : V) :
    planeAction h P (a + b) x = planeAction h P a x + planeAction h P b x := by
  apply Prod.ext <;>
    simp [planeAction, Subfield.coe_add, add_mul] <;> ring

private theorem planeAction_zero (x : V) : planeAction h P 0 x = 0 := by
  apply Prod.ext <;> simp [planeAction]

private theorem planeAction_add_emb (a : HermitianRootCoordinates h) (x : V) (v : F × F) :
    planeAction h P a (x + P.embedding v) = planeAction h P a x := by
  simp only [planeAction, planeFormCoordinates_add_emb]

private theorem planeAction_root (v : F × F) (a : h.fixedField) (x : V) :
    planeAction h P (hermitianRootCoordinates h v a) x =
      ((a : F) * B (P.embedding v) x) • v := by
  apply Prod.ext <;> simp [planeAction, hermitianRootCoordinates, planeForm_apply h P,
    Subfield.coe_mul, h.coe_normHom, UnitaryFieldData.norm, map_mul, h.bar_bar,
    (show h.bar (a : F) = a from a.property), Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    ring

private def planeLongRoot (v : F × F) (a : h.fixedField) : hypSU h r ε :=
  hypUnitaryRoot h (P.orthogonal v v) (fixedFieldToTraceZero h a)

private theorem planeLongRoot_action (v : F × F) (a : h.fixedField) (x : V) :
    planeLongRoot h P v a • x = x + P.embedding (planeAction h P (hermitianRootCoordinates h v a) x) := by
  rw [planeAction_root, map_smul]
  exact hypUnitaryRoot_action h (P.orthogonal v v) (fixedFieldToTraceZero h a) x

private theorem planeLongRoot_product_action (u v : hypSU h r ε)
    (a b : HermitianRootCoordinates h)
    (hu : ∀ x, u • x = x + P.embedding (planeAction h P a x))
    (hv : ∀ x, v • x = x + P.embedding (planeAction h P b x)) (x : V) :
    (u * v) • x = x + P.embedding (planeAction h P (a + b) x) := by
  rw [mul_smul, hu, hv, planeAction_add_emb, planeAction_add, map_add]
  abel

private theorem hermitianCoordinates_decomposition (a : HermitianRootCoordinates h) :
    hermitianRootCoordinates h (a.2.1, 1) 1 +
      hermitianRootCoordinates h (1, 0) (a.1 - h.normHom a.2.1) +
      hermitianRootCoordinates h (0, 1) (a.2.2 - 1) = a := by
  have h0 : h.normHom (0 : F) = 0 := by
    apply Subtype.ext
    simp [UnitaryFieldData.norm]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [hermitianRootCoordinates, h0] <;> abel

private def hermitianPlaneElement (a : HermitianRootCoordinates h) : hypSU h r ε :=
  planeLongRoot h P (a.2.1, 1) 1 *
    planeLongRoot h P (1, 0) (a.1 - h.normHom a.2.1) *
    planeLongRoot h P (0, 1) (a.2.2 - 1)

private theorem hermitianPlaneElement_action (a : HermitianRootCoordinates h) (x : V) :
    hermitianPlaneElement h P a • x = x + P.embedding (planeAction h P a x) := by
  calc
    _ = x + P.embedding (planeAction h P
        (hermitianRootCoordinates h (a.2.1, 1) 1 +
          hermitianRootCoordinates h (1, 0) (a.1 - h.normHom a.2.1) +
          hermitianRootCoordinates h (0, 1) (a.2.2 - 1)) x) :=
      planeLongRoot_product_action h P _ _ _ _
        (planeLongRoot_product_action h P _ _ _ _ (planeLongRoot_action h P _ _)
          (planeLongRoot_action h P _ _)) (planeLongRoot_action h P _ _) x
    _ = _ := by rw [hermitianCoordinates_decomposition]

/-- The actual abelian subgroup acting by Hermitian shears on the unitary space. -/
def hermitianPlaneHom : Multiplicative (HermitianRootCoordinates h) →* hypSU h r ε where
  toFun a := hermitianPlaneElement h P a.toAdd
  map_one' := by
    apply hypSU_eq_of_vector_action h
    intro x
    change hermitianPlaneElement h P 0 • x = _
    rw [hermitianPlaneElement_action, planeAction_zero, map_zero, add_zero, one_smul]
  map_mul' a b := by
    apply hypSU_eq_of_vector_action h
    intro x
    change hermitianPlaneElement h P (a.toAdd + b.toAdd) • x =
      (hermitianPlaneElement h P a.toAdd * hermitianPlaneElement h P b.toAdd) • x
    rw [hermitianPlaneElement_action, planeLongRoot_product_action h P _ _ _ _
      (hermitianPlaneElement_action h P a.toAdd) (hermitianPlaneElement_action h P b.toAdd)]

theorem hermitianPlaneHom_apply_root (v : F × F) (t : h.fixedField) :
    hermitianPlaneHom h P (ofAdd (hermitianRootCoordinates h v t)) =
      hypUnitaryRoot h (P.orthogonal v v) (fixedFieldToTraceZero h t) := by
  apply hypSU_eq_of_vector_action h
  intro x
  exact (hermitianPlaneElement_action h P _ x).trans (planeLongRoot_action h P v t x).symm

/-- Every unit-valued character of the actual Hermitian shear parameters
kills the entire long root of a nonzero vector in the plane. -/
theorem exists_hermitianPlane_character_trivial_on_long_root
    (χ : Multiplicative (HermitianRootCoordinates h) →* ℂˣ) :
    ∃ v : F × F, P.embedding v ≠ 0 ∧ ∀ t : h.traceZero,
      ∃ a : HermitianRootCoordinates h,
        hermitianPlaneHom h P (ofAdd a) = hypUnitaryRoot h (P.orthogonal v v) t ∧
          χ (ofAdd a) = 1 := by
  let ψ : AddChar (HermitianRootCoordinates h) ℂ :=
    AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp χ)
  obtain ⟨v, hv, hχ⟩ := exists_hermitianRootCoordinates_character_trivial h ψ
  refine ⟨v, ?_, fun t => ?_⟩
  · intro he
    apply hv
    exact P.injective (he.trans (map_zero P.embedding).symm)
  · obtain ⟨t', rfl⟩ := fixedFieldToTraceZero_surjective h t
    refine ⟨hermitianRootCoordinates h v t', hermitianPlaneHom_apply_root h P v t', ?_⟩
    apply Units.ext
    exact hχ t'

end

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUEvenHigher
