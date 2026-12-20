import CFSG.RankThree.Classical.SteinbergBJSymplecticSquareZeroCentralizer
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! An actual additive weight of a Siegel subgroup defines a linear
functional on its symmetric parameters and a quadratic form on the
stabilized isotropic coordinate space. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.RankThree.Classical
open Module LinearMap
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

/-- Symmetric matrix parameters with their linear structure. Their
additive group is the actual domain of the Axiom Siegel homomorphism. -/
def siegelSymmetricSubmodule (a : ℕ) (F : Type) [Field F] :
    Submodule F (Matrix (Fin a) (Fin a) F) where
  carrier := {B | Bᵀ=B}
  zero_mem' := Matrix.transpose_zero
  add_mem' := by
    intro A B hA hB
    change Aᵀ=A at hA
    change Bᵀ=B at hB
    change (A+B)ᵀ=A+B
    rw [Matrix.transpose_add,hA,hB]
  smul_mem' := by
    intro c A hA
    change Aᵀ=A at hA
    change (c • A)ᵀ=c • A
    rw [Matrix.transpose_smul,hA]

/-- The actual Axiom map from the additive Siegel matrices. -/
def siegelModelParameter (a : ℕ) (F : Type) [Field F] :
    Multiplicative (siegelSymmetricSubmodule a F) →* StatedSp a F where
  toFun B := siegelElt B.toAdd.property
  map_one' := Subtype.ext siegelGL_zero
  map_mul' _ _ := Subtype.ext (siegelGL_add _ _)

variable {F : Type} [Field F] [Fintype F]

private def scalarRestriction {V : Type} [AddCommGroup V] [Module F V]
    (χ : Multiplicative V →* ℂˣ) (v : V) : AddChar F ℂ where
  toFun t := (χ (Multiplicative.ofAdd (t • v)):ℂ)
  map_zero_eq_one' := by simp only [zero_smul,ofAdd_zero,map_one,Units.val_one]
  map_add_eq_mul' := by
    intro s t
    rw [add_smul,ofAdd_add,map_mul,Units.val_mul]

/-- A complex character of the additive group of a finite-field
space is a primitive additive character composed with a unique
field-linear functional. -/
theorem exists_linear_parameter_of_additive_weight
    {V : Type} [AddCommGroup V] [Module F V] (χ : Multiplicative V →* ℂˣ) :
    ∃ l : V →ₗ[F] F,
      ∀ (v : V) (t : F),
        (χ (Multiplicative.ofAdd (t • v)):ℂ) =
          AddChar.FiniteField.primitiveChar_to_Complex F (l v*t) := by
  classical
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  have hi : Function.Injective ψ.mulShift := AddChar.to_mulShift_inj_of_isPrimitive hψ
  have hb : Function.Bijective ψ.mulShift :=
    (Fintype.bijective_iff_injective_and_card ψ.mulShift).mpr ⟨hi,AddChar.card_eq.symm⟩
  let e := Equiv.ofBijective ψ.mulShift hb
  let f (v : V) := e.symm (scalarRestriction χ v)
  have hF (v : V) (t : F) : (χ (Multiplicative.ofAdd (t • v)):ℂ)=ψ (f v*t) := by
    have h := congrArg (fun c : AddChar F ℂ => c t) (e.apply_symm_apply (scalarRestriction χ v))
    exact h.symm
  let l : V →ₗ[F] F :=
    { toFun := f
      map_add' := fun v w => hi (by
        apply DFunLike.ext
        intro t
        change ψ (f (v+w)*t)=ψ ((f v+f w)*t)
        rw [←hF,smul_add,ofAdd_add,map_mul,Units.val_mul,hF,hF,add_mul,
          AddChar.map_add_eq_mul])
      map_smul' := fun b v => hi (by
        apply DFunLike.ext
        intro t
        change ψ (f (b • v)*t)=ψ ((b*f v)*t)
        rw [←hF,smul_smul,hF]
        congr 1
        ring) }
  exact ⟨l,hF⟩

variable {a : ℕ}

/-- Symmetric rank one parameter attached to a vector in the
isotropic coordinate space. -/
def siegelRankOne (v : Fin a → F) : siegelSymmetricSubmodule a F :=
  ⟨Matrix.vecMulVec v v,by ext i j; simp [Matrix.vecMulVec_apply,mul_comm]⟩

private def siegelCrossTerm (v w : Fin a → F) : siegelSymmetricSubmodule a F :=
  ⟨Matrix.vecMulVec v w+Matrix.vecMulVec w v,by
    ext i j
    simp only [Matrix.transpose_apply,Matrix.add_apply,Matrix.vecMulVec_apply]
    ring⟩

private theorem siegelRankOne_add (v w : Fin a → F) :
    siegelRankOne (v+w)=siegelRankOne v+siegelRankOne w+siegelCrossTerm v w := by
  apply Subtype.ext
  ext i j
  simp [siegelRankOne,siegelCrossTerm,Matrix.vecMulVec_apply]
  ring

private theorem siegelRankOne_smul (b : F) (v : Fin a → F) :
    siegelRankOne (b • v)=(b*b) • siegelRankOne v := by
  apply Subtype.ext
  ext i j
  simp [siegelRankOne,Matrix.vecMulVec_apply,smul_eq_mul]
  ring

/-- The coefficient of the actual long-root restriction is the values
of this quadratic form on the isotropic coordinates. -/
def siegelWeightQuadratic (l : siegelSymmetricSubmodule a F →ₗ[F] F) :
    QuadraticForm F (Fin a → F) :=
  QuadraticMap.ofPolar (fun v => l (siegelRankOne v))
    (fun b v => by rw [siegelRankOne_smul,map_smul])
    (by
      intro v w z
      have h (x y : Fin a → F) : QuadraticMap.polar (fun u => l (siegelRankOne u)) x y =
          l (siegelCrossTerm x y) := by
        unfold QuadraticMap.polar
        change l (siegelRankOne (x+y))-l (siegelRankOne x)-l (siegelRankOne y) = _
        rw [siegelRankOne_add,map_add,map_add]
        ring
      rw [h,h,h,←map_add]
      congr 1
      apply Subtype.ext
      ext i j
      simp [siegelCrossTerm,Matrix.vecMulVec_apply]
      ring)
    (by
      intro b v w
      have h (x y : Fin a → F) : QuadraticMap.polar (fun u => l (siegelRankOne u)) x y =
          l (siegelCrossTerm x y) := by
        unfold QuadraticMap.polar
        change l (siegelRankOne (x+y))-l (siegelRankOne x)-l (siegelRankOne y) = _
        rw [siegelRankOne_add,map_add,map_add]
        ring
      rw [h,h,←map_smul]
      congr 1
      apply Subtype.ext
      ext i j
      simp [siegelCrossTerm,Matrix.vecMulVec_apply,smul_eq_mul]
      ring)

/-- Every quadratic form over a finite field of characteristic two in
dimension at least three has a nonzero zero. Choose an independent
vector in the polar kernel of one nonzero value and rescale by a square
root of the ratio of the two values. -/
theorem finite_char_two_quadratic_exists_nonzero_zero
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [CharP F 2]
    (Q : QuadraticForm F V) (hDim : 3 ≤ finrank F V) :
    ∃ z : V, z ≠ 0 ∧ Q z=0 := by
  classical
  by_cases hQ : ∀ u, Q u=0
  · obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0<finrank F V)
    exact ⟨u,hu,hQ u⟩
  push_neg at hQ
  obtain ⟨u,hu⟩ := hQ
  have hu₀ : u ≠ 0 := fun h => hu (by rw [h]; exact map_zero Q)
  let B := QuadraticMap.polarBilin Q u
  have hk : 2 ≤ finrank F B.ker := by
    have hb := B.finrank_range_add_finrank_ker
    have hr : finrank F B.range ≤ 1 := by
      simpa only [finrank_self] using (Submodule.finrank_le B.range)
    omega
  let L := Submodule.span F {u}
  have hv : ∃ v : V, v ∈ B.ker ∧ v ∉ L := by
    by_contra! h
    have he : B.ker ≤ L := fun v hv => h v hv
    have hle := LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective he)
    have hOne : finrank F L=1 := finrank_span_singleton hu₀
    omega
  obtain ⟨v,hv,hvL⟩ := hv
  obtain ⟨b,hb⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) (Q v/Q u)
  have hprod : (b*b)*Q u=Q v := by
    rw [←hb,div_mul_cancel₀ _ hu]
  have hB : QuadraticMap.polar Q u v=0 := by
    have he := LinearMap.mem_ker.mp hv
    simpa only [B,QuadraticMap.polarBilin_apply_apply] using he
  refine ⟨v+b • u,?_,?_⟩
  · intro h
    have he : v=-(b • u) := eq_neg_of_add_eq_zero_left h
    apply hvL
    rw [he]
    exact L.neg_mem (L.smul_mem b (Submodule.mem_span_singleton_self u))
  · have hpolar : QuadraticMap.polar Q v (b • u)=0 := by
      rw [QuadraticMap.polar_comm,QuadraticMap.polar_smul_left,hB,smul_zero]
    have he : Q (v+b • u)=Q v+Q (b • u) := by
      unfold QuadraticMap.polar at hpolar
      exact (sub_eq_zero.mp (by simpa only [sub_sub] using hpolar))
    rw [he,QuadraticMap.map_smul,smul_eq_mul,hprod,←two_mul,CharTwo.two_eq_zero,zero_mul]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
