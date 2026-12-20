import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPrimitiveWeightedRoot
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentExtraspecialInvolutionSpace
import CFSG.RankThree.PartOne.KC.SymplecticFullRankTwo

/-! Uniform conjugacy of the nonzero characteristic-two parameters
makes the literal root Gram matrix scalar on its augmentation. In
particular every nontrivial multiplicative weight gives a nonzero
traceless matrix, including characters with a kernel. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.LocalAnalysis.ComponentInitial CFSG.RankThree.Classical
open CFSG.RankThree.PartOne.KCSpFull
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open Module Representation
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {F : Type} {G ι : Type*} [Field F] [Fintype F] [CharP F 2] [Group G]
  [Fintype ι] [DecidableEq ι] {a : ℕ}

private theorem even_transvection_ne_one {v : LongRootSpace a F} (hv : v ≠ 0) :
    spTransvection v 1 ≠ 1 := by
  intro h
  obtain ⟨z,hz⟩ : ∃ z, spForm a F z v ≠ 0 := by
    by_contra! h0
    exact hv (spForm_nondegenerate.2 _ h0)
  have he := congrArg (fun s : StatedSp a F => spEnd s z) h
  rw [spEnd_spTransvection,spEnd_one,Module.End.one_apply,one_mul,add_eq_left] at he
  exact hv ((smul_eq_zero.mp he).resolve_left hz)

/-- All nonzero parameters on an actual binary-field long-root line are
conjugate inside the natural symplectic model. -/
theorem even_root_conj_one {v : LongRootSpace a F} (hv : v ≠ 0) {t : F} (ht : t ≠ 0) :
    ∃ g : StatedSp a F, g*spTransvection v 1*g⁻¹=spTransvection v t := by
  obtain ⟨s,hs⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) t
  have hs0 : s ≠ 0 := fun h => ht (by simpa [h] using hs)
  obtain ⟨g,hg⟩ := exists_spEnd_eq hv (smul_ne_zero hs0 hv)
  refine ⟨g,?_⟩
  rw [CFSG.RankThree.PartOne.CTP.spTransvection_conj,hg,
    CFSG.RankThree.PartOne.CTP.spTransvection_smul,mul_one,←hs]

private theorem even_involution_trace_ne_degree (D : Module.End ℂ (ι → ℂ))
    (hD : D^2=1) (hneq : D ≠ 1) :
    LinearMap.trace ℂ (ι → ℂ) D ≠ (Fintype.card ι:ℂ) := by
  intro he
  have hEig : D.eigenspace (-1) ≠ ⊥ := by
    intro hbot
    apply hneq
    apply LinearMap.ext
    intro x
    have hDx : D (D x)=x := by
      simpa only [pow_two,Module.End.mul_apply,Module.End.one_apply] using LinearMap.congr_fun hD x
    have hx : x-D x ∈ D.eigenspace (-1) := by
      apply Module.End.mem_eigenspace_iff.mpr
      rw [map_sub,hDx,neg_one_smul,neg_sub]
    rw [hbot,Submodule.mem_bot] at hx
    exact (sub_eq_zero.mp hx).symm
  letI : Nontrivial (D.eigenspace (-1)) := Submodule.nontrivial_iff_ne_bot.mpr hEig
  have hpos : 0 < finrank ℂ (D.eigenspace (-1)) := Module.finrank_pos
  have hz : (finrank ℂ (D.eigenspace (-1)):ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos.ne'
  have h := trace_sub_twice_finrank_negative hD
  rw [he,Module.finrank_fintype_fun_eq_card] at h
  exact hz (by linear_combination h/2)

private theorem weighted_root_trace_pair
    (M : F → Mat ι) (d t : ℂ)
    (hM : ∀ x y, Matrix.trace (M x*M y) = (if x=y then d else t))
    (u v : F → ℂ) :
    Matrix.trace ((∑ x, u x • M x)*(∑ y, v y • M y)) =
      (d-t)*(∑ x, u x*v x)+t*(∑ x,u x)*(∑ y,v y) := by
  classical
  have hsplit (x y : F) : Matrix.trace (M x*M y) =
      (if x=y then d-t else 0)+t := by
    rw [hM]
    split <;> ring
  conv_lhs =>
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    simp only [Matrix.smul_mul]
    simp only [Matrix.mul_smul,
      Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,hsplit]
  have he (x : F) : (∑ y : F, u x * (v y * ((if x=y then d-t else 0)+t))) =
      u x*v x*(d-t)+u x*t*(∑ y, v y) := by
    simp_rw [mul_add,Finset.sum_add_distrib]
    have hx : (∑ y : F, u x * (v y * (if x=y then d-t else 0)))=u x*v x*(d-t) := by
      rw [Finset.sum_eq_single x]
      · rw [if_pos rfl,mul_assoc]
      · intro y _ hy
        rw [if_neg (Ne.symm hy),mul_zero,mul_zero]
      · simp
    rw [hx]
    congr 1
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul]
    ring
  simp_rw [he,Finset.sum_add_distrib]
  simp_rw [←Finset.sum_mul]
  ring

/-- Only conjugacy of the model parameters is required for the zero trace,
so this statement applies to any represented restriction. -/
theorem even_root_weight_trace_eq_zero
    (η : MulChar F ℂ) (hη : η ≠ 1)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G)
    {v : LongRootSpace a F} (hv : v ≠ 0) :
    Matrix.trace (primitiveWeightedRoot η ρ β v)=0 := by
  classical
  let σ := MultiplicityBellForms.representation (ρ.comp β)
  let M (s : F) : Mat ι := (ρ (β (spTransvection v s))).val
  let T := (M 1).trace
  have hTrace (s : F) : σ.character (spTransvection v s)=(M s).trace := by
    change LinearMap.trace ℂ (ι → ℂ) (Matrix.toLin' (M s))=_
    rw [Matrix.trace_toLin'_eq]
  have ht (s : F) : η s * (M s).trace=η s*T := by
    by_cases hs : s=0
    · subst s
      rw [η.map_zero,zero_mul,zero_mul]
    · obtain ⟨g,hg⟩ := even_root_conj_one hv hs
      rw [←hTrace,←hg,σ.char_conj,hTrace]
  change Matrix.trace (∑ t : F, η t • M t)=0
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_smul,smul_eq_mul]
  simp_rw [ht,←Finset.sum_mul,MulChar.sum_eq_zero_of_ne_one hη,zero_mul]

/-- Every genuine nontrivial root weight is traceless and nonzero.
The proof uses the actual represented additive root and its constant
pair trace, without an injectivity condition on the multiplicative
character. -/
theorem even_root_weight_traceless_ne_zero
    (η : MulChar F ℂ) (hη : η ≠ 1)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (β : StatedSp a F →* G) (hβ : Function.Injective β)
    {v : LongRootSpace a F} (hv : v ≠ 0) :
    Matrix.trace (primitiveWeightedRoot η ρ β v)=0 ∧
      primitiveWeightedRoot η ρ β v ≠ 0 := by
  classical
  let σ := MultiplicityBellForms.representation (ρ.comp β)
  let c := longRootHom v
  let M (s : F) : Mat ι := (ρ (β (spTransvection v s))).val
  let T := (M 1).trace
  let d := (Fintype.card ι:ℂ)
  have hM0 : M 0=1 := by
    have hp : spTransvection v 0=1 := c.map_one
    simp [M,hp]
  have hTrace (s : F) : σ.character (spTransvection v s) = (M s).trace := by
    change LinearMap.trace ℂ (ι → ℂ) (Matrix.toLin' (M s)) = _
    rw [Matrix.trace_toLin'_eq]
  have hT (s : F) (hs : s ≠ 0) : (M s).trace=T := by
    obtain ⟨g,hg⟩ := even_root_conj_one hv hs
    rw [←hTrace,←hg,σ.char_conj,hTrace]
  have hTd : T ≠ d := by
    have hp : (σ (spTransvection v 1))^2=1 := by rw [←map_pow,longRoot_pow_prime,map_one]
    have hn : σ (spTransvection v 1) ≠ 1 := by
      intro h
      apply even_transvection_ne_one hv
      apply hβ
      apply hρ
      apply Subtype.ext
      apply Matrix.toLin'.injective
      rw [β.map_one,ρ.map_one]
      change Matrix.toLin' (M 1)=Matrix.toLin' 1
      rw [Matrix.toLin'_one]
      change Matrix.toLin' (M 1)=(1 : Module.End ℂ (ι → ℂ)) at h
      simpa only [Module.End.one_eq_id] using h
    have hntrace := even_involution_trace_ne_degree _ hp hn
    change σ.character (spTransvection v 1) ≠ (Fintype.card ι:ℂ) at hntrace
    rw [hTrace] at hntrace
    exact hntrace
  have hprod (s t : F) : M s*M t=M (s+t) := by
    change ((matrixUnitHom ρ) (β (c (Multiplicative.ofAdd s))):Mat ι) *
      ((matrixUnitHom ρ) (β (c (Multiplicative.ofAdd t))):Mat ι) = _
    rw [←Units.val_mul,←map_mul,←map_mul,←map_mul]
    rfl
  have hPair (s t : F) : Matrix.trace (M s*M t)=if s=t then d else T := by
    rw [hprod]
    by_cases he : s=t
    · rw [he,show t+t=0 by rw [←two_mul,CharTwo.two_eq_zero,zero_mul],hM0,
        Matrix.trace_one,if_pos rfl]
    · have hn : s+t ≠ 0 := by
        intro he'
        exact he ((eq_neg_of_add_eq_zero_left he').trans (CharTwo.neg_eq _))
      rw [if_neg he,hT _ hn]
  have hsum : ∑ t : F, η t=0 := MulChar.sum_eq_zero_of_ne_one hη
  have htrace : Matrix.trace (primitiveWeightedRoot η ρ β v)=0 := by
    change Matrix.trace (∑ t : F, η t • M t)=0
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul,smul_eq_mul]
    have ht (s : F) : η s*(M s).trace=η s*T := by
      by_cases h : s=0
      · subst s
        rw [η.map_zero,zero_mul,zero_mul]
      · rw [hT s h]
    simp_rw [ht,←Finset.sum_mul,hsum,zero_mul]
  refine ⟨htrace,fun hzero => ?_⟩
  have hPairTrace := weighted_root_trace_pair M d T hPair η
    (fun t : F => (η⁻¹ : MulChar F ℂ) t)
  have hr : (∑ t : F, η t*(η⁻¹ : MulChar F ℂ) t)=((Fintype.card F-1:ℕ):ℂ) := by
    calc
      _ = ∑ t : F, ((1 : MulChar F ℂ) t) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [← MulChar.mul_apply,mul_inv_cancel]
      _ = _ := by
        rw [MulChar.sum_one_eq_card_units,Fintype.card_units]
  change (∑ t : F, η t • M t)=0 at hzero
  rw [hzero,zero_mul,Matrix.trace_zero,hsum,mul_zero,zero_mul,add_zero,hr] at hPairTrace
  have hcard : (1 : ℕ) < Fintype.card F := by
    exact Fintype.one_lt_card
  have hq : ((Fintype.card F-1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hTd)) hq) hPairTrace.symm

/-- In even characteristic all root weights are fixed by the actual
bilinear-form adjoint. -/
theorem even_root_weight_formAdjoint_fixed
    (η : MulChar F ℂ)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G)
    (u : MatUnit ι) (hB : ∀ g, (ρ g).val*(u:Mat ι)*(ρ g).val.transpose=(u:Mat ι))
    (v : LongRootSpace a F) :
    formAdjoint u (primitiveWeightedRoot η ρ β v)=primitiveWeightedRoot η ρ β v := by
  let z := matrixUnitHom ρ
  have he (t : F) : formAdjoint u (ρ (β (spTransvection v t))).val =
      (ρ (β (spTransvection v t))).val := by
    change formAdjoint u (z (β (spTransvection v t)):Mat ι) =
      (z (β (spTransvection v t)):Mat ι)
    rw [formAdjoint_representation z u hB,←map_inv β,spTransvection_inv,CharTwo.neg_eq]
  change formAdjoint u (∑ t : F, η t • (ρ (β (spTransvection v t))).val) = _
  simp only [map_sum,map_smul,he]
  rfl

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
