import AdditiveDichotomyRebuild.NativeEvenSiegelQuadraticWeight
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenWeightedParameters
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRootBound
import CFSG.FeitThompson.Representations.AbelianGroupIrreducibleCharacters
import CFSG.FeitThompson.Representations.TensorAndDualCharacters
import CFSG.FeitThompson.Representations.AbelianNormalLayerDegreeBound

/-! In rank at least three, every actual complex representation has
a nonzero fixed vector on each even-field long-root subgroup. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open CFSG.ClassicalInvolution.Models.SymplecticPairs (gram)
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {a : ℕ}

/-- The parameter of a root on a vector from the standard isotropic
half is the associated symmetric rank-one matrix. -/
theorem siegelModelParameter_rank_one_eq_root (v : Fin a → F) (t : F) :
    siegelModelParameter a F (Multiplicative.ofAdd (t • siegelRankOne v)) =
      spTransvection (Sum.elim v 0) t := by
  apply spLin_injective
  apply Units.ext
  apply LinearMap.ext
  intro y
  change spEnd (siegelModelParameter a F (Multiplicative.ofAdd (t • siegelRankOne v))) y =
    spEnd (spTransvection (Sum.elim v 0) t) y
  let x : Fin a ⊕ Fin a → F := Sum.elim v 0
  have hform : spForm a F y x=v ⬝ᵥ (y ∘ Sum.inr) := by
    rw [spForm_apply,show x=Sum.elim v 0 from rfl,gram,Matrix.fromBlocks_mulVec]
    simp [dotProduct,Fintype.sum_sum_type,Function.comp_def,CharTwo.neg_eq,Matrix.neg_mulVec,mul_comm]
  rw [spEnd_apply,spEnd_spTransvection]
  change (Matrix.fromBlocks 1 (t • Matrix.vecMulVec v v) 0 1) *ᵥ y =
    y+(t*spForm a F y x) • x
  rw [Matrix.fromBlocks_mulVec,Matrix.one_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec,Matrix.zero_mulVec,zero_add,hform]
  ext i
  cases i <;> simp [x,Function.comp_def,Pi.smul_apply,smul_eq_mul,mul_assoc]

/-- Every nontrivial vector space carrying an actual complex
representation of the symplectic group of rank at least three has a
nonzero vector fixed by a literal root subgroup. -/
theorem exists_fixed_even_long_root_of_siegel_weight
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ha : 3 ≤ a) (σ : Representation ℂ (StatedSp a F) V) :
    ∃ w : LongRootSpace a F, w ≠ 0 ∧
      ∃ y : V, y ≠ 0 ∧ ∀ t : F, σ (spTransvection w t) y=y := by
  classical
  let C := Multiplicative (siegelSymmetricSubmodule a F)
  let τ : Representation ℂ C V := σ.comp (siegelModelParameter a F)
  obtain ⟨S,hS⟩ := CFSG.FeitThompson.exists_isIrreducible_subrepresentation τ
  let : S.toRepresentation.IsIrreducible := hS
  have hDim : finrank ℂ S.toSubmodule=1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative S.toRepresentation
  obtain ⟨χ,hχ⟩ := CFSG.FeitThompson.Representation.exists_monoidHom_units_of_finrank_eq_one S.toRepresentation hDim
  obtain ⟨y,hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0<finrank ℂ S.toSubmodule)
  obtain ⟨l,hl⟩ := exists_linear_parameter_of_additive_weight
    (F := F) (V := siegelSymmetricSubmodule a F) χ
  let Q := siegelWeightQuadratic l
  have hrank : 3 ≤ finrank F (Fin a → F) := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact ha
  obtain ⟨w,hw,hQ⟩ := finite_char_two_quadratic_exists_nonzero_zero Q hrank
  have hRoot : (Sum.elim w 0 : LongRootSpace a F) ≠ 0 := by
    intro he
    apply hw
    funext j
    exact congrFun he (Sum.inl j)
  refine ⟨Sum.elim w 0,hRoot,y.val,fun h => hy (Subtype.ext h),?_⟩
  intro t
  have h := congrArg Subtype.val (hχ (Multiplicative.ofAdd (t • siegelRankOne w)) y)
  change σ (siegelModelParameter a F (Multiplicative.ofAdd (t • siegelRankOne w))) y.val =
    (χ (Multiplicative.ofAdd (t • siegelRankOne w)):ℂ) • y.val at h
  change l (siegelRankOne w)=0 at hQ
  rw [siegelModelParameter_rank_one_eq_root,hl,hQ,zero_mul,AddChar.map_zero_eq_one,one_smul] at h
  exact h

/-- Transitivity on nonzero natural vectors transports a common fixed
vector to each actual long-root subgroup. -/
theorem exists_fixed_vector_at_each_even_long_root
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ha : 3 ≤ a) (σ : Representation ℂ (StatedSp a F) V)
    {w : LongRootSpace a F} (hw : w ≠ 0) :
    ∃ y : V, y ≠ 0 ∧ ∀ t : F, σ (spTransvection w t) y=y := by
  obtain ⟨u,hu,y,hy,hform⟩ := exists_fixed_even_long_root_of_siegel_weight ha σ
  obtain ⟨g,hg⟩ := exists_spEnd_eq hu hw
  refine ⟨σ g y,?_,?_⟩
  · intro h
    apply hy
    have h' := congrArg (σ g⁻¹) h
    change (σ g⁻¹*σ g) y=σ g⁻¹ 0 at h'
    rwa [←map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at h'
  · intro t
    have h : g * spTransvection u t * g⁻¹ = spTransvection w t := by
      rw [CFSG.RankThree.PartOne.CTP.spTransvection_conj,hg]
    rw [←h,map_mul,map_mul]
    change σ g (σ (spTransvection u t) (σ g⁻¹ (σ g y))) = σ g y
    have hcancel : σ g⁻¹ (σ g y)=y := by
      change (σ g⁻¹*σ g) y=_
      rw [←map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
    rw [hcancel,hform]

/-- Every root average over an even-field symplectic group of rank at
least three is nonscalar in a faithful action, at every complex degree. -/
theorem even_psp_rootAverage_not_scalar_all_degrees
    {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ha : 3 ≤ a) (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (β : StatedSp a F →* G) (hβ : Function.Injective β)
    {w : LongRootSpace a F} (hw : w ≠ 0) :
    ∀ z : ℂ, rootAverage ρ β w ≠ z • (1 : Mat ι) := by
  classical
  let σ : Representation ℂ (StatedSp a F) (ι → ℂ) :=
    MultiplicityBellForms.representation (ρ.comp β)
  let C := Multiplicative F
  let η : Representation ℂ C (ι → ℂ) := σ.comp (longRootHom w)
  letI : Invertible (Fintype.card C:ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hAvg : Matrix.toLin' (rootAverage ρ β w) = η.averageMap := by
    unfold rootAverage
    rw [map_smul,map_sum]
    rw [show Fintype.card F = Fintype.card C from (Fintype.card_multiplicative F).symm]
    change (Fintype.card C:ℂ)⁻¹ • (∑ t : F, η (Multiplicative.ofAdd t))=η.averageMap
    have hSum : (∑ t : F, η (Multiplicative.ofAdd t)) = ∑ c : C, η c :=
      (Multiplicative.ofAdd : F ≃ C).bijective.sum_comp _
    rw [hSum]
    simp only [Representation.averageMap,GroupAlgebra.average,map_smul,map_sum,
      Representation.asAlgebraHom_of,invOf_eq_inv]
  obtain ⟨x,hx0,hx⟩ := exists_fixed_vector_at_each_even_long_root (F:=F) ha σ hw
  have hfix : x ∈ η.invariants := by
    intro t
    exact hx t.toAdd
  intro z hz
  have hη : η.averageMap=z • (1:Module.End ℂ (ι → ℂ)) := by
    rw [←hAvg,hz,map_smul,Matrix.toLin'_one,Module.End.one_eq_id]
  have hhit := η.averageMap_id x hfix
  rw [hη] at hhit
  have hz1 : z=1 := smul_left_injective ℂ hx0 (by simpa using hhit)
  have htop : η.invariants=⊤ := by
    exact top_unique fun y _ => by
      have h := η.averageMap_invariant y
      rwa [hη,hz1,one_smul,Module.End.one_apply] at h
  have he : η (Multiplicative.ofAdd (1:F))=1 := by
    apply LinearMap.ext
    intro y
    have hy : y ∈ η.invariants := htop.symm ▸ Submodule.mem_top
    exact hy _
  have hRoot : spTransvection w 1=1 := by
    apply hβ
    apply hρ
    apply Subtype.ext
    apply Matrix.toLin'.injective
    rw [β.map_one,ρ.map_one,Matrix.UnitaryGroup.one_val,Matrix.toLin'_one,
      ←Module.End.one_eq_id]
    exact he
  obtain ⟨v,hv⟩ : ∃ v, spForm a F v w ≠ 0 := by
    by_contra! h
    exact hw (spForm_nondegenerate.2 _ h)
  have h := congrArg (fun s : StatedSp a F => spEnd s v) hRoot
  rw [spEnd_spTransvection,spEnd_one,Module.End.one_apply,one_mul,add_eq_left] at h
  exact hw ((smul_eq_zero.mp h).resolve_left hv)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
