import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenCover
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpCenterWeights
import CFSG.FeitThompson.Representations.IrreducibleDegreeDividesOrder
import CFSG.FeitThompson.Representations.TensorAndDualCharacters
import CFSG.ClassicalGroups.Alternating.PointRadical
import Mathlib.GroupTheory.NoncommCoprod

/-! In characteristic two, a two-dimensional isotropic plane transverse
to the root axis produces a 2-group whose commutator contains the entire
long-root subgroup. This forces a long-root invariant at every odd
complex degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.ClassicalGroups.Alternating CFSG.LocalAnalysis.ComponentInitial
open CFSG.FeitThompson
open LinearMap (BilinForm GeneralLinearGroup)
open Representation Module
open scoped commutatorElement BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- An odd-dimensional complex representation of a 2-group has a
one-dimensional summand. Its derived subgroup fixes that summand. -/
theorem odd_degree_fixed_by_two_group_commutator {P V : Type*}
    [Group P] [Finite P] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hP : IsPGroup 2 P) (ρ : Representation ℂ P V) (hOdd : Odd (finrank ℂ V)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ commutator P, ρ g v = v := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hP
  obtain ⟨m,S,hbij,hi⟩ := exists_bijective_coeLinearMap_isIrreducible
    (Nat.cast_ne_zero.mpr (Nat.card_pos (α := P)).ne') ρ
  have hsum : (∑ i : Fin m, finrank ℂ (S i).toSubmodule) = finrank ℂ V := by
    have h := (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun i => (S i).toSubmodule) hbij).finrank_eq
    rwa [Module.finrank_directSum] at h
  have hone : ∃ i : Fin m, finrank ℂ (S i).toSubmodule = 1 := by
    by_contra! h
    apply (Nat.not_even_iff_odd.mpr hOdd)
    rw [← hsum]
    apply even_iff_two_dvd.mpr
    refine Finset.dvd_sum fun i _ => ?_
    let : (S i).toRepresentation.IsIrreducible := hi i
    have hd := CFSG.FeitThompson.Representation.finrank_dvd_card (S i).toRepresentation
    rw [hk] at hd
    obtain ⟨j,-,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hj0 : j ≠ 0 := fun he => h i (by simpa only [he,pow_zero] using hj)
    exact hj.symm ▸ dvd_pow_self 2 hj0
  obtain ⟨i,hi1⟩ := hone
  obtain ⟨χ,hχ⟩ := Representation.exists_monoidHom_units_of_finrank_eq_one
    (S i).toRepresentation hi1
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (by omega : 0 < finrank ℂ (S i).toSubmodule)
  refine ⟨v.val,fun hz => hv (Subtype.ext hz),?_⟩
  intro g hg
  have hgχ : χ g = 1 := MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker χ hg)
  have h := hχ g v
  rw [hgχ,Units.val_one,one_smul] at h
  exact congrArg Subtype.val h

section Geometry

variable {F V : Type*} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
variable {B : BilinForm F V} (hB : B.IsAlt) {e u v x y : V}

include F in
private theorem char_two_vec_add_self (z : V) : z + z = 0 := by
  rw [← two_smul F z,CharTwo.two_eq_zero,zero_smul]

private theorem siegel_square_one (hx : B e x = 0) (c : F) :
    siegel B hB e x c ^ 2 = 1 := by
  rw [pow_two,siegel_mul hB hx hx,char_two_vec_add_self (F := F),hB.self_eq_zero,add_zero,
    ←two_mul,CharTwo.two_eq_zero,zero_mul,siegel_zero]

private theorem even_root_siegel_commutator
    (heu : B e u = 0) (hex : B e x = 0) (hxu : B x u = 1) (t : F) :
    ⁅symplecticTransvection B hB u t,siegel B hB e x 0⁆ =
      siegel B hB e (t • u) t := by
  let U := symplecticTransvection B hB u t
  have hU := symplecticTransvection_mem_bilinIsometryGroup hB u t
  have hUe : (U : V →ₗ[F] V) e = e := by
    rw [show (U : V →ₗ[F] V) e = _ from symplecticTransvection_apply hB u t e,
      heu,mul_zero,zero_smul,add_zero]
  have hUx : (U : V →ₗ[F] V) x = x+t • u := by
    rw [show (U : V →ₗ[F] V) x = _ from symplecticTransvection_apply hB u t x,
      hxu,mul_one]
  have hx' : B e (x + t • u) = 0 := by simp [map_add,map_smul,hex,heu]
  have hi : (siegel B hB e x 0)⁻¹ = siegel B hB e x 0 :=
    inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using siegel_square_one hB hex 0)
  have hs : (x+t • u)+x = t • u := by
    rw [add_right_comm,char_two_vec_add_self (F := F),zero_add]
  have hbx : B x (x+t • u)=t := by
    simp [map_add,map_smul,hB.self_eq_zero,hxu,smul_eq_mul]
  rw [commutatorElement_def,show U * siegel B hB e x 0 * U⁻¹ = _ from
    siegel_conj hB hU e x 0,hUe,hUx,hi,siegel_mul hB hx' hex,hs,
    zero_add,zero_add,hbx]

/-- A long root at the axis is a product of three actual commutators.
The moving lines are in a common two-dimensional isotropic plane, and
the dual vectors select its two distinct coordinates. -/
theorem even_long_root_three_commutators
    (heu : B e u = 0) (hev : B e v = 0)
    (hex : B e x = 0) (hey : B e y = 0)
    (huv : B u v = 0) (hxu : B x u = 1) (hxv : B x v = 0)
    (hyv : B y v = 1) (t : F) :
    symplecticTransvection B hB e t =
      ⁅symplecticTransvection B hB u t,siegel B hB e x 0⁆ *
      ⁅symplecticTransvection B hB v t,siegel B hB e y 0⁆ *
      ⁅symplecticTransvection B hB (u+v) t,siegel B hB e x 0⁆ := by
  have heu' : B e (u+v) = 0 := by rw [map_add,heu,hev,add_zero]
  have hxu' : B x (u+v) = 1 := by rw [map_add,hxu,hxv,add_zero]
  have htu : B e (t • u) = 0 := by simp [map_smul,heu]
  have htv : B e (t • v) = 0 := by simp [map_smul,hev]
  have htuv : B e (t • (u+v)) = 0 := by rw [map_smul,heu',smul_zero]
  have hvt : B (t • v) (t • u) = 0 := by
    have hvu : B v u = 0 := by rw [← hB.neg_eq u v,huv,neg_zero]
    simp [map_smul,LinearMap.smul_apply,hvu]
  have htx : t+t=0 := by rw [← two_mul,CharTwo.two_eq_zero,zero_mul]
  rw [even_root_siegel_commutator hB heu hex hxu,
    even_root_siegel_commutator hB hev hey hyv,
    even_root_siegel_commutator hB heu' hex hxu',
    siegel_mul hB htu htv,hvt,add_zero,htx,←smul_add,
    siegel_mul hB htuv htuv,hB.self_eq_zero,zero_add,add_zero,char_two_vec_add_self (F := F)]
  apply Units.ext
  apply LinearMap.ext
  intro z
  rw [siegel_apply hB (map_zero (B e)),symplecticTransvection_apply]
  simp

private def represented_transvection_param (z : V) :
    Multiplicative F →* GeneralLinearGroup F V where
  toFun t := symplecticTransvection B hB z t.toAdd
  map_one' := symplecticTransvection_zero hB z
  map_mul' a b := (symplecticTransvection_mul hB z a.toAdd b.toAdd).symm

private theorem transvections_commute_of_alternating_zero
    {u v : V} (huv : B u v = 0) (t s : F) :
    Commute (symplecticTransvection B hB u t) (symplecticTransvection B hB v s) := by
  have hvu : B v u = 0 := by rw [← hB.neg_eq u v,huv,neg_zero]
  have hfix : (symplecticTransvection B hB u t : V →ₗ[F] V) v = v := by
    rw [symplecticTransvection_apply,hvu,mul_zero,zero_smul,add_zero]
  have hg := mem_bilinIsometryGroup.mp (symplecticTransvection_mem_bilinIsometryGroup hB u t)
  have ht := SteinbergBQ.symplecticTransvection_conj hB hg v s
  rw [hfix] at ht
  exact (mul_inv_eq_iff_eq_mul.mp ht)

private theorem char_two_scalar_pow_two (t : Multiplicative F) : t^2=1 := by
  change 2 • t.toAdd = (0:F)
  rw [← Nat.cast_smul_eq_nsmul F,CharP.cast_eq_zero F 2,zero_smul]

/-- The three commuting root groups and the natural point radical form
a genuine 2-group of symplectic isometries. Every root element at the
axis belongs to its derived subgroup. -/
theorem even_long_root_in_derived_two_group
    (heu : B e u = 0) (hev : B e v = 0)
    (hex : B e x = 0) (hey : B e y = 0)
    (huv : B u v = 0) (hxu : B x u = 1) (hxv : B x v = 0) (hyv : B y v = 1) :
    ∃ P : Subgroup (GeneralLinearGroup F V), IsPGroup 2 P ∧ P ≤ bilinIsometryGroup B ∧
      ∀ t : F, ∃ z : commutator P, (z.val : GeneralLinearGroup F V) =
        symplecticTransvection B hB e t := by
  let R := pointRadical B hB e
  have hR : IsPGroup 2 R := by
    intro g
    obtain ⟨w,c,hw,hg⟩ := mem_pointRadical.mp g.property
    refine ⟨1,Subtype.ext ?_⟩
    change g.val ^ (2^1) = 1
    rw [pow_one,← hg,siegel_square_one hB hw]
  let u' := represented_transvection_param hB u
  let v' := represented_transvection_param hB v
  let w' := represented_transvection_param hB (u+v)
  have hU (s t : Multiplicative F) : Commute (u' s) (v' t) :=
    transvections_commute_of_alternating_zero hB huv s.toAdd t.toAdd
  have hUW (s t : Multiplicative F) : Commute (u' s) (w' t) :=
    transvections_commute_of_alternating_zero hB (by rw [map_add,hB.self_eq_zero,huv,add_zero])
      s.toAdd t.toAdd
  have hVW (s t : Multiplicative F) : Commute (v' s) (w' t) :=
    transvections_commute_of_alternating_zero hB
      (by rw [map_add,hB.self_eq_zero,← hB.neg_eq u v,huv,neg_zero,add_zero]) s.toAdd t.toAdd
  let b := (u'.noncommCoprod v' hU).noncommCoprod w'
    (fun p t => (hUW p.1 t).mul_left (hVW p.2 t))
  let T := b.range
  have hT : IsPGroup 2 T := by
    apply IsPGroup.of_surjective _ b.rangeRestrict b.rangeRestrict_surjective
    intro z
    refine ⟨1,?_⟩
    rw [pow_one]
    exact Prod.ext (Prod.ext (char_two_scalar_pow_two z.1.1) (char_two_scalar_pow_two z.1.2))
      (char_two_scalar_pow_two z.2)
  have hI : T ≤ bilinIsometryGroup B := by
    rintro _ ⟨⟨⟨i,j⟩,k⟩,rfl⟩
    change
      symplecticTransvection B hB u i.toAdd * symplecticTransvection B hB v j.toAdd *
        symplecticTransvection B hB (u+v) k.toAdd ∈ bilinIsometryGroup B
    exact mul_mem (mul_mem (symplecticTransvection_mem_bilinIsometryGroup hB _ _)
      (symplecticTransvection_mem_bilinIsometryGroup hB _ _))
      (symplecticTransvection_mem_bilinIsometryGroup hB _ _)
  have hfix (g : GeneralLinearGroup F V) (hg : g ∈ T) : (g : V →ₗ[F] V) e = e := by
    obtain ⟨⟨⟨i,j⟩,k⟩,rfl⟩ := hg
    have hew : B e (u+v) = 0 := by rw [map_add,heu,hev,add_zero]
    change ((symplecticTransvection B hB u i.toAdd * symplecticTransvection B hB v j.toAdd *
      symplecticTransvection B hB (u+v) k.toAdd : GeneralLinearGroup F V) : V →ₗ[F] V) e = e
    simp only [Units.val_mul,Module.End.mul_apply,symplecticTransvection_apply,hew,hev,heu,
      mul_zero,zero_smul,add_zero]
  have hTR : T ≤ Subgroup.normalizer R := by
    apply Subgroup.le_normalizer_iff.mpr
    intro g hg r hr
    simpa only [hfix g hg] using conj_mem_pointRadical hB (hI hg) hr
  let P := T ⊔ R
  have hP : IsPGroup 2 P := hT.to_sup_of_normal_right' hR hTR
  have hPI : P ≤ bilinIsometryGroup B :=
    sup_le hI (pointRadical_le_bilinIsometryGroup hB e)
  refine ⟨P,hP,hPI,?_⟩
  intro t
  have hmU : u' (Multiplicative.ofAdd t) ∈ T := by
    refine ⟨((Multiplicative.ofAdd t,1),1),?_⟩
    change (u' (Multiplicative.ofAdd t) * v' 1) * w' 1 = _
    rw [map_one,map_one,mul_one,mul_one]
  have hmV : v' (Multiplicative.ofAdd t) ∈ T := by
    refine ⟨((1,Multiplicative.ofAdd t),1),?_⟩
    change (u' 1 * v' (Multiplicative.ofAdd t)) * w' 1 = _
    rw [map_one,map_one,one_mul,mul_one]
  have hmW : w' (Multiplicative.ofAdd t) ∈ T := by
    refine ⟨((1,1),Multiplicative.ofAdd t),?_⟩
    change (u' 1 * v' 1) * w' (Multiplicative.ofAdd t) = _
    rw [map_one,map_one,one_mul,one_mul]
  have hTP : T ≤ P := le_sup_left
  have hRP : R ≤ P := le_sup_right
  let a : P := ⟨u' (Multiplicative.ofAdd t),hTP hmU⟩
  let b : P := ⟨v' (Multiplicative.ofAdd t),hTP hmV⟩
  let c : P := ⟨w' (Multiplicative.ofAdd t),hTP hmW⟩
  let d : P := ⟨siegel B hB e x 0,hRP (siegel_mem_pointRadical hB hex 0)⟩
  let k : P := ⟨siegel B hB e y 0,hRP (siegel_mem_pointRadical hB hey 0)⟩
  have hcom (s t : P) : ⁅s,t⁆ ∈ commutator P := by
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top s) (Subgroup.mem_top t)
  refine ⟨⟨⁅a,d⁆*⁅b,k⁆*⁅c,d⁆,mul_mem (mul_mem (hcom a d) (hcom b k)) (hcom c d)⟩,?_⟩
  exact (even_long_root_three_commutators hB heu hev hex hey huv hxu hxv hyv t).symm

end Geometry

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
