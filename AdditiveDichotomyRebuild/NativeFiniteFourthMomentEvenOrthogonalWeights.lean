import AdditiveDichotomyRebuild.NativeCoprimeCentralRootLift
import CFSG.ClassicalGroups.Orthogonal.RootGroupExt
import CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.Complex

namespace CFSG.ClassicalGroups.Orthogonal

open QuadraticMap Module

/-- The same two-coordinate rank calculation as in `MinusPlaneFrames`,
using the polar evaluations already available in `RootGroupExt`. -/
theorem HypPair.finrank_perp_add_two_of_polar {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (P : HypPair Q) :
    finrank K P.perp + 2 = finrank K V := by
  let F : V →ₗ[K] K × K := (polarBilin Q P.e).prod (polarBilin Q P.f)
  have hker : LinearMap.ker F = P.perp := LinearMap.ker_prod _ _
  have hrange : LinearMap.range F = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨s,t⟩
    refine ⟨s • P.f + t • P.e,Prod.ext ?_ ?_⟩
    · show polar Q P.e (s • P.f+t • P.e)=s
      rw [polar_add_right,polar_smul_right_eq,polar_smul_right_eq,P.polar_ef,P.polar_ee]
      ring
    · show polar Q P.f (s • P.f+t • P.e)=t
      rw [polar_add_right,polar_smul_right_eq,polar_smul_right_eq,P.polar_ff,P.polar_fe]
      ring
  have h := LinearMap.finrank_range_add_finrank_ker F
  rw [hker,hrange,finrank_top,Module.finrank_prod,Module.finrank_self] at h
  omega

end CFSG.ClassicalGroups.Orthogonal

/-! A point-radical weight in a faithful complex representation has
an orbit indexed by a full patch of a nonzero quadratic level. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalWeights

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
open NativeCoprimeCentralRootLift

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K V : Type} [Field K] [Finite K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def polarCharacter (Q : QuadraticForm K V) (v : V) : AddChar V ℂ :=
  (AddChar.FiniteField.primitiveChar_to_Complex K).compAddMonoidHom
    (polarBilin Q v).toAddMonoidHom

theorem polarCharacter_injective {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate) :
    Function.Injective (polarCharacter Q) := by
  intro x y h
  apply sub_eq_zero.mp
  apply hQ.1
  intro z
  have hshift :
      (AddChar.FiniteField.primitiveChar_to_Complex K).mulShift (polar Q x z) =
        (AddChar.FiniteField.primitiveChar_to_Complex K).mulShift (polar Q y z) := by
    ext c
    have he := DFunLike.congr_fun h (c • z)
    change AddChar.FiniteField.primitiveChar_to_Complex K (polar Q x (c • z)) =
      AddChar.FiniteField.primitiveChar_to_Complex K (polar Q y (c • z)) at he
    rw [polar_smul_right_eq, polar_smul_right_eq] at he
    change AddChar.FiniteField.primitiveChar_to_Complex K (polar Q x z * c) =
      AddChar.FiniteField.primitiveChar_to_Complex K (polar Q y z * c)
    simpa only [mul_comm] using he
  have hp := AddChar.to_mulShift_inj_of_isPrimitive
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K) hshift
  change polar Q (x-y) z = 0
  rw [polar_sub_left,hp,sub_self]

theorem exists_polarCharacter {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate)
    (χ : AddChar V ℂ) (hχ : χ ≠ 1) : ∃ v : V, v ≠ 0 ∧ polarCharacter Q v = χ := by
  letI : Finite V := Module.finite_of_finite K
  letI : Fintype V := Fintype.ofFinite V
  let e : V ≃ AddChar V ℂ := Fintype.equivOfCardEq (AddChar.card_eq (α := V)).symm
  obtain ⟨v,rfl⟩ := (polarCharacter_injective hQ).surjective_of_finite e χ
  refine ⟨v,?_ ,rfl⟩
  rintro rfl
  apply hχ
  ext z
  change AddChar.FiniteField.primitiveChar_to_Complex K (polar Q 0 z) = 1
  rw [polar_zero_left,AddChar.map_zero_eq_one]

theorem nontrivial_weight {E M W : Type} [Group E] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup W] [Finite W] (hsq : ∀ x : W, x + x = 0)
    (U : Multiplicative W →* E) (σ : E →* Module.End ℂ M)
    (x : W) (hx : σ (U (Multiplicative.ofAdd x)) ≠ 1) :
    ∃ χ : AddChar W ℂ, χ ≠ 1 ∧ ∃ v : M, v ≠ 0 ∧
      ∀ z : W, σ (U (Multiplicative.ofAdd z)) v = χ z • v := by
  classical
  let A : W → Module.End ℂ M := fun z => σ (U (Multiplicative.ofAdd z))
  have hAdd (a b : W) : A (a+b) = A a*A b := (σ.comp U).map_mul _ _
  have hZero : A 0 = 1 := (σ.comp U).map_one
  have hSquare (a : W) : A a*A a = 1 := by rw [← hAdd,hsq,hZero]
  have hComm (a b : W) : Commute (A a) (A b) := by
    show A a*A b = A b*A a
    rw [← hAdd,← hAdd,add_comm]
  have hfix (a : W) (v : M) : A a (A a v) = v := by
    rw [← Module.End.mul_apply,hSquare,Module.End.one_apply]
  let X := LinearMap.ker (A x + 1)
  have hInv (a : W) (v : M) (hv : v ∈ X) : A a v ∈ X := by
    change (A x + 1) v = 0 at hv
    change (A x + 1) (A a v) = 0
    calc
      (A x + 1) (A a v) = A a ((A x + 1) v) := by
        simp only [LinearMap.add_apply,Module.End.one_apply,map_add]
        rw [← Module.End.mul_apply,(hComm x a).eq,Module.End.mul_apply]
      _ = 0 := by rw [hv,map_zero]
  obtain ⟨u,hu⟩ : ∃ u : M, A x u ≠ u := by
    by_contra! h
    exact hx (LinearMap.ext h)
  have hz : u - A x u ∈ X := by
    change (A x + 1) (u - A x u) = 0
    simp only [LinearMap.add_apply,Module.End.one_apply,map_sub,hfix]
    abel
  letI : Fintype W := Fintype.ofFinite W
  obtain ⟨v,hvX,hv₀,c,hc⟩ := exists_common_eigenvector A hComm hSquare X hInv hz
    (sub_ne_zero.mpr hu.symm) Finset.univ
  have hv (a : W) : A a v = c a • v := hc a (Finset.mem_univ _)
  have h1 : c 0 = 1 := by
    apply smul_left_injective ℂ hv₀
    change c 0 • v = (1 : ℂ) • v
    rw [← hv,hZero,one_smul,Module.End.one_apply]
  have hmul (a b : W) : c (a+b) = c a*c b := by
    apply smul_left_injective ℂ hv₀
    change c (a+b) • v = (c a*c b) • v
    rw [← hv,hAdd,Module.End.mul_apply,hv,map_smul,hv,smul_smul,mul_comm]
  let χ : AddChar W ℂ := ⟨c,h1,hmul⟩
  refine ⟨χ,?_,v,hv₀,hv⟩
  intro h
  have hc₁ : c x = 1 := DFunLike.congr_fun h x
  change A x v + v = 0 at hvX
  rw [hv,hc₁,one_smul,← two_smul ℂ v] at hvX
  exact ((smul_eq_zero.mp hvX).resolve_left (by norm_num)) |> hv₀

def pointRoot {Q : QuadraticForm K V} (P : HypPair Q) :
    Multiplicative P.perp →* Gom Q where
  toFun w := Eom Q P.e (w.toAdd : V)
  map_one' := Subtype.ext (eichler_zero_right Q P.e)
  map_mul' x y := by
    apply Subtype.ext
    exact (eichler_mul (HypPair.mem_perp.mp x.toAdd.property).1
      (HypPair.mem_perp.mp y.toAdd.property).1).symm

theorem pointRoot_injective {Q : QuadraticForm K V}
    (hQ : (polarBilin Q).Nondegenerate) (P : HypPair Q) :
    Function.Injective (pointRoot P) := by
  intro x y h
  obtain ⟨c,hc⟩ := (eichler_eq_eichler_iff hQ P.Q_e P.e_ne_zero
    (HypPair.mem_perp.mp x.toAdd.property).1 (HypPair.mem_perp.mp y.toAdd.property).1).mp
      (congrArg Subtype.val h)
  have hx := (HypPair.mem_perp.mp x.toAdd.property).2
  have hy := (HypPair.mem_perp.mp y.toAdd.property).2
  have hc₀ := congrArg (polar Q P.f) hc
  rw [polar_add_right,polar_smul_right_eq,P.polar_fe,hx,hy,mul_one,zero_add] at hc₀
  rw [← hc₀,zero_smul,add_zero] at hc
  exact congrArg Multiplicative.ofAdd (Subtype.ext hc.symm)

def levelPatch (Q : QuadraticForm K V) (P : HypPair Q) (r : K)
    (z : Kˣ × P.perp) : V :=
  (z.1 : K) • P.e + ((z.1 : K)⁻¹*(r-Q z.2)) • P.f + z.2

theorem polar_levelPatch (Q : QuadraticForm K V) (P : HypPair Q) (r : K)
    (z : Kˣ × P.perp) : polar Q P.f (levelPatch Q P r z) = (z.1 : K) := by
  unfold levelPatch
  rw [polar_add_right,polar_add_right,polar_smul_right_eq,polar_smul_right_eq,P.polar_fe,
    P.polar_ff,(HypPair.mem_perp.mp z.2.property).2]
  ring

theorem levelPatch_value (Q : QuadraticForm K V) (P : HypPair Q) (r : K)
    (z : Kˣ × P.perp) : Q (levelPatch Q P r z) = r := by
  unfold levelPatch
  rw [QuadraticMap.map_add Q,QuadraticMap.map_add Q,QuadraticMap.map_smul,QuadraticMap.map_smul,
    P.Q_e,P.Q_f,polar_smul_left_eq,polar_smul_right_eq,P.polar_ef,polar_add_left,
    polar_smul_left_eq,polar_smul_left_eq,(HypPair.mem_perp.mp z.2.property).1,
    (HypPair.mem_perp.mp z.2.property).2]
  field_simp [z.1.ne_zero] <;> ring

theorem levelPatch_injective (Q : QuadraticForm K V) (P : HypPair Q) (r : K) :
    Function.Injective (levelPatch Q P r) := by
  rintro ⟨c,x⟩ ⟨d,y⟩ h
  have hd : c = d := Units.ext ((polar_levelPatch Q P r _).symm.trans
    ((congrArg (polar Q P.f) h).trans (polar_levelPatch Q P r _)))
  subst d
  have hlin := congrArg (polar Q P.e) h
  simp only [levelPatch,polar_add_right,polar_smul_right_eq,P.polar_ee,P.polar_ef,
    (HypPair.mem_perp.mp x.property).1,(HypPair.mem_perp.mp y.property).1,mul_one,mul_zero,
    zero_add,add_zero] at hlin
  change (c : K) • P.e + ((c : K)⁻¹ * (r-Q x)) • P.f + (x : V) =
    (c : K) • P.e + ((c : K)⁻¹ * (r-Q y)) • P.f + (y : V) at h
  rw [hlin] at h
  exact Prod.ext rfl (Subtype.ext (add_left_cancel h))

/-- The point radical acts with at least a full nonzero-level patch of
distinct weights in a faithful complex representation of an odd-kernel
central extension of the natural even orthogonal group. -/
theorem degree_ge_even_orthogonal_level_patch
    [CharP K 2]
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate)
    (P : HypPair Q) {L L' : HypPair (Q.restrict P.perp)} (hLL' : L.Orth L')
    {E M : Type} [Group E] [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hodd : Nat.Coprime 2 (Nat.card π.ker))
    (σ : E →* Module.End ℂ M) (hσ : Function.Injective σ) :
    (Nat.card K-1) * Nat.card K^(finrank K V-4) ≤ finrank ℂ M := by
  classical
  let W := P.perp
  let R := Q.restrict W
  letI : Finite W := Module.finite_of_finite K
  have hR : (polarBilin R).Nondegenerate :=
    nondegenerate_polarBilin_restrict (P.polarNondegOn_perp hQ)
  have hAdd (z : W) : z+z = 0 := by
    rw [← two_smul K z,CharTwo.two_eq_zero,zero_smul]
  have hpow (z : Multiplicative W) : z^2 = 1 := by
    apply Multiplicative.toAdd.injective
    change 2 • z.toAdd = 0
    rw [two_nsmul,hAdd]
  let U := liftRootHom hπ hC Nat.prime_two hodd (pointRoot P) hpow
  have hU (z : W) : π (U (Multiplicative.ofAdd z)) = pointRoot P (Multiplicative.ofAdd z) ∧
      U (Multiplicative.ofAdd z)^2 = 1 :=
    liftRootHom_spec hπ hC Nat.prime_two hodd (pointRoot P) hpow (Multiplicative.ofAdd z)
  have hFirst : σ (U (Multiplicative.ofAdd L.e)) ≠ 1 := by
    intro h
    have ht : U (Multiplicative.ofAdd L.e) = 1 := hσ (h.trans σ.map_one.symm)
    have hc := (hU L.e).1
    rw [ht,π.map_one,← (pointRoot P).map_one] at hc
    exact L.e_ne_zero (congrArg Multiplicative.toAdd ((pointRoot_injective hQ P) hc).symm)
  obtain ⟨χ,hχ,v,hv,hEig⟩ := nontrivial_weight hAdd U σ L.e hFirst
  obtain ⟨x,hx,hxχ⟩ := exists_polarCharacter hR χ hχ
  let I := Kˣ × L.perp
  let p : I → W := levelPatch R L (R x)
  have hp₀ (i : I) : p i ≠ 0 := by
    intro h
    have he := polar_levelPatch R L (R x) i
    change polar R L.f (p i) = (i.1 : K) at he
    rw [h,polar_zero_right] at he
    exact i.1.ne_zero he.symm
  have hgExist (i : I) : ∃ g : Gom R, g.app x = p i := by
    obtain ⟨g,hg,he⟩ := exists_mem_elementaryGroup_apply_eq hR hLL' hx (hp₀ i)
      (levelPatch_value R L (R x) i).symm
    exact ⟨⟨g,hg⟩,he⟩
  choose g hg using hgExist
  have hLiftExist (i : I) :
      ∃ t : E, (∀ z : W, (π t).app z = (g i).app z) ∧ (π t).app P.e = P.e := by
    obtain ⟨k,hk,hkW,hkFix⟩ := exists_extend_of_mem_elementaryGroup_restrict (g i).property
    obtain ⟨t,ht⟩ := hπ ⟨k,hk⟩
    refine ⟨t,?_,?_⟩
    · intro z
      rw [ht]
      exact hkW z
    · rw [ht]
      exact hkFix P.e fun z hz => (HypPair.mem_perp.mp hz).1
  choose t ht using hLiftExist
  have hConj (i : I) (z : W) :
      t i * U (Multiplicative.ofAdd z) * (t i)⁻¹ =
        U (Multiplicative.ofAdd ((g i).app z)) := by
    apply unique_pow_lift hC hodd
    · rw [map_mul,map_mul,map_inv,(hU z).1,(hU ((g i).app z)).1]
      apply Subtype.ext
      change (π (t i)).val * eichler Q P.e z * (π (t i)).val⁻¹ =
        eichler Q P.e ((g i).app z : W)
      rw [eichler_conj (elementaryGroup_le_orthogonalGroup Q (π (t i)).property)]
      exact congrArg₂ (eichler Q) (ht i).2 ((ht i).1 z)
    · calc
        (t i * U (Multiplicative.ofAdd z) * (t i)⁻¹)^2 =
            t i * U (Multiplicative.ofAdd z)^2 * (t i)⁻¹ := conj_pow
        _ = 1 := by rw [(hU z).2,mul_one,mul_inv_cancel]
    · exact (hU ((g i).app z)).2
  let A : W → Module.End ℂ M := fun z => σ (U (Multiplicative.ofAdd z))
  have hComm (a b : W) : Commute (A a) (A b) :=
    (Commute.all (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)).map (σ.comp U)
  let y : I → M := fun i => σ (t i) v
  have hy (i : I) : y i ≠ 0 := by
    intro he
    have hCheck : σ (t i)⁻¹ (y i) = v := by
      rw [show y i = σ (t i) v from rfl,← Module.End.mul_apply,← map_mul,
        inv_mul_cancel,map_one,Module.End.one_apply]
    exact hv (by simpa only [he,map_zero] using hCheck.symm)
  have hW (i : I) (z : W) : A z (y i) = polarCharacter R (p i) z • y i := by
    let z' := (g i).val.symm z
    have hz' : (g i).app z' = z := (g i).val.apply_symm_apply z
    have hc := hConj i z'
    rw [hz'] at hc
    have hs : U (Multiplicative.ofAdd z) * t i = t i * U (Multiplicative.ofAdd z') := by
      rw [← hc]
      group
    have hp : polar R x z' = polar R (p i) z := by
      have he := polar_map_of_mem (elementaryGroup_le_orthogonalGroup R (g i).property) x z'
      change polar R ((g i).app x) ((g i).app z') = polar R x z' at he
      rw [hg i,hz'] at he
      exact he.symm
    change σ (U (Multiplicative.ofAdd z)) (σ (t i) v) = _
    rw [← Module.End.mul_apply,← map_mul,hs,map_mul,Module.End.mul_apply,hEig,map_smul]
    rw [← hxχ]
    change (AddChar.FiniteField.primitiveChar_to_Complex K (polar R x z')) • y i =
      (AddChar.FiniteField.primitiveChar_to_Complex K (polar R (p i) z)) • y i
    rw [hp]
  have hInjective : Function.Injective (fun i : I => fun z : W => polarCharacter R (p i) z) := by
    intro i j he
    exact levelPatch_injective R L (R x) (polarCharacter_injective hR
      (DFunLike.ext _ _ fun z => congrFun he z))
  have hdeg := natCard_le_finrank (linearIndependent_of_eigen A hComm _ hInjective y hW hy)
  have hdimP := P.finrank_perp_add_two_of_polar
  have hdimL := L.finrank_perp_add_two_of_polar
  have hdim : finrank K L.perp = finrank K V-4 := by omega
  have hcard : Nat.card L.perp = Nat.card K^finrank K L.perp := Module.natCard_eq_pow_finrank
  letI : Fintype K := Fintype.ofFinite K
  have hUnits : Nat.card Kˣ = Nat.card K-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_units,← Nat.card_eq_fintype_card]
  change Nat.card (Kˣ × L.perp) ≤ finrank ℂ M at hdeg
  rwa [Nat.card_prod,hUnits,hcard,hdim] at hdeg

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalWeights
