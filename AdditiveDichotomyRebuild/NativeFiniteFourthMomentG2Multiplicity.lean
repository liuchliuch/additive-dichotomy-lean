import AdditiveDichotomyRebuild.NativeFiniteFourthMomentG2RootGeometry
import CFSG.CharacterTheory.DefectZeroSylow.Spherical
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! Exact highest-root multiplicities in the genuine (G_2) action.
When the unweighted highest-root average vanishes, the whole degree
is a multiple of (q^2(q-1)). -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley Module AddChar
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {K : Type} [Field K] [Finite K]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private abbrev G2Weight (K : Type) := (K × K) × K

private def rootDot (x w : G2Weight K) : K :=
  x.1.1*w.1.1+x.1.2*w.1.2+x.2*w.2

private theorem rootDot_add (x y w : G2Weight K) :
    rootDot (x+y) w = rootDot x w + rootDot y w := by
  rcases x with ⟨⟨a,b⟩,c⟩
  rcases y with ⟨⟨a',b'⟩,c'⟩
  simp only [rootDot,Prod.mk_add_mk]
  ring

private theorem rootDot_comm (x w : G2Weight K) : rootDot x w=rootDot w x := by
  unfold rootDot
  ring

private def g2RootCharacter (ψ : AddChar K ℂ) (w : G2Weight K) : AddChar (G2Weight K) ℂ where
  toFun x := ψ (-(rootDot x w))
  map_zero_eq_one' := by simp [rootDot]
  map_add_eq_mul' x y := by rw [rootDot_add,neg_add,AddChar.map_add_eq_mul]

private theorem g2RootCharacter_ne_one {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive)
    {w : G2Weight K} (hw : w ≠ 0) : g2RootCharacter ψ w ≠ 1 := by
  intro he
  rcases w with ⟨⟨a,b⟩,c⟩
  have ha : a=0 := by
    by_contra h
    apply hψ (neg_ne_zero.mpr h)
    ext t
    have h' := DFunLike.congr_fun he ((t,0),0)
    simpa [g2RootCharacter,rootDot,AddChar.mulShift_apply,neg_mul,mul_comm,mul_neg] using h'
  have hb : b=0 := by
    by_contra h
    apply hψ (neg_ne_zero.mpr h)
    ext t
    have h' := DFunLike.congr_fun he ((0,t),0)
    simpa [g2RootCharacter,rootDot,AddChar.mulShift_apply,neg_mul,mul_comm,mul_neg] using h'
  have hc : c=0 := by
    by_contra h
    apply hψ (neg_ne_zero.mpr h)
    ext t
    have h' := DFunLike.congr_fun he ((0,0),t)
    simpa [g2RootCharacter,rootDot,AddChar.mulShift_apply,neg_mul,mul_comm,mul_neg] using h'
  exact hw (by simp [ha,hb,hc])

/-- The exact degree of an action with vanishing average on the
highest long-root subgroup comes from whole middle-weight orbits. -/
theorem g2_degree_dvd_of_highest_average_zero
    (h3 : (3:K) ≠ 0) (σ : adjointGroup .G2 K →* Module.End ℂ V)
    (hAvg : letI : Fintype K := Fintype.ofFinite K
      ∑ t : K, σ (g2Root 7 t) = 0) :
    (Nat.card K)^2*(Nat.card K-1) ∣ finrank ℂ V := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  let J := G2Weight K
  let I := K×K
  letI : Fintype J := inferInstanceAs (Fintype ((K × K) × K))
  let R (x : J) := g2AbelianRoot (Multiplicative.ofAdd x)
  let A (x : J) := σ (R x)
  have hA (x y : J) : A (x+y) = A x*A y :=
    ((σ.comp g2AbelianRoot).map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))
  have hA0 : A 0=1 := (σ.comp g2AbelianRoot).map_one
  have hCentral (t : K) : A (0,t)=σ (g2Root 7 t) := by
    change σ (g2AbelianRoot (Multiplicative.ofAdd ((0,0),t))) = σ (g2Root 7 t)
    simp only [g2AbelianRoot_apply,g2Root_zero,one_mul]
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex K
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K
  let C : ℂ := Fintype.card J
  have hC : C ≠ 0 := by
    change (Fintype.card J : ℂ) ≠ 0
    exact Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card J ≠ 0)
  let P (w : J) : Module.End ℂ V :=
    C⁻¹ • ∑ x : J, ψ (-(rootDot x w)) • A x
  have hS (w : J) : ∑ x : J, ψ (-(rootDot x w)) = if w=0 then C else 0 := by
    by_cases hw : w=0
    · subst w
      simp [rootDot,C]
    · rw [if_neg hw]
      change (∑ x : J, g2RootCharacter ψ w x) = 0
      exact AddChar.sum_eq_zero_of_ne_one (g2RootCharacter_ne_one hψ hw)
  have hP : ∑ w : J, P w=1 := by
    change (∑ w : J, C⁻¹ • ∑ x : J, ψ (-(rootDot x w)) • A x)=1
    rw [← Finset.smul_sum,Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hS' (x : J) : (∑ w : J, ψ (-(rootDot x w))) = if x=0 then C else 0 := by
      simpa only [rootDot_comm x] using hS x
    simp_rw [hS']
    rw [Finset.sum_eq_single (0:J)]
    · rw [if_pos rfl,hA0,smul_smul,inv_mul_cancel₀ hC,one_smul]
    · intro x _ hx
      simp [hx]
    · simp
  have hMove (u w : J) : A u*P w = ψ (rootDot u w) • P w := by
    have hScale (x : J) :
        ψ (rootDot u w)*ψ (-(rootDot (u+x) w)) = ψ (-(rootDot x w)) := by
      rw [← map_add_eq_mul,rootDot_add]
      congr 1
      ring
    have he : (∑ x : J, ψ (-(rootDot (u+x) w)) • A (u+x)) =
        ∑ x : J, ψ (-(rootDot x w)) • A x :=
      (Equiv.addLeft u).bijective.sum_comp (fun x => ψ (-(rootDot x w)) • A x)
    change A u * (C⁻¹ • ∑ x : J, ψ (-(rootDot x w)) • A x) = _
    rw [mul_smul_comm,Finset.mul_sum]
    simp_rw [mul_smul_comm,← hA]
    calc
      _ = C⁻¹ • (ψ (rootDot u w) • ∑ x : J, ψ (-(rootDot (u+x) w)) • A (u+x)) := by
        congr 1
        rw [Finset.smul_sum]
        simp_rw [smul_smul,hScale]
      _ = _ := by rw [he]; simp only [P,smul_smul,mul_comm]
  have hIdem (w : J) : P w*P w=P w := by
    change (C⁻¹ • ∑ x : J, ψ (-(rootDot x w)) • A x)*P w=P w
    rw [smul_mul_assoc,Finset.sum_mul]
    simp_rw [smul_mul_assoc,hMove,smul_smul,← map_add_eq_mul,neg_add_cancel,
      AddChar.map_zero_eq_one,one_smul]
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
      show (Fintype.card J:ℂ)=C from rfl,inv_mul_cancel₀ hC,one_smul]
  let E (w : J) : Submodule ℂ V := ⨅ x : J, (A x).eigenspace (ψ (rootDot x w))
  have hE (w : J) (v : V) : v∈E w ↔ ∀ x : J, A x v=ψ (rootDot x w) • v := by
    simp only [E,Submodule.mem_iInf,Module.End.mem_eigenspace_iff]
  have hRan (w : J) : (P w).range=E w := by
    ext v
    constructor
    · rintro ⟨u,rfl⟩
      apply (hE w _).mpr
      intro x
      exact DFunLike.congr_fun (hMove x w) u
    · intro hv
      refine ⟨v,?_⟩
      change (C⁻¹ • ∑ x : J, ψ (-(rootDot x w)) • A x) v = v
      rw [LinearMap.smul_apply,LinearMap.sum_apply]
      simp_rw [LinearMap.smul_apply,(hE w v).mp hv,smul_smul,
        ← map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one,one_smul]
      rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
        show (Fintype.card J:ℂ)=C from rfl,inv_mul_cancel₀ hC,one_smul]
  let r (w : J) := finrank ℂ (E w)
  have hTrace (w : J) : LinearMap.trace ℂ V (P w)=(r w:ℂ) := by
    have he := CFSG.DefectZeroSylow.trace_eq_finrank_range_of_mul_self (hIdem w)
    rwa [hRan] at he
  have hSumRank : (∑ w : J, r w)=finrank ℂ V := by
    have h := congrArg (LinearMap.trace ℂ V) hP
    rw [map_sum,LinearMap.trace_one] at h
    simp_rw [hTrace] at h
    exact_mod_cast h
  have hLe (g : adjointGroup .G2 K) (w w' : J) (f : J → J)
      (hConj : ∀ x : J, g*(R x)*g⁻¹=R (f x))
      (hDot : ∀ x : J, rootDot (f x) w=rootDot x w') : r w ≤ r w' := by
    have hAct (v : V) (hv : v∈E w) : σ g⁻¹ v∈E w' := by
      apply (hE _ _).mpr
      intro x
      have he : R x*g⁻¹=g⁻¹*R (f x) := by rw [← hConj]; group
      have hu := DFunLike.congr_fun (congrArg σ he) v
      simp only [map_mul] at hu
      change (A x*σ g⁻¹) v = (σ g⁻¹*A (f x)) v at hu
      rw [Module.End.mul_apply,Module.End.mul_apply,(hE _ _).mp hv (f x),hDot,map_smul] at hu
      exact hu
    let L : E w →ₗ[ℂ] E w' :=
      { toFun := fun v => ⟨σ g⁻¹ v.val,hAct _ v.property⟩
        map_add' := fun x y => Subtype.ext ((σ g⁻¹).map_add x.val y.val)
        map_smul' := fun c x => Subtype.ext ((σ g⁻¹).map_smul c x.val) }
    have hI : Function.Injective L := by
      intro x y he
      apply Subtype.ext
      have hp := congrArg (σ g) (congrArg Subtype.val he)
      change σ g (σ g⁻¹ x.val)=σ g (σ g⁻¹ y.val) at hp
      simpa only [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] using hp
    exact LinearMap.finrank_le_finrank_of_injective hI
  have hShift (z : I) (c : K) (t : I) :
      r (z,c) ≤ r ((z.1+c*t.1,z.2+c*t.2),c) := by
    let g := g2Root 0 t.1*g2Root 4 (t.2/3)
    refine hLe g _ _ (fun x => (x.1,x.2+t.1*x.1.1+t.2*x.1.2)) ?_ ?_
    · rintro ⟨⟨a,b⟩,d⟩
      exact g2AbelianRoot_conj_translations h3 t.1 t.2 a b d
    · intro x
      unfold rootDot
      ring
  have hNorm (z : I) {c : K} (hc : c≠0) : r (z,c)=r (0,c) := by
    apply le_antisymm
    · have he := hShift z c ((-z.1)/c,(-z.2)/c)
      have h1 : z.1+c*((-z.1)/c)=0 := by field_simp <;> ring
      have h2 : z.2+c*((-z.2)/c)=0 := by field_simp <;> ring
      change r (z,c) ≤ r ((0,0),c)
      simpa only [h1,h2] using he
    · have he := hShift 0 c (z.1/c,z.2/c)
      have h1 : c*(z.1/c)=z.1 := by field_simp
      have h2 : c*(z.2/c)=z.2 := by field_simp
      simpa [h1,h2] using he
  have hScale (c : K) (s : Kˣ) : r (0,c) ≤ r (0,(s:K)*c) := by
    refine hLe (g2LongTorus s) _ _ (fun x => (g2TorusMiddleAction s x.1,(s:K)*x.2)) ?_ ?_
    · rintro ⟨⟨a,b⟩,d⟩
      exact g2AbelianRoot_conj_torus s a b d
    · intro x
      simp [rootDot]
      ring
  have hConst (z : I) {c : K} (hc : c≠0) : r (z,c)=r (0,1) := by
    rw [hNorm z hc]
    apply le_antisymm
    · simpa only [Units.val_mk0,inv_mul_cancel₀ hc] using hScale c (Units.mk0 c⁻¹ (inv_ne_zero hc))
    · simpa only [Units.val_mk0,mul_one] using hScale 1 (Units.mk0 c hc)
  have hVanish (z : I) : r (z,0)=0 := by
    have he : E (z,0)=⊥ := by
      apply (Submodule.eq_bot_iff (E (z,0))).mpr
      intro v hv
      have h := DFunLike.congr_fun hAvg v
      change (∑ t : K, σ (g2Root 7 t)) v=0 at h
      have hvFix (t : K) : σ (g2Root 7 t) v=v := by
        rw [← hCentral,(hE _ _).mp hv (0,t)]
        simp [rootDot]
      simp only [LinearMap.sum_apply,hvFix,Finset.sum_const,Finset.card_univ] at h
      rw [← Nat.cast_smul_eq_nsmul ℂ] at h
      exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simp [r,he]
  refine ⟨r (0,1),?_⟩
  have hV (z : I) : ∑ c : K, r (z,c) = (Nat.card K-1)*r (0,1) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0:K)),hVanish,add_zero]
    have he : ∑ c ∈ (Finset.univ : Finset K).erase 0, r (z,c) =
        ∑ _c ∈ (Finset.univ : Finset K).erase 0, r (0,1) := by
      apply Finset.sum_congr rfl
      intro c hc
      exact hConst z (Finset.mem_erase.mp hc).1
    rw [he,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_eq_nat_card,Nat.nsmul_eq_mul]
  change (∑ w : I × K, r w)=finrank ℂ V at hSumRank
  rw [Fintype.sum_prod_type] at hSumRank
  simp_rw [hV,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card] at hSumRank
  rw [show Nat.card I=(Nat.card K)^2 by rw [Nat.card_prod,pow_two],← mul_assoc] at hSumRank
  exact hSumRank.symm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
