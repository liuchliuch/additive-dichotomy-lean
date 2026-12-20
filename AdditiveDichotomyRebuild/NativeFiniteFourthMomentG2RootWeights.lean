import AdditiveDichotomyRebuild.NativeFiniteFourthMomentG2RootGeometry
import CFSG.RankThree.PartOne.KC.CommonEigenbasis
import CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The represented highest-root radical of (G_2) has (q^2)
different middle weights for each nontrivial central weight. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof Module

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem g2_scale_character_injective {K : Type*} [Field K] (χ : K → ℂ)
    (hχ : ∀ x y, χ (x+y) = χ x*χ y) (hn : χ 1 ≠ 1) (hNz : ∀ x, χ x ≠ 0) :
    Function.Injective (fun a : K => fun x : K => χ (a*x)) := by
  intro b c h
  by_contra hbc
  let x := (b-c)⁻¹
  have hx : b*x = 1+c*x := by
    have hx' : (b-c)*x=1 := mul_inv_cancel₀ (sub_ne_zero.mpr hbc)
    rw [sub_mul] at hx'
    linear_combination hx'
  have he : χ (b*x) = χ (c*x) := congrFun h x
  rw [hx,hχ] at he
  exact hn (mul_right_cancel₀ (hNz (c*x)) (by simpa only [one_mul] using he))

variable {K : Type} [Field K] [Finite K]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- This is the literal degree bound on the original representation
of the highest long-root radical, valid also in characteristic two. -/
theorem degree_lower_g2_of_nontrivial_highest_root {p : ℕ} [CharP K p]
    (hp : p.Prime) (h3 : (3:K) ≠ 0) (σ : adjointGroup .G2 K →* Module.End ℂ V)
    (hn : σ (g2Root 7 (1:K)) ≠ 1) :
    (Nat.card K)^2*(Nat.card K-1) ≤ finrank ℂ V := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let P := K × K
  let J := P × K
  let R (x : J) := g2AbelianRoot (Multiplicative.ofAdd x)
  let A (x : J) := σ (R x)
  have hA (x y : J) : A (x+y) = A x*A y :=
    ((σ.comp g2AbelianRoot).map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))
  have hA0 : A 0 = 1 := (σ.comp g2AbelianRoot).map_one
  have hComm (x y : J) : Commute (A x) (A y) := by
    show A x*A y = A y*A x
    rw [← hA,← hA,add_comm]
  have hP (x : J) : A x^p = 1 := by
    have he : (Multiplicative.ofAdd x : Multiplicative J)^p=1 := by
      apply Multiplicative.toAdd.injective
      change p • x = 0
      rw [← Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K p,zero_smul]
    change (σ.comp g2AbelianRoot (Multiplicative.ofAdd x))^p=1
    rw [← map_pow,he,map_one]
  let ζ : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨B,μ,hμ⟩ := CFSG.RankThree.PartOne.exists_basis_common_eigenvectors_of_pow_eq_one hζ A hComm hP
  obtain ⟨j,hj⟩ : ∃ j, μ (0,1) j ≠ 1 := by
    by_contra! h
    have he : A (0,1) = 1 := by
      apply B.ext
      intro i
      rw [hμ,h i,one_smul,Module.End.one_apply]
    apply hn
    change σ (g2AbelianRoot (Multiplicative.ofAdd (((0 : K), (0 : K)), (1 : K)))) = 1 at he
    simpa only [g2AbelianRoot_apply,g2Root_zero,one_mul] using he
  let ω (x : J) := μ x j
  let v := B j
  have hv0 : v ≠ 0 := B.ne_zero j
  have hv (x : J) : A x v = ω x • v := hμ x j
  have hω (x y : J) : ω (x+y) = ω x*ω y := by
    apply smul_left_injective ℂ hv0
    change ω (x+y) • v = (ω x*ω y) • v
    rw [← hv,hA,Module.End.mul_apply,hv,map_smul,hv,smul_smul,mul_comm]
  have hω0 : ω 0=1 := by
    apply smul_left_injective ℂ hv0
    change ω 0 • v = (1 : ℂ) • v
    rw [← hv,hA0,Module.End.one_apply,one_smul]
  have hωne (x : J) : ω x ≠ 0 := by
    intro hx
    have he := hω x (-x)
    rw [add_neg_cancel,hω0,hx,zero_mul] at he
    exact one_ne_zero he
  let χ (c : K) := ω (0,c)
  have hχ (c d : K) : χ (c+d) = χ c*χ d := by
    have hsum : ((0,c) : J) + (0,d) = (0,c+d) :=
      Prod.ext (zero_add (0 : P)) rfl
    change ω (0,c+d) = ω (0,c)*ω (0,d)
    rw [← hsum]
    exact hω (0,c) (0,d)
  have hχinj := g2_scale_character_injective χ hχ hj (fun x => hωne (0,x))
  have hSplit (x : P) (c : K) : ω (x,c) = ω (x,0)*χ c := by
    have hsum : ((x,0) : J) + (0,c) = (x,c) :=
      Prod.ext (add_zero x) (zero_add c)
    rw [← hsum]
    exact hω (x,0) (0,c)
  let Λ (i : Kˣ × P) (x : J) :=
    ω (g2TorusMiddleAction i.1 x.1,(i.1:K)*(x.2+i.2.1*x.1.1+i.2.2*x.1.2))
  have hΛ : Function.Injective Λ := by
    rintro ⟨s,u,v⟩ ⟨t,u',v'⟩ he
    have hst : s=t := by
      apply Units.ext
      apply hχinj
      funext c
      change ω (((0 : K), (0 : K)), (s : K)*c) =
        ω (((0 : K), (0 : K)), (t : K)*c)
      have h := congrFun he (((0 : K), (0 : K)), c)
      simpa only [Λ,g2TorusMiddleAction,mul_zero,add_zero] using h
    subst t
    have hu : u=u' := by
      apply mul_left_cancel₀ s.ne_zero
      apply hχinj
      funext x
      have h := congrFun he ((x,0),0)
      change ω (g2TorusMiddleAction s (x,0),(s:K)*(0+u*x+v*0)) =
        ω (g2TorusMiddleAction s (x,0),(s:K)*(0+u'*x+v'*0)) at h
      simp only [mul_zero,add_zero,zero_add] at h
      rw [hSplit _ ((s:K)*(u*x)),hSplit _ ((s:K)*(u'*x))] at h
      have h' := mul_left_cancel₀ (hωne (g2TorusMiddleAction s (x,0),0)) h
      simpa only [mul_assoc] using h'
    have hv' : v=v' := by
      apply mul_left_cancel₀ s.ne_zero
      apply hχinj
      funext x
      have h := congrFun he ((0,x),0)
      change ω (g2TorusMiddleAction s (0,x),(s:K)*(0+u*0+v*x)) =
        ω (g2TorusMiddleAction s (0,x),(s:K)*(0+u'*0+v'*x)) at h
      simp only [mul_zero,add_zero,zero_add] at h
      rw [hSplit _ ((s:K)*(v*x)),hSplit _ ((s:K)*(v'*x))] at h
      have h' := mul_left_cancel₀ (hωne (g2TorusMiddleAction s (0,x),0)) h
      simpa only [mul_assoc] using h'
    subst u'
    subst v'
    rfl
  let T (x : P) := g2Root 0 x.1*g2Root 4 (x.2/3)
  let g (i : Kˣ × P) := (T i.2)⁻¹*(g2LongTorus i.1)⁻¹
  have hMove (i : Kˣ × P) (x : J) :
      R x * g i =
        g i * R (g2TorusMiddleAction i.1 x.1,
          (i.1:K)*(x.2+i.2.1*x.1.1+i.2.2*x.1.2)) := by
    rcases x with ⟨⟨b,c⟩,d⟩
    have hT := g2AbelianRoot_conj_translations h3 i.2.1 i.2.2 b c d
    have hH := g2AbelianRoot_conj_torus i.1 b c (d+i.2.1*b+i.2.2*c)
    change T i.2 * R ((b,c),d) * (T i.2)⁻¹ = R ((b,c),d+i.2.1*b+i.2.2*c) at hT
    change g2LongTorus i.1*R ((b,c),d+i.2.1*b+i.2.2*c)*(g2LongTorus i.1)⁻¹ = _ at hH
    calc
      _ = g i * (g2LongTorus i.1*(T i.2*R ((b,c),d)*(T i.2)⁻¹)*(g2LongTorus i.1)⁻¹) := by
        dsimp only [g]
        group
      _ = _ := by rw [hT,hH]
  let w (i : Kˣ × P) := σ (g i) v
  have hw0 (i : Kˣ × P) : w i ≠ 0 := by
    intro h
    have h' := congrArg (σ ((g i)⁻¹)) h
    change σ ((g i)⁻¹) (σ (g i) v) = _ at h'
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at h'
    exact hv0 h'
  have hw (i : Kˣ × P) (x : J) : A x (w i) = Λ i x • w i := by
    have he := DFunLike.congr_fun (congrArg σ (hMove i x)) v
    simp only [map_mul] at he
    change (σ (R x)*σ (g i)) v =
      (σ (g i)*A (g2TorusMiddleAction i.1 x.1,
        (i.1:K)*(x.2+i.2.1*x.1.1+i.2.2*x.1.2))) v at he
    simpa only [A,w,Λ,Module.End.mul_apply,hv,map_smul] using he
  have hD := natCard_le_finrank (linearIndependent_of_eigen A hComm Λ hΛ w hw hw0)
  simpa only [P,Nat.card_prod,Nat.card_units,pow_two,mul_comm] using hD

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
