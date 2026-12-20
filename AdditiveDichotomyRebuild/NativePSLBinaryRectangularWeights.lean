import AdditiveDichotomyRebuild.NativePSLBinaryRectangularGeometry
import AdditiveDichotomyRebuild.NativePSLRootOppositeWeights
import CFSG.LargeExtraspecial.A2ModSL
import CFSG.RankThree.GF2n.Stroth80.Sec311SLTorus

/-! The two-row radical improves the cross-characteristic degree bound
strictly past the minimum one-row degree in the binary field. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix Module AddChar
open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
open CFSG.RankThree.GF2n.Stroth80 CFSG.Open.StatedAPI CFSG.LargeExtraspecial.A2Mod
open scoped MatrixGroups BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

private def binarySign (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

@[simp] private theorem binarySign_zero : binarySign 0 = 1 := by simp [binarySign]

private theorem binarySign_add (b c : ZMod 2) :
    binarySign (b+c) = binarySign b * binarySign c := by
  fin_cases b <;> fin_cases c <;> norm_num [binarySign,CharTwo.add_self_eq_zero]

private theorem binarySign_injective : Function.Injective binarySign := by
  intro b c h
  fin_cases b <;> fin_cases c
  all_goals first | rfl | norm_num [binarySign] at h

private theorem rectangle_add_self (x : BinaryRectangle m) : x+x = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero (x i j)

private theorem binaryTail_add_self (x : BinaryTail m) : x+x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

private theorem rectangle_action_ne_zero {H : Type*} [Group H]
    (σ : H →* Module.End ℂ V) (g : H) {v : V} (hv : v ≠ 0) : σ g v ≠ 0 := by
  have h : σ g⁻¹ (σ g v) = v := by
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  intro h0
  rw [h0,map_zero] at h
  exact hv h.symm

private theorem pairing_swap (x w : BinaryRectangle m) :
    rectanglePairing x w = rectanglePairing w x := by
  unfold rectanglePairing
  rw [← Matrix.trace_transpose (x*w.transpose),Matrix.transpose_mul,Matrix.transpose_transpose]

private theorem pairing_add_right (x w z : BinaryRectangle m) :
    rectanglePairing x (w+z) = rectanglePairing x w + rectanglePairing x z := by
  rw [pairing_swap x (w+z),rectanglePairing_add_left,pairing_swap w x,pairing_swap z x]

private def rectangleCharacter (w : BinaryRectangle m) : AddChar (BinaryRectangle m) ℂ where
  toFun x := binarySign (rectanglePairing x w)
  map_zero_eq_one' := by simp [rectanglePairing]
  map_add_eq_mul' x y := by rw [rectanglePairing_add_left,binarySign_add]

private theorem rectangleCharacter_injective :
    Function.Injective (rectangleCharacter (m := m)) := by
  intro w z h
  ext i j
  apply binarySign_injective
  have he := DFunLike.congr_fun h (Matrix.single i j 1)
  change binarySign (rectanglePairing (Matrix.single i j 1) w) =
    binarySign (rectanglePairing (Matrix.single i j 1) z) at he
  simpa only [rectanglePairing_single] using he

private theorem rectangleCharacter_zero : rectangleCharacter (0 : BinaryRectangle m) = 1 := by
  ext x
  simp [rectangleCharacter,rectanglePairing]

private def rectangleWeight (σ : SL(m+2,ZMod 2) →* Module.End ℂ V)
    (w : BinaryRectangle m) : Prop :=
  ∃ v : V, v ≠ 0 ∧ ∀ x : BinaryRectangle m,
    σ (slRectangle x) v = rectangleCharacter w x • v

private def rectangleFourier (σ : SL(m+2,ZMod 2) →* Module.End ℂ V)
    (w : BinaryRectangle m) : Module.End ℂ V :=
  (Fintype.card (BinaryRectangle m) : ℂ)⁻¹ •
    ∑ x : BinaryRectangle m, rectangleCharacter w x • σ (slRectangle x)

private theorem rectangleFourier_spec
    (σ : SL(m+2,ZMod 2) →* Module.End ℂ V) :
    (∑ w : BinaryRectangle m, rectangleFourier σ w) = 1 ∧
    ∀ x w : BinaryRectangle m,
      σ (slRectangle x)*rectangleFourier σ w =
        rectangleCharacter w x • rectangleFourier σ w := by
  classical
  let R := BinaryRectangle m
  let C : ℂ := Fintype.card R
  have hC : C ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let T (x : R) := σ (slRectangle x)
  let P := rectangleFourier σ
  have hSum (x : R) : ∑ w : R, rectangleCharacter w x = if x=0 then C else 0 := by
    by_cases hx : x=0
    · subst x
      simp [C]
    · have hχ : rectangleCharacter x ≠ 1 := fun h =>
        hx (rectangleCharacter_injective (h.trans rectangleCharacter_zero.symm))
      rw [if_neg hx]
      calc
        _ = ∑ w : R, rectangleCharacter x w := by
          apply Finset.sum_congr rfl
          exact fun w _ => congrArg binarySign (pairing_swap x w)
        _ = 0 := AddChar.sum_eq_zero_of_ne_one hχ
  have hPsum : ∑ w : R, P w = 1 := by
    change (∑ w : R, C⁻¹ • ∑ x : R, rectangleCharacter w x • T x) = _
    rw [← Finset.smul_sum,Finset.sum_comm]
    simp_rw [← Finset.sum_smul,hSum]
    rw [Finset.sum_eq_single (0 : R)]
    · rw [if_pos rfl,show T 0 = 1 by simp [T],smul_smul,inv_mul_cancel₀ hC,one_smul]
    · intro x _ hx
      simp [hx]
    · simp
  have hMove (u w : R) : T u * P w = rectangleCharacter w u • P w := by
    have hUsq : rectangleCharacter w u * rectangleCharacter w u = 1 := by
      rw [← AddChar.map_add_eq_mul,rectangle_add_self,AddChar.map_zero_eq_one]
    have hscale (x : R) :
        rectangleCharacter w u * rectangleCharacter w (u+x) = rectangleCharacter w x := by
      rw [AddChar.map_add_eq_mul,← mul_assoc,hUsq,one_mul]
    have he : (∑ x : R, rectangleCharacter w (u+x) • T (u+x)) =
        ∑ x : R, rectangleCharacter w x • T x :=
      (Equiv.addLeft u).bijective.sum_comp (fun x : R => rectangleCharacter w x • T x)
    change T u * (C⁻¹ • ∑ x : R, rectangleCharacter w x • T x) = _
    rw [mul_smul_comm,Finset.mul_sum]
    simp_rw [mul_smul_comm,show ∀ x : R, T u*T x = T (u+x) from fun x => by
      rw [show T u*T x = σ (slRectangle u)*σ (slRectangle x) from rfl,
        ← map_mul,← slRectangle_add]]
    calc
      _ = C⁻¹ • (rectangleCharacter w u •
          ∑ x : R, rectangleCharacter w (u+x) • T (u+x)) := by
        congr 1
        rw [Finset.smul_sum]
        simp_rw [smul_smul,hscale]
      _ = rectangleCharacter w u • P w := by
        rw [he]
        change C⁻¹ • (rectangleCharacter w u • _) = rectangleCharacter w u • (C⁻¹ • _)
        rw [smul_smul,smul_smul,mul_comm]
  exact ⟨hPsum,hMove⟩

private theorem rectangleCharacter_sq (w x : BinaryRectangle m) :
    rectangleCharacter w x * rectangleCharacter w x = 1 := by
  rw [← AddChar.map_add_eq_mul,rectangle_add_self,AddChar.map_zero_eq_one]

private theorem rectangleFourier_idempotent
    (σ : SL(m+2,ZMod 2) →* Module.End ℂ V) (w : BinaryRectangle m) :
    rectangleFourier σ w * rectangleFourier σ w = rectangleFourier σ w := by
  let R := BinaryRectangle m
  have hC : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change ((Fintype.card R : ℂ)⁻¹ • ∑ x : R, rectangleCharacter w x • σ (slRectangle x)) *
    rectangleFourier σ w = rectangleFourier σ w
  rw [smul_mul_assoc,Finset.sum_mul]
  simp_rw [smul_mul_assoc,(rectangleFourier_spec σ).2,smul_smul,rectangleCharacter_sq,one_smul]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    inv_mul_cancel₀ hC,one_smul]

private theorem rectangleFourier_ne_zero_of_weight
    (σ : SL(m+2,ZMod 2) →* Module.End ℂ V) {w : BinaryRectangle m}
    (hw : rectangleWeight σ w) : rectangleFourier σ w ≠ 0 := by
  obtain ⟨v,hv,hE⟩ := hw
  let R := BinaryRectangle m
  have hC : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hFix : rectangleFourier σ w v = v := by
    unfold rectangleFourier
    simp_rw [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.smul_apply,hE,smul_smul,rectangleCharacter_sq,one_smul]
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
      inv_mul_cancel₀ hC,one_smul]
  intro h
  rw [h,LinearMap.zero_apply] at hFix
  exact hv hFix.symm

private theorem exists_nonzero_rectangleWeight
    (σ : SL(m+2,ZMod 2) →* Module.End ℂ V)
    (hσ : ∃ x : BinaryRectangle m, σ (slRectangle x) ≠ 1) :
    ∃ w : BinaryRectangle m, w ≠ 0 ∧ rectangleWeight σ w := by
  classical
  let R := BinaryRectangle m
  let T (x : R) := σ (slRectangle x)
  let P := rectangleFourier σ
  have hPsum : (∑ w : R, P w) = 1 := (rectangleFourier_spec σ).1
  have hMove (x w : R) : T x*P w = rectangleCharacter w x • P w :=
    (rectangleFourier_spec σ).2 x w
  obtain ⟨w,hw,hPw⟩ : ∃ w : R, w ≠ 0 ∧ P w ≠ 0 := by
    by_contra! h
    have he : P 0 = 1 := by
      rw [Finset.sum_eq_single (0 : R)] at hPsum
      · exact hPsum
      · intro w _ hw
        exact h w hw
      · simp
    obtain ⟨x,hx⟩ := hσ
    apply hx
    simpa only [he,rectangleCharacter_zero,AddChar.one_apply,one_smul,mul_one] using hMove x 0
  obtain ⟨y,hy⟩ : ∃ y : V, P w y ≠ 0 := by
    by_contra! h
    exact hPw (LinearMap.ext h)
  refine ⟨w,hw,P w y,hy,fun x => ?_⟩
  exact DFunLike.congr_fun (hMove x w) y

private theorem rectangleWeight_left
    (σ : SL(m+2,ZMod 2) →* Module.End ℂ V) (P : SL(2,ZMod 2))
    {w : BinaryRectangle m} (hw : rectangleWeight σ w) :
    rectangleWeight σ ((P : Matrix (Fin 2) (Fin 2) (ZMod 2)).transpose*w) := by
  obtain ⟨v,hv,hvW⟩ := hw
  let g : SL(m+2,ZMod 2) := slRectangleLeft m P⁻¹
  refine ⟨σ g v,rectangle_action_ne_zero σ g hv,fun x => ?_⟩
  have ht : slRectangle x * g =
      g*slRectangle ((P : Matrix (Fin 2) (Fin 2) (ZMod 2))*x) := by
    simpa only [g,inv_inv] using slRectangle_mul_left x P⁻¹
  have he := DFunLike.congr_fun (congrArg σ ht) v
  rw [map_mul σ,map_mul σ,Module.End.mul_apply,Module.End.mul_apply] at he
  have hχ : rectangleCharacter w ((P : Matrix (Fin 2) (Fin 2) (ZMod 2))*x) =
      rectangleCharacter ((P : Matrix (Fin 2) (Fin 2) (ZMod 2)).transpose*w) x := by
    change binarySign (rectanglePairing ((P : Matrix (Fin 2) (Fin 2) (ZMod 2))*x) w) =
      binarySign (rectanglePairing x ((P : Matrix (Fin 2) (Fin 2) (ZMod 2)).transpose*w))
    exact congrArg binarySign (rectanglePairing_leftLevi x w P.val)
  change σ (slRectangle x) (σ g v) =
    rectangleCharacter ((P : Matrix (Fin 2) (Fin 2) (ZMod 2)).transpose*w) x • (σ g v)
  calc
    _ = σ g (σ (slRectangle ((P : Matrix (Fin 2) (Fin 2) (ZMod 2))*x)) v) := he
    _ = σ g (rectangleCharacter w ((P : Matrix (Fin 2) (Fin 2) (ZMod 2))*x) • v) :=
      congrArg (fun y : V => σ g y) (hvW ((P : Matrix (Fin 2) (Fin 2) (ZMod 2))*x))
    _ = rectangleCharacter w ((P : Matrix (Fin 2) (Fin 2) (ZMod 2))*x) • (σ g v) :=
      map_smul (σ g) _ _
    _ = _ := congrArg (fun c : ℂ => c • (σ g v)) hχ

private theorem rectangleWeight_right
    (σ : SL(m+2,ZMod 2) →* Module.End ℂ V) (A : SL(m,ZMod 2))
    {w : BinaryRectangle m} (hw : rectangleWeight σ w) :
    rectangleWeight σ (w*(A : Matrix (Fin m) (Fin m) (ZMod 2)).transpose) := by
  obtain ⟨v,hv,hvW⟩ := hw
  let g : SL(m+2,ZMod 2) := slRectangleRight A
  refine ⟨σ g v,rectangle_action_ne_zero σ g hv,fun x => ?_⟩
  have he := DFunLike.congr_fun (congrArg σ (slRectangle_mul_right x A)) v
  rw [map_mul σ,map_mul σ,Module.End.mul_apply,Module.End.mul_apply] at he
  have hχ : rectangleCharacter w (x*(A : Matrix (Fin m) (Fin m) (ZMod 2))) =
      rectangleCharacter (w*(A : Matrix (Fin m) (Fin m) (ZMod 2)).transpose) x := by
    change binarySign (rectanglePairing (x*(A : Matrix (Fin m) (Fin m) (ZMod 2))) w) =
      binarySign (rectanglePairing x (w*(A : Matrix (Fin m) (Fin m) (ZMod 2)).transpose))
    exact congrArg binarySign (rectanglePairing_rightLevi x w A.val)
  change σ (slRectangle x) (σ g v) =
    rectangleCharacter (w*(A : Matrix (Fin m) (Fin m) (ZMod 2)).transpose) x • (σ g v)
  calc
    _ = σ g (σ (slRectangle (x*(A : Matrix (Fin m) (Fin m) (ZMod 2)))) v) := he
    _ = σ g (rectangleCharacter w (x*(A : Matrix (Fin m) (Fin m) (ZMod 2))) • v) :=
      congrArg (fun y : V => σ g y) (hvW (x*(A : Matrix (Fin m) (Fin m) (ZMod 2))))
    _ = rectangleCharacter w (x*(A : Matrix (Fin m) (Fin m) (ZMod 2))) • (σ g v) :=
      map_smul (σ g) _ _
    _ = _ := congrArg (fun c : ℂ => c • (σ g v)) hχ

private theorem exists_tail_transport (hm : 2 ≤ m)
    {u v : BinaryTail m} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ A : SL(m,ZMod 2), (A : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ u = v := by
  obtain ⟨g,hg,he⟩ := exists_statedSL_mulVec_eq_of_ne_zero hm hu hv
  exact ⟨⟨g.val,det_of_mem_statedSL hg⟩,he⟩

private theorem tail_transport_injective (A : SL(m,ZMod 2)) :
    Function.Injective (fun x : BinaryTail m => (A : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ x) :=
  Matrix.mulVec_injective_of_det_ne_zero
    (M := (A : Matrix (Fin m) (Fin m) (ZMod 2)))
    (by rw [A.property]; exact one_ne_zero)

private theorem exists_binary_rectangle_family (hm : 3 ≤ m)
    (σ : SL(m+2,ZMod 2) →* Module.End ℂ V)
    (w : BinaryRectangle m) (hw : w ≠ 0) (hwW : rectangleWeight σ w) :
    ∃ z : Fin 3 × {u : BinaryTail m // u ≠ 0} → BinaryRectangle m,
      Function.Injective z ∧ ∀ i, rectangleWeight σ (z i) := by
  classical
  let P (u v : BinaryTail m) := rectangleWeight σ (rectangleRows u v)
  have hSwap {u v} (h : P u v) : P v u := by
    have he := rectangleWeight_left σ slRectangleSwap h
    rwa [rectangleRows_swap] at he
  have hShear {u v} (h : P u v) : P u (u+v) := by
    have he := rectangleWeight_left σ slRectangleShear (hSwap h)
    rw [rectangleRows_shear] at he
    exact hSwap (by simpa only [add_comm] using he : P (u+v) u)
  have hRight (A : SL(m,ZMod 2)) {u v} (h : P u v) :
      P ((A : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ u) ((A : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ v) := by
    have he := rectangleWeight_right σ A h
    rwa [rectangleRows_right] at he
  have hRankOne (u : BinaryTail m) (hu : u ≠ 0) (h : P u 0) :
      ∃ z : Fin 3 × {u : BinaryTail m // u ≠ 0} → BinaryRectangle m,
        Function.Injective z ∧ ∀ i, rectangleWeight σ (z i) := by
    have hu₀ (x : {u : BinaryTail m // u ≠ 0}) : P x.val 0 := by
      obtain ⟨A,hA⟩ := exists_tail_transport (by omega) hu x.property
      simpa only [hA,Matrix.mulVec_zero] using hRight A h
    let z (i : Fin 3 × {u : BinaryTail m // u ≠ 0}) : BinaryRectangle m :=
      ![rectangleRows i.2.val 0,rectangleRows i.2.val i.2.val,rectangleRows 0 i.2.val] i.1
    refine ⟨z,?_,?_⟩
    · rintro ⟨i,x⟩ ⟨j,y⟩ hx
      have h₀ := congrFun hx (0 : Fin 2)
      have h₁ := congrFun hx (1 : Fin 2)
      fin_cases i <;> fin_cases j
      · change x.val = y.val at h₀
        exact Prod.ext rfl (Subtype.ext h₀)
      · change 0 = y.val at h₁
        exact (y.property h₁.symm).elim
      · change x.val = 0 at h₀
        exact (x.property h₀).elim
      · change x.val = 0 at h₁
        exact (x.property h₁).elim
      · change x.val = y.val at h₀
        exact Prod.ext rfl (Subtype.ext h₀)
      · change x.val = 0 at h₀
        exact (x.property h₀).elim
      · change 0 = y.val at h₀
        exact (y.property h₀.symm).elim
      · change 0 = y.val at h₀
        exact (y.property h₀.symm).elim
      · change x.val = y.val at h₁
        exact Prod.ext rfl (Subtype.ext h₁)
    · rintro ⟨i,x⟩
      fin_cases i
      · change P x.val 0
        exact hu₀ x
      · change P x.val x.val
        simpa only [add_zero] using hShear (hu₀ x)
      · change P 0 x.val
        exact hSwap (hu₀ x)
  let u := w 0
  let v := w 1
  have h : P u v := by simpa only [P,u,v,rectangleRows_eta] using hwW
  by_cases hu : u=0
  · have hv : v ≠ 0 := by
      intro hv
      apply hw
      rw [← rectangleRows_eta w]
      change rectangleRows u v = 0
      ext i j
      fin_cases i <;> simp [hu,hv,rectangleRows]
    exact hRankOne v hv (hu ▸ hSwap h)
  by_cases hv : v=0
  · exact hRankOne u hu (hv ▸ h)
  by_cases huv : u=v
  · exact hRankOne u hu (by
      have he := hShear h
      rw [← huv,binaryTail_add_self] at he
      exact he)
  let i₀ : Fin m := ⟨0,by omega⟩
  let e₀ : BinaryTail m := Pi.single i₀ 1
  have he₀ : e₀ ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  obtain ⟨A,hA⟩ := exists_tail_transport (by omega) hu he₀
  let v₀ : BinaryTail m := (A : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ v
  have hv₀ : v₀ ≠ 0 := by
    intro hz
    apply hv
    apply tail_transport_injective A
    simpa only [Matrix.mulVec_zero] using hz
  have hv₀e : v₀ ≠ e₀ := fun he => huv (tail_transport_injective A (hA.trans he.symm))
  have h₀ : P e₀ v₀ := by simpa only [hA] using hRight A h
  obtain ⟨j,hj,hvj⟩ : ∃ j : Fin m, j ≠ i₀ ∧ v₀ j ≠ 0 := by
    by_contra! hn
    rcases (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) (v₀ i₀) with hi | hi
    · apply hv₀
      funext k
      by_cases hk : k=i₀
      · simpa [hk] using hi
      · exact hn k hk
    · apply hv₀e
      funext k
      by_cases hk : k=i₀
      · subst k
        simpa [e₀] using hi
      · simpa [e₀,Pi.single_eq_of_ne hk] using hn k hk
  obtain ⟨k,hk₀,hkj⟩ : ∃ k : Fin m, k ≠ i₀ ∧ k ≠ j := by
    let i₁ : Fin m := ⟨1,by omega⟩
    let i₂ : Fin m := ⟨2,by omega⟩
    by_cases hi : i₁=j
    · refine ⟨i₂,by simp [i₂,i₀],?_⟩
      rw [← hi]
      simp [i₂,i₁]
    · exact ⟨i₁,by simp [i₁,i₀],hi⟩
  let eₖ : BinaryTail m := Pi.single k 1
  let φ : BinaryTail m := Pi.single j 1
  have hφ₁ : φ ⬝ᵥ e₀ = 0 := by
    change Pi.single j (1 : ZMod 2) ⬝ᵥ e₀ = 0
    rw [_root_.single_dotProduct]
    simp [e₀,hj]
  have hφ₂ : φ ⬝ᵥ eₖ = 0 := by
    change Pi.single j (1 : ZMod 2) ⬝ᵥ eₖ = 0
    rw [_root_.single_dotProduct]
    simp [eₖ,hkj.symm]
  have hφ₃ : φ ⬝ᵥ v₀ = 1 := by
    change Pi.single j (1 : ZMod 2) ⬝ᵥ v₀ = 1
    rw [_root_.single_dotProduct,one_mul]
    exact ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hvj)
  let B := tv eₖ φ
  have hBe : (B : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ e₀ = e₀ := tv_mulVec_of_dotProduct_eq_zero hφ₁
  have hBv : (B : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ v₀ = v₀+eₖ := by
    change (↑(tv eₖ φ) : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ v₀ = _
    rw [tv_mulVec hφ₂,hφ₃,one_smul]
  let f : Fin 3 → BinaryTail m := ![v₀,e₀+v₀,v₀+eₖ]
  have hf (i : Fin 3) : P e₀ (f i) := by
    fin_cases i
    · exact h₀
    · exact hShear h₀
    · change P e₀ (v₀+eₖ)
      simpa only [hBe,hBv] using hRight B h₀
  have hEk : eₖ ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have hE : e₀ ≠ eₖ := by
    intro he
    have he' := congrFun he k
    simpa [e₀,eₖ,Pi.single_eq_of_ne hk₀] using he'
  have hfInj : Function.Injective f := by
    intro i l hEq
    fin_cases i <;> fin_cases l <;> simp_all [f,add_comm e₀ v₀,add_comm eₖ v₀,he₀,hEk,hE,Ne.symm hE]
  choose D hD using fun x : {u : BinaryTail m // u ≠ 0} =>
    exists_tail_transport (by omega) he₀ x.property
  let z (i : Fin 3 × {u : BinaryTail m // u ≠ 0}) :=
    rectangleRows i.2.val ((D i.2 : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ f i.1)
  refine ⟨z,?_,?_⟩
  · rintro ⟨i,x⟩ ⟨l,y⟩ he
    have hxy₀ := congrFun he (0 : Fin 2)
    change x.val = y.val at hxy₀
    have hxy : x=y := Subtype.ext hxy₀
    subst y
    have hil₀ := congrFun he (1 : Fin 2)
    change (↑(D x) : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ f i =
      (↑(D x) : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ f l at hil₀
    have hil : i=l := hfInj (tail_transport_injective (D x) hil₀)
    subst l
    rfl
  · rintro ⟨i,x⟩
    simpa only [P,z,hD] using hRight (D x) (hf i)

theorem degree_lower_binary_linear_rectangle [FiniteDimensional ℂ V]
    (hm : 3 ≤ m)
    (σ : SL(m+2,ZMod 2) →* Module.End ℂ V)
    (hσ : ∃ x : BinaryRectangle m, σ (slRectangle x) ≠ 1) :
    3*(2^m-1) ≤ finrank ℂ V := by
  classical
  obtain ⟨w,hw,hwW⟩ := exists_nonzero_rectangleWeight σ hσ
  obtain ⟨z,hz,hzW⟩ := exists_binary_rectangle_family hm σ w hw hwW
  choose v hv hW using hzW
  have hC (x y : BinaryRectangle m) : Commute (σ (slRectangle x)) (σ (slRectangle y)) := by
    show σ (slRectangle x)*σ (slRectangle y) = σ (slRectangle y)*σ (slRectangle x)
    rw [← map_mul,← map_mul,← slRectangle_add,← slRectangle_add,add_comm x y]
  have h := (linearIndependent_of_eigen (fun x => σ (slRectangle x)) hC
    (fun i => fun x => rectangleCharacter (z i) x)
    ((DFunLike.coe_injective.comp rectangleCharacter_injective).comp hz) v hW hv).fintype_card_le_finrank
  have hCard : Fintype.card {u : BinaryTail m // u ≠ 0} = 2^m-1 := by
    rw [Fintype.card_subtype_compl]
    simp [BinaryTail]
  simpa only [Fintype.card_prod,Fintype.card_fin,hCard] using h


open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives

/-- In a nondegenerate alternating invariant form every nonzero binary
rectangle weight has dimension at least two. All the characters have
order at most two, so each Fourier projection is its own form adjoint. -/
theorem degree_lower_binary_linear_rectangle_of_skew
    {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
    (hm : 3 ≤ m) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : SL(m+2,ZMod 2) →* G)
    (hσ : ∃ x : BinaryRectangle m,
      ((MultiplicityBellForms.representation ρ).comp β) (slRectangle x) ≠ 1)
    (B : MatUnit ι) (hSkew : (B : Mat ι).transpose = -(B : Mat ι))
    (hB : ∀ g, (ρ g).val*(B : Mat ι)*(ρ g).val.transpose = (B : Mat ι)) :
    6*(2^m-1) ≤ Fintype.card ι := by
  classical
  let σ := (MultiplicityBellForms.representation ρ).comp β
  let R := BinaryRectangle m
  let F := rectangleFourier σ
  let P (w : R) : Mat ι := (Fintype.card R : ℂ)⁻¹ •
    ∑ x : R, rectangleCharacter w x • (ρ (β (slRectangle x))).val
  have hP (w : R) : Matrix.toLin' (P w) = F w := by
    simp only [P,F,rectangleFourier,map_smul,map_sum]
    rfl
  have hAdj (w : R) : formAdjoint B (P w) = P w := by
    let u := matrixUnitHom ρ
    have ht (x : R) : (slRectangle x)⁻¹ = slRectangle x := by
      apply inv_eq_of_mul_eq_one_right
      rw [← slRectangle_add,rectangle_add_self,slRectangle_zero]
    have he (x : R) : formAdjoint B (ρ (β (slRectangle x))).val =
          (ρ (β (slRectangle x))).val := by
      change formAdjoint B (u (β (slRectangle x)) : Mat ι) = _
      rw [formAdjoint_representation u B hB,← map_inv β,ht]
      rfl
    simp only [P,map_smul,map_sum,he]
  let r (w : R) := finrank ℂ (F w).range
  have hrTrace (w : R) : LinearMap.trace ℂ (ι → ℂ) (F w) = (r w : ℂ) :=
    CFSG.DefectZeroSylow.trace_eq_finrank_range_of_mul_self (rectangleFourier_idempotent σ w)
  have hsum : ∑ w : R, r w = Fintype.card ι := by
    have hs := congrArg (LinearMap.trace ℂ (ι → ℂ)) (rectangleFourier_spec σ).1
    change LinearMap.trace ℂ (ι → ℂ) (∑ w : R, F w) = _ at hs
    rw [map_sum,LinearMap.trace_one,Module.finrank_fintype_fun_eq_card] at hs
    simp_rw [hrTrace] at hs
    exact_mod_cast hs
  have hrTwo (w : R) (hw : rectangleWeight σ w) : 2 ≤ r w := by
    have hn : F w ≠ 0 := rectangleFourier_ne_zero_of_weight σ hw
    have hPos : 0 < r w := by
      obtain ⟨v,hv⟩ : ∃ v : (ι → ℂ), F w v ≠ 0 := by
        by_contra! h
        exact hn (LinearMap.ext h)
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨F w v,LinearMap.mem_range_self _ _⟩,fun he => hv (congrArg Subtype.val he)⟩
    by_contra hlow
    have hOne : (P w).rank = 1 := by
      rw [Matrix.rank_eq_finrank_range_toLin (P w) (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι),
        Matrix.toLin_eq_toLin',hP]
      change r w = 1
      omega
    exact no_alternating_tensor_of_opposite_rank_one_weights B 1 (P w) (P w)
      hSkew (by simp) (by simp) (hAdj w) (by simp) hOne
  obtain ⟨w,hw,hwW⟩ := exists_nonzero_rectangleWeight σ hσ
  obtain ⟨z,hz,hzW⟩ := exists_binary_rectangle_family hm σ w hw hwW
  let J := Fin 3 × {u : BinaryTail m // u ≠ 0}
  have hCard : Fintype.card {u : BinaryTail m // u ≠ 0} = 2^m-1 := by
    rw [Fintype.card_subtype_compl]
    simp [BinaryTail]
  calc
    6*(2^m-1) = ∑ _i : J, (2:ℕ) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,hCard,nsmul_eq_mul,Nat.cast_id]
      ring
    _ ≤ ∑ i : J, r (z i) := Finset.sum_le_sum fun i _ => hrTwo (z i) (hzW i)
    _ = ∑ w ∈ (Finset.univ : Finset J).image z, r w := by
      rw [Finset.sum_image (fun _ _ _ _ h => hz h)]
    _ ≤ ∑ w : R, r w := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = Fintype.card ι := hsum

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
