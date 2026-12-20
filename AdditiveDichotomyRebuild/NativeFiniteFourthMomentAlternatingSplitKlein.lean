import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingTripleOperators
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! A genuine alternating representation has a fixed vector for a
3-cycle: its normal Klein four group gives a matrix averaging identity. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv Equiv.Perm NativeResidualAlmostSimple
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives FiniteMomentCommutant
open NativePauliMomentOrbits

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem viaEmbeddingHom_swap {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (a b : α) :
    viaEmbeddingHom e (swap a b) = swap (e a) (e b) := by
  ext y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x,rfl⟩ := hy
    rw [viaEmbeddingHom_apply,viaEmbedding_apply]
    by_cases h₁ : x = a
    · subst x
      simp
    by_cases h₂ : x = b
    · subst x
      simp
    · rw [swap_apply_of_ne_of_ne h₁ h₂,
        swap_apply_of_ne_of_ne (fun h => h₁ (e.injective h)) (fun h => h₂ (e.injective h))]
  · rw [viaEmbeddingHom_apply,viaEmbedding_apply_of_notMem _ _ _ hy,
      swap_apply_of_ne_of_ne (fun h => hy ⟨a,h.symm⟩) (fun h => hy ⟨b,h.symm⟩)]

private def doubleSwap {n : ℕ} (e : Fin 4 ↪ Fin n)
    {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d) : AltGroup n :=
  ⟨viaEmbeddingHom e (swap a b * swap c d), by
    rw [map_mul,viaEmbeddingHom_swap,viaEmbeddingHom_swap,mem_alternatingGroup,
      Perm.sign_mul,sign_swap (e.injective.ne hab),sign_swap (e.injective.ne hcd)]
    rfl⟩

set_option maxRecDepth 4000 in
private theorem standard_alt_klein {n : ℕ} (hn : 4 ≤ n) :
    ∃ (x : AlternatingThreeCycles n) (a b c : AltGroup n),
      a ≠ 1 ∧ a*a = 1 ∧ b*b = 1 ∧ c*c = 1 ∧
      a*b = c ∧ b*c = a ∧ c*a = b ∧
      x.val * a = b * x.val ∧ x.val * b = c * x.val ∧ x.val * c = a * x.val := by
  let e := Fin.castLEEmb hn
  let a := doubleSwap e (a := 0) (b := 1) (c := 2) (d := 3) (by decide) (by decide)
  let b := doubleSwap e (a := 1) (b := 2) (c := 0) (d := 3) (by decide) (by decide)
  let c := doubleSwap e (a := 0) (b := 2) (c := 1) (d := 3) (by decide) (by decide)
  let x₀ := doubleSwap e (a := 0) (b := 2) (c := 0) (d := 1) (by decide) (by decide)
  let x : AlternatingThreeCycles n := ⟨x₀, by
    change (viaEmbeddingHom e (swap (0:Fin 4) 2 * swap 0 1)).IsThreeCycle
    rw [map_mul,viaEmbeddingHom_swap,viaEmbeddingHom_swap]
    exact isThreeCycle_swap_mul_swap_same (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide))⟩
  refine ⟨x,a,b,c,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    have he : viaEmbeddingHom e (swap (0:Fin 4) 1 * swap 2 3) = 1 := congrArg Subtype.val h
    rw [← (viaEmbeddingHom e).map_one] at he
    exact (by decide : swap (0:Fin 4) 1 * swap 2 3 ≠ 1) (viaEmbeddingHom_injective e he)
  all_goals apply Subtype.ext
  all_goals
    dsimp only [x,x₀,a,b,c,doubleSwap,Subgroup.coe_mul,Subgroup.coe_one]
    simp only [← (viaEmbeddingHom e).map_mul, ← (viaEmbeddingHom e).map_one]
    apply congrArg (viaEmbeddingHom e)
    decide

private theorem klein_average_id {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (X A B C : Mat ι) (ha : A*A = 1) (hb : B*B = 1) (hc : C*C = 1)
    (hab : A*B = C) (hbc : B*C = A) (hca : C*A = B)
    (hxa : X*A = B*X) (hxb : X*B = C*X) (hxc : X*C = A*X)
    (hx : X + X^2 = -1) : A = 1 := by
  have hcb : C*B = A := by
    calc
      C*B = (A*B)*B := by rw [hab]
      _ = A := by rw [mul_assoc,hb,mul_one]
  have hac : A*C = B := by
    calc
      A*C = A*(A*B) := by rw [hab]
      _ = B := by rw [← mul_assoc,ha,one_mul]
  have hba : B*A = C := by
    calc
      B*A = B*(B*C) := by rw [hbc]
      _ = C := by rw [← mul_assoc,hb,one_mul]
  have h (P Q R : Mat ι) (hp : P*P = 1) (hpq : P*Q = R) (hpr : P*R = Q)
      (hxp : X*P = Q*X) (hxq : X*Q = R*X) :
      R*X+Q*X^2 = -1 := by
    calc
      R*X+Q*X^2 = P*(X+X^2)*P := by
        have hsq : X^2*P = R*X^2 := by
          rw [pow_two,mul_assoc,hxp,← mul_assoc,hxq,mul_assoc]
        rw [mul_add,add_mul,mul_assoc P X P,mul_assoc P (X^2) P,hxp,hsq,
          ← mul_assoc P Q X,← mul_assoc P R (X^2),hpq,hpr]
      _ = -1 := by rw [hx,mul_neg,mul_one,neg_mul,hp]
  have hsum : A+B+C = (3:ℂ) • (1 : Mat ι) := by
    have h₁ := h A B C ha hab hac hxa hxb
    have h₂ := h B C A hb hbc hba hxb hxc
    have h₃ := h C A B hc hca hcb hxc hxa
    have h₄ : (A+B+C)*(X+X^2) = -((3:ℂ) • (1 : Mat ι)) := by
      calc
        _ = (C*X+B*X^2) + (A*X+C*X^2) + (B*X+A*X^2) := by
          simp only [mul_add,add_mul]
          abel
        _ = _ := by rw [h₁,h₂,h₃]; module
    rw [hx,mul_neg,mul_one,neg_inj] at h₄
    exact h₄
  have hstab : A*(A+B+C) = 1+A+B+C-A := by
    rw [mul_add,mul_add,ha,hab,hac]
    abel
  rw [hsum,Matrix.mul_smul,mul_one] at hstab
  have hAB : B+C = (3:ℂ) • (1 : Mat ι) - A := by
    calc
      B+C = (A+B+C)-A := by abel
      _ = _ := by rw [hsum]
  have hstab' : (3:ℂ) • A = (4:ℂ) • (1 : Mat ι) - A := by
    calc
      (3:ℂ) • A = 1 + (B+C) := by rw [hstab]; abel
      _ = _ := by rw [hAB]; module
  have hscalar : (4:ℂ) • A = (4:ℂ) • (1 : Mat ι) := by
    calc
      (4:ℂ) • A = (3:ℂ) • A + A := by module
      _ = _ := by rw [hstab',sub_add_cancel]

  exact (smul_right_inj (by norm_num : (4:ℂ) ≠ 0)).mp hscalar

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A : AlmostSimpleData (G ⧸ Subgroup.center G)} {n : ℕ} {e : A.simpleSubgroup ≃* AltGroup n}

theorem alternatingCycleTracelessPlus_ne_zero_of_split
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hn : 5 ≤ n) (hf : Function.Injective ρ) (y : AlternatingThreeCycles n) :
    alternatingCycleTracelessPlus s ρ y ≠ 0 := by
  obtain ⟨x,a,b,c,ha1,ha,hb,hc,hab,hbc,hca,hxa,hxb,hxc⟩ := standard_alt_klein (by omega : 4 ≤ n)
  let u := (matrixUnitHom ρ).comp s.lift
  have hzero : alternatingCycleTracelessPlus s ρ x ≠ 0 := by
    intro h
    let X : Mat ι := (u x.val).val
    let P : Mat ι := (u a).val
    let Q : Mat ι := (u b).val
    let R : Mat ι := (u c).val
    let z := Matrix.trace (alternatingCyclePlus s ρ x) / (Fintype.card ι : ℂ)
    have ho : orderOf x.val = 3 := by
      rw [← orderOf_injective (AltGroup n).subtype Subtype.val_injective]
      exact x.property.orderOf
    have hcube : x.val^3 = 1 := ho ▸ pow_orderOf_eq_one x.val
    have hpow : x.val⁻¹ = x.val^2 := by
      apply inv_eq_of_mul_eq_one_right
      rwa [← pow_succ']
    have hXu : (u x.val⁻¹ : Mat ι) = X^2 := by
      simp only [hpow,map_pow,Units.val_pow_eq_pow_val,X]
    have hX : X^3 = 1 := by
      simpa only [X,map_pow,map_one,Units.val_pow_eq_pow_val,Units.val_one]
        using congrArg (fun a : AltGroup n => (u a : Mat ι)) hcube
    have him : Function.Injective (fun a : AltGroup n => (u a : Mat ι)) := by
      intro p q hpq
      exact s.lift_injective (hf (Subtype.ext hpq))
    have hx1 : X ≠ 1 := by
      intro hx
      apply x.property.ne_one
      have he : x.val = 1 := him (by simpa only [map_one,Units.val_one] using hx)
      exact congrArg (fun a : AltGroup n => a.val) he
    have hz : X + X^2 = z • (1 : Mat ι) := by
      have he := congrArg Subtype.val h
      change X+(u x.val⁻¹ : Mat ι)-z • 1 = 0 at he
      rw [hXu] at he
      exact sub_eq_zero.mp he
    have hh : (X+X^2+1)*(X-1)=0 := by
      calc
        _ = X^3-1 := by noncomm_ring
        _ = 0 := by rw [hX,sub_self]
    have he : z • (1 : Mat ι)+1 = (z+1) • (1 : Mat ι) := by rw [add_smul,one_smul]
    rw [hz,he,Matrix.smul_mul,Matrix.one_mul] at hh
    have hz' : z = -1 :=
      eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hx1))
    have hXm : X+X^2 = -1 := by simpa only [hz',neg_one_smul] using hz
    have hm (p q r t : AltGroup n) (h : p*q = r*t) :
        (u p : Mat ι)*(u q : Mat ι) = (u r : Mat ι)*(u t : Mat ι) := by
      simpa only [map_mul,Units.val_mul] using congrArg (fun a : AltGroup n => (u a : Mat ι)) h
    have hm1 (p q : AltGroup n) (h : p*q = 1) : (u p : Mat ι)*(u q : Mat ι) = 1 := by
      simpa only [map_mul,map_one,Units.val_mul,Units.val_one] using
        congrArg (fun a : AltGroup n => (u a : Mat ι)) h
    have hmProd (p q r : AltGroup n) (h : p*q = r) :
        (u p : Mat ι)*(u q : Mat ι) = (u r : Mat ι) := by
      simpa only [map_mul,Units.val_mul] using congrArg (fun a : AltGroup n => (u a : Mat ι)) h
    have hp : P = 1 := klein_average_id X P Q R (hm1 a a ha) (hm1 b b hb) (hm1 c c hc)
      (hmProd a b c hab) (hmProd b c a hbc) (hmProd c a b hca)
      (hm x.val a b x.val hxa) (hm x.val b c x.val hxb) (hm x.val c a x.val hxc) hXm
    exact ha1 (him (by simpa only [map_one,Units.val_one] using hp))
  obtain ⟨g,hg⟩ := isConj_iff.mp
    (alternatingGroup.isThreeCycle_isConj (by simpa only [Nat.card_fin] using hn) y.property x.property)
  have hC : y.conjugate (s.conjugation (s.lift g)) = x := by
    apply Subtype.ext
    change MulAut.conjNormal (H := AltGroup n) (s.conjugation (s.lift g)) y.val = x.val
    rw [s.conjugation_lift,MulAut.conjNormal_val,MulAut.conj_apply]
    exact hg
  intro h
  have he := alternatingCyclePlus_conjugate s ρ (s.lift g) y
  rw [hC] at he
  have hscalar := congrArg Subtype.val h
  change alternatingCyclePlus s ρ y -
    (Matrix.trace (alternatingCyclePlus s ρ y) / (Fintype.card ι : ℂ)) • 1 = 0 at hscalar
  have hs := sub_eq_zero.mp hscalar
  let w := Matrix.trace (alternatingCyclePlus s ρ y) / (Fintype.card ι : ℂ)
  have hsm : alternatingCyclePlus s ρ x = w • 1 := by
    rw [hs,map_smul] at he
    have h1 : conjugationRepresentation (matrixUnitHom ρ) (s.lift g) 1 = (1 : Mat ι) := by
      change (matrixUnitHom ρ (s.lift g) : Mat ι) * 1 * (↑((matrixUnitHom ρ (s.lift g))⁻¹) : Mat ι) = 1
      rw [mul_one]
      exact (matrixUnitHom ρ (s.lift g)).val_inv
    rw [h1] at he
    exact he.symm
  apply hzero
  apply Subtype.ext
  change alternatingCyclePlus s ρ x -
    (Matrix.trace (alternatingCyclePlus s ρ x) / (Fintype.card ι : ℂ)) • 1 = 0
  rw [hsm,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),sub_self]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
