import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryLineGeometry
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPointProjection

/-! The quadratic identity of the actual unitary polar-space matrix. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 300000

variable {K : Type} [Field K] {r ε : ℕ}

def unitaryLineIncidence (h : UnitaryFieldData 2 1 K) (r ε : ℕ) :
    Matrix (UnitaryLines h r ε) (UnitaryLines h r ε) ℂ :=
  fun L M => by classical exact if LineOrth h L M then 1 else 0

def unitaryLineParameter (r ε : ℕ) : ℂ := (-2 : ℂ) ^ (2*r+ε-2)

private theorem unitary_pow_product (m : ℕ) (hm : 1 ≤ m) :
    ((2:ℂ)^m - (-1)^m) * ((2:ℂ)^(m-1) - (-1)^(m-1)) =
      (((-2:ℂ)^m)^2 + (-2:ℂ)^m - 2)/2 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
  have hs : ((-1:ℂ)^j)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [show (-2:ℂ) = -1*2 by norm_num]
  simp only [mul_pow, pow_succ, Nat.add_sub_cancel]
  linear_combination (-2*((2:ℂ)^j)^2-1)*hs

@[simp] theorem unitaryLineIncidence_diag (h : UnitaryFieldData 2 1 K)
    (L : UnitaryLines h r ε) : unitaryLineIncidence h r ε L L = 1 := by
  simp [unitaryLineIncidence, lineOrth_self h L]

theorem unitaryLineIncidence_comm (h : UnitaryFieldData 2 1 K)
    (L M : UnitaryLines h r ε) : unitaryLineIncidence h r ε L M = unitaryLineIncidence h r ε M L := by
  classical
  by_cases hm : LineOrth h L M
  · simp only [unitaryLineIncidence, ite_eq_left hm, ite_eq_left ((unitary_lineOrth_comm h L M).mp hm)]
  · simp only [unitaryLineIncidence, ite_eq_right hm, ite_eq_right (fun hs => hm ((unitary_lineOrth_comm h L M).mpr hs))]

theorem unitaryLineIncidence_smul (h : UnitaryFieldData 2 1 K)
    (g : hypSU h r ε) (L M : UnitaryLines h r ε) :
    unitaryLineIncidence h r ε (g • L) (g • M) = unitaryLineIncidence h r ε L M := by
  have hg : LineOrth h (g • L) (g • M) ↔ LineOrth h L M := subOrtho_smul_iff h g L M
  classical
  by_cases hm : LineOrth h L M
  · simp only [unitaryLineIncidence, ite_eq_left hm, ite_eq_left (hg.mpr hm)]
  · simp only [unitaryLineIncidence, ite_eq_right hm, ite_eq_right (fun hs => hm (hg.mp hs))]

theorem unitaryLines_card_eq (h : UnitaryFieldData 2 1 K) (hr : 2 ≤ r) :
    (Nat.card (UnitaryLines h r ε) : ℂ) =
      (16*(unitaryLineParameter r ε)^2 + 4*unitaryLineParameter r ε - 2)/6 := by
  have hZ := card_hypLines (r := r) (ε := ε) h (by omega)
  norm_num at hZ
  have hC : (Nat.card (UnitaryLines h r ε):ℂ)*3 =
      ((2:ℂ)^(2*r+ε)-(-1)^(2*r+ε)) * ((2:ℂ)^(2*r+ε-1)-(-1)^(2*r+ε-1)) := by
    exact_mod_cast hZ
  rw [unitary_pow_product _ (by omega)] at hC
  have hv : (-2:ℂ)^(2*r+ε) = 4*unitaryLineParameter r ε := by
    conv_lhs => rw [show 2*r+ε = (2*r+ε-2)+2 by omega, pow_add]
    simp only [unitaryLineParameter]
    ring
  rw [hv] at hC
  linear_combination hC / 3

theorem unitaryLines_card_orth_distinct (h : UnitaryFieldData 2 1 K) (hr : 2 ≤ r)
    (L : UnitaryLines h r ε) :
    (Nat.card {M : UnitaryLines h r ε // M ≠ L ∧ LineOrth h L M} : ℂ) =
      4*((unitaryLineParameter r ε)^2 + unitaryLineParameter r ε - 2)/6 := by
  have hZ := card_orth_hypLines h hr L
  simp only [show 2*r+ε-2-1 = 2*r+ε-3 by omega] at hZ
  norm_num at hZ
  have hC : (Nat.card {M : UnitaryLines h r ε // M ≠ L ∧ LineOrth h L M}:ℂ)*3 =
      4*(((2:ℂ)^(2*r+ε-2)-(-1)^(2*r+ε-2)) * ((2:ℂ)^(2*r+ε-3)-(-1)^(2*r+ε-3))) := by
    exact_mod_cast hZ
  rw [← show 2*r+ε-2-1 = 2*r+ε-3 by omega, unitary_pow_product _ (by omega)] at hC
  unfold unitaryLineParameter
  linear_combination hC / 3

theorem unitaryLines_card_orth (h : UnitaryFieldData 2 1 K) (hr : 2 ≤ r)
    (L : UnitaryLines h r ε) :
    (Nat.card {M : UnitaryLines h r ε // LineOrth h L M} : ℂ) =
      1 + 4*((unitaryLineParameter r ε)^2 + unitaryLineParameter r ε - 2)/6 := by
  let _ : Finite K := h.finite
  rw [card_subtype_eq_card_ne_add_one (lineOrth_self h L), Nat.cast_add, Nat.cast_one,
    unitaryLines_card_orth_distinct h hr L, add_comm]

private theorem sum_indicator_natCard {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] :
    (∑ i, if p i then (1 : ℂ) else 0) = Nat.card {i // p i} := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card]
  exact_mod_cast (Fintype.card_of_subtype (Finset.univ.filter p) (by simp)).symm

variable (h : UnitaryFieldData 2 1 K) [Fintype (UnitaryLines h r ε)]

theorem unitaryLineIncidence_sum_row (hr : 2 ≤ r) (L : UnitaryLines h r ε) :
    ∑ M, unitaryLineIncidence h r ε L M =
      1 + 4*((unitaryLineParameter r ε)^2 + unitaryLineParameter r ε - 2)/6 := by
  classical
  simp only [unitaryLineIncidence, sum_indicator_natCard, unitaryLines_card_orth h hr L]

theorem unitaryLineIncidence_sum_col (hr : 2 ≤ r) (M : UnitaryLines h r ε) :
    ∑ L, unitaryLineIncidence h r ε L M =
      1 + 4*((unitaryLineParameter r ε)^2 + unitaryLineParameter r ε - 2)/6 := by
  calc
    ∑ L, unitaryLineIncidence h r ε L M = ∑ L, unitaryLineIncidence h r ε M L :=
      Finset.sum_congr rfl fun L _ => unitaryLineIncidence_comm h L M
    _ = _ := unitaryLineIncidence_sum_row h hr M

theorem unitaryLineIncidence_sq_apply_smul (g : hypSU h r ε) (L M : UnitaryLines h r ε) :
    (unitaryLineIncidence h r ε * unitaryLineIncidence h r ε) (g • L) (g • M) =
      (unitaryLineIncidence h r ε * unitaryLineIncidence h r ε) L M := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let f := fun T : UnitaryLines h r ε =>
    unitaryLineIncidence h r ε (g • L) T * unitaryLineIncidence h r ε T (g • M)
  calc
    ∑ T, f T = ∑ T, f (g • T) := (Equiv.sum_comp (MulAction.toPerm g) f).symm
    _ = _ := Finset.sum_congr rfl fun T _ => by simp only [f, unitaryLineIncidence_smul]

private theorem unitaryLineIncidence_sq_diag (hr : 2 ≤ r) (L : UnitaryLines h r ε) :
    (unitaryLineIncidence h r ε * unitaryLineIncidence h r ε) L L =
      1 + 4*((unitaryLineParameter r ε)^2 + unitaryLineParameter r ε - 2)/6 := by
  rw [Matrix.mul_apply, ← unitaryLineIncidence_sum_row h hr L]
  apply Finset.sum_congr rfl
  intro T _
  rw [unitaryLineIncidence_comm h T L]
  unfold unitaryLineIncidence
  split <;> simp

private theorem unitaryLineIncidence_sq_of_not_orth (hr : 2 ≤ r)
    {L M : UnitaryLines h r ε} (hLM : ¬ LineOrth h L M) :
    (unitaryLineIncidence h r ε * unitaryLineIncidence h r ε) L M =
      ((unitaryLineParameter r ε)^2 + unitaryLineParameter r ε - 2)/6 := by
  classical
  have hoff (T : UnitaryLines h r ε) :
      unitaryLineIncidence h r ε L T * unitaryLineIncidence h r ε T M =
        if LineOrth h L T ∧ LineOrth h T M then (1 : ℂ) else 0 := by
    unfold unitaryLineIncidence
    by_cases h₁ : LineOrth h L T <;> by_cases h₂ : LineOrth h T M <;> simp [h₁, h₂]
  rw [Matrix.mul_apply]
  simp only [hoff, sum_indicator_natCard]
  have hZ := unitaryLines_card_common_of_not_orth h hr hLM
  have hC : (Nat.card {T : UnitaryLines h r ε // LineOrth h L T ∧ LineOrth h T M}:ℂ)*3 =
      ((2:ℂ)^(2*r+ε-2)-(-1)^(2*r+ε-2)) * ((2:ℂ)^(2*r+ε-3)-(-1)^(2*r+ε-3)) := by
    exact_mod_cast hZ
  rw [← show 2*r+ε-2-1 = 2*r+ε-3 by omega, unitary_pow_product _ (by omega)] at hC
  unfold unitaryLineParameter
  linear_combination hC / 3

theorem unitaryLineIncidence_mul_allOnes (hr : 2 ≤ r) :
    unitaryLineIncidence h r ε * rankThreeAllOnes (UnitaryLines h r ε) =
      (1 + 4*((unitaryLineParameter r ε)^2 + unitaryLineParameter r ε - 2)/6) •
        rankThreeAllOnes (UnitaryLines h r ε) := by
  ext L M
  simpa [Matrix.mul_apply, rankThreeAllOnes] using unitaryLineIncidence_sum_row h hr L

theorem unitaryLineIncidence_allOnes_mul (hr : 2 ≤ r) :
    rankThreeAllOnes (UnitaryLines h r ε) * unitaryLineIncidence h r ε =
      (1 + 4*((unitaryLineParameter r ε)^2 + unitaryLineParameter r ε - 2)/6) •
        rankThreeAllOnes (UnitaryLines h r ε) := by
  ext L M
  simpa [Matrix.mul_apply, rankThreeAllOnes] using unitaryLineIncidence_sum_col h hr M

theorem unitaryLineIncidence_sq [DecidableEq (UnitaryLines h r ε)] (hr : 2 ≤ r) :
    unitaryLineIncidence h r ε * unitaryLineIncidence h r ε =
      ((unitaryLineParameter r ε)^2/2) • 1 +
        (unitaryLineParameter r ε/2) • unitaryLineIncidence h r ε +
        (((unitaryLineParameter r ε)^2 + unitaryLineParameter r ε - 2)/6) •
          rankThreeAllOnes (UnitaryLines h r ε) := by
  classical
  let X := UnitaryLines h r ε
  let A : Matrix X X ℂ := unitaryLineIncidence h r ε
  let x := unitaryLineParameter r ε
  let c := (x^2+x-2)/6
  let k := 1+4*c
  let v := (Fintype.card X : ℂ)
  let J := rankThreeAllOnes X
  have hv : v = (16*x^2+4*x-2)/6 := by
    dsimp only [v,X,x]
    rw [← Nat.card_eq_fintype_card]
    exact unitaryLines_card_eq h hr
  have hk : k = x^2/2+x/2+c := by dsimp only [k,c]; ring
  have hk' : k = 1+4*(x^2+x-2)/6 := by dsimp only [k,c]; ring
  have hrows (L : X) : ∑ T, A L T = k := by
    rw [hk']
    exact unitaryLineIncidence_sum_row h hr L
  have hdiag (L : X) : (A*A) L L = k := by
    rw [hk']
    exact unitaryLineIncidence_sq_diag h hr L
  have hoff (L M : X) (hne : ¬ LineOrth h L M) : (A*A) L M = c :=
    unitaryLineIncidence_sq_of_not_orth h hr hne
  have hrowSq (L : X) : ∑ T, (A*A) L T = k*k := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrows, ← Finset.sum_mul, hrows]
  change A*A = (x^2/2) • 1 + (x/2) • A + c • J
  ext L M
  by_cases he : L = M
  · subst M
    simpa only [hdiag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, ite_true, A, unitaryLineIncidence_diag, J, rankThreeAllOnes, mul_one] using hk
  by_cases hom : LineOrth h L M
  · let d := (A*A) L M
    have hentries (T : X) :
        (A*A) L T = ((k-d) • (1 : Matrix X X ℂ) + (d-c) • A + c • J) L T := by
      by_cases ht : T = L
      · subst T
        rw [hdiag]
        simp [A, J, rankThreeAllOnes]
      · by_cases horth : LineOrth h L T
        · obtain ⟨g, hgL, hgM⟩ := (hyp_pair_orbits h he (Ne.symm ht)).2
            (iff_of_true hom horth)
          have hsame : (A*A) L T = d := by
            have heq := unitaryLineIncidence_sq_apply_smul h g L M
            rwa [hgL, hgM] at heq
          rw [hsame]
          simp [Ne.symm ht, A, unitaryLineIncidence, horth, J, rankThreeAllOnes]
        · rw [hoff L T horth]
          simp [Ne.symm ht, A, unitaryLineIncidence, horth, J, rankThreeAllOnes]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun T _ => hentries T
    simp only [hrowSq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hrows] at hsum
    have hI : ∑ T : X, (1 : Matrix X X ℂ) L T = 1 := by simp [Matrix.one_apply]
    have hJ : ∑ T : X, J L T = v := by simp [J, rankThreeAllOnes, v]
    rw [hI, hJ, mul_one] at hsum
    have hgood : k*k = (k-(c+x/2)) + ((c+x/2)-c)*k + c*v := by
      rw [hv]
      dsimp only [k,c]
      ring
    have hn : k-1 ≠ 0 := by
      have hc : Nat.card {T : X // T ≠ L ∧ LineOrth h L T} ≠ 0 := by
        let _ : Nonempty {T : X // T ≠ L ∧ LineOrth h L T} := ⟨⟨M,Ne.symm he,hom⟩⟩
        exact Nat.card_pos.ne'
      have hc' : (Nat.card {T : X // T ≠ L ∧ LineOrth h L T} : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hc
      rw [unitaryLines_card_orth_distinct h hr L] at hc'
      exact fun hz => hc' (by
        dsimp only [k,c] at hz
        dsimp only [x] at hz
        linear_combination hz)
    have hd0 : d = c+x/2 := by
      have hD : (k-1)*(d-(c+x/2)) = 0 := by linear_combination hgood - hsum
      exact sub_eq_zero.mp ((mul_eq_zero.mp hD).resolve_left hn)
    change d = _
    rw [hd0]
    simp [he, A, unitaryLineIncidence, hom, J, rankThreeAllOnes, add_comm]
  · rw [hoff L M hom]
    simp [he, A, unitaryLineIncidence, hom, J, rankThreeAllOnes]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
