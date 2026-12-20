import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherCommonPerp
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherTrace
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPointProjectorMap

/-! The unequal eigenvalues of the unitary isotropic-point incidence matrix. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open Matrix Module Representation
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {p f r ε : ℕ} {F : Type} [Field F] (h : UnitaryFieldData p f F)
local notation "I" => hypIsotropicLines h r ε

def polarIncidence : Matrix I I ℂ := by
  classical
  exact fun i j => if LineOrth h i j then 1 else 0

private theorem lineOrth_swap (i j : I) : LineOrth h i j ↔ LineOrth h j i := by
  have hB := hypForm_isSymm h (r := r) (ε := ε)
  constructor <;> intro he x hx y hy
  all_goals rw [← hB.eq y x,he y hy x hx,map_zero]

theorem polarIncidence_swap (i j : I) : polarIncidence h i j = polarIncidence h j i := by
  classical
  simp only [polarIncidence,lineOrth_swap h i j]

private theorem polarIncidence_smul (g : hypSU h r ε) (i j : I) :
    polarIncidence h (g • i) (g • j) = polarIncidence h i j := by
  classical
  have he : LineOrth h (g • i) (g • j) ↔ LineOrth h i j :=
    subOrtho_smul_iff h g i.val j.val
  simp [polarIncidence,he]

private theorem sum_indicator_card {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : ℂ) else 0) = Nat.card {x // p x} := by
  rw [Finset.sum_boole,Nat.card_eq_fintype_card]
  exact_mod_cast (Fintype.card_of_subtype (Finset.univ.filter p) (by simp)).symm

theorem polarIncidence_sum_row [Fintype I] (hr : 2 ≤ r) (i : I) :
    ∑ j, polarIncidence h i j = (Fintype.card I : ℂ)-(p^f : ℂ)^(2*(2*r+ε)-3) := by
  classical
  have hcard := Nat.card_congr (Equiv.sumCompl (fun j : I => LineOrth h i j))
  rw [Nat.card_sum,card_not_orth_hypLines h hr] at hcard
  have he : (Fintype.card I : ℂ) = (Nat.card {j : I // LineOrth h i j} : ℂ) +
      (p^f : ℂ)^(2*(2*r+ε)-3) := by
    have hnat : Fintype.card I = Nat.card {j : I // LineOrth h i j} +
        (p^f)^(2*(2*r+ε)-3) := by
      simpa only [Nat.card_eq_fintype_card] using hcard.symm
    exact_mod_cast hnat
  simp only [polarIncidence,sum_indicator_card]
  linear_combination -he

private theorem polarIncidence_mul_entry [Fintype I] (i j : I) :
    (polarIncidence (r := r) (ε := ε) h * polarIncidence (r := r) (ε := ε) h) i j =
      Nat.card {u : I // LineOrth h i u ∧ LineOrth h j u} := by
  classical
  rw [Matrix.mul_apply,← sum_indicator_card]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [polarIncidence_swap h u j]
  simp only [polarIncidence]
  by_cases h₁ : LineOrth h i u <;> by_cases h₂ : LineOrth h j u <;> simp [h₁,h₂]

private theorem polarIncidence_sq_smul [Fintype I] (g : hypSU h r ε) (i j : I) :
    (polarIncidence (r := r) (ε := ε) h * polarIncidence (r := r) (ε := ε) h) (g • i) (g • j) =
      (polarIncidence (r := r) (ε := ε) h * polarIncidence (r := r) (ε := ε) h) i j := by
  rw [Matrix.mul_apply,Matrix.mul_apply,
    ← ((MulAction.toPerm g : Equiv.Perm I).bijective.sum_comp
      (fun x : I => polarIncidence h (g • i) x * polarIncidence h x (g • j)))]
  simp only [MulAction.toPerm_apply,polarIncidence_smul]

/-- The field-three incidence has eigenvalues (e a) and (-e a/3) on
augmentation, where (a=3^{n-2}), (e=(-1)^n). -/
theorem polarIncidence_field_three [Fintype I] [Nonempty I] (hr : 2 ≤ r) (hq : p^f=3) :
    let n := 2*r+ε
    let a := (3 : ℂ)^(n-2)
    let e := (-1 : ℂ)^n
    let N := (Fintype.card I : ℂ)
    let k := N-3*a^2
    let b := (a-e)*(a/3+e)/8
    let A : Matrix I I ℂ := polarIncidence (r := r) (ε := ε) h
    (8*N=27*a^2+6*e*a-1) ∧
    (A*rankThreeAllOnes I = k • rankThreeAllOnes I) ∧
    (rankThreeAllOnes I*A = k • rankThreeAllOnes I) ∧
    (A*A=(a^2/3) • 1+(2*e*a/3) • A+b • rankThreeAllOnes I) ∧
    (∃ i j, i≠j ∧ A i j=1) ∧ (∃ i j, i≠j ∧ A i j=0) := by
  classical
  let n := 2*r+ε
  let a := (3 : ℂ)^(n-2)
  let e := (-1 : ℂ)^n
  let N := (Fintype.card I : ℂ)
  let k := N-3*a^2
  let b := (a-e)*(a/3+e)/8
  let A : Matrix I I ℂ := polarIncidence (r := r) (ε := ε) h
  let J := rankThreeAllOnes I
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hpv : (p^f : ℂ) = 3 := by exact_mod_cast hq
  have he2 : e^2=1 := by dsimp [e]; rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have hs1 : (-1 : ℂ)^(n-1) = -e := by
    dsimp [e]
    conv_rhs => rw [show n=n-1+1 by omega,pow_succ]
    ring
  have hs2 : (-1 : ℂ)^(n-2) = e := by
    dsimp [e]
    conv_rhs => rw [show n=n-2+2 by omega,pow_add]
    ring
  have hs3 : (-1 : ℂ)^(n-3) = -e := by
    conv_rhs => rw [← hs1,show n-1=n-3+2 by omega,pow_add]
    ring
  have ha1 : (3 : ℂ)^(n-1) = 3*a := by
    dsimp [a]
    conv_lhs => rw [show n-1=n-2+1 by omega,pow_succ]
    ring
  have ha2 : (3 : ℂ)^n = 9*a := by
    dsimp [a]
    conv_lhs => rw [show n=n-2+2 by omega,pow_add]
    ring
  have ha3 : (3 : ℂ)^(n-3)=a/3 := by
    dsimp [a]
    conv_rhs => rw [show n-2=n-3+1 by omega,pow_succ]
    ring
  have haN : 8*N=27*a^2+6*e*a-1 := by
    have hc := card_hypLines h (r := r) (ε := ε) (by omega)
    rw [hq,Nat.card_eq_fintype_card] at hc
    have hcc : N*(3^2-1) = ((3 : ℂ)^n-(-1)^n)*
        ((3 : ℂ)^(n-1)-(-1)^(n-1)) := by
      dsimp only [N,n]
      exact_mod_cast hc
    rw [ha2,ha1,hs1] at hcc
    linear_combination hcc-he2
  have hrow (i : I) : ∑ j, A i j=k := by
    have hc := polarIncidence_sum_row h hr i
    rw [hpv,show 2*(2*r+ε)-3=2*(n-2)+1 by dsimp [n]; omega,pow_succ,
      Nat.mul_comm 2 (n-2),pow_mul] at hc
    change ∑ j, A i j = N-a^2*3 at hc
    simpa [k,mul_comm] using hc
  have hAJ : A*J=k • J := by
    ext i j
    simpa [Matrix.mul_apply,J,rankThreeAllOnes] using hrow i
  have hJA : J*A=k • J := by
    ext i j
    have hcol : (∑ x : I, A x j)=k := by
      calc
        _ = ∑ x : I, A j x := Finset.sum_congr rfl fun x _ => polarIncidence_swap h x j
        _ = k := hrow j
    simpa [Matrix.mul_apply,J,rankThreeAllOnes] using hcol
  have hnon (i : I) : ∃ j : I, ¬ LineOrth h i j := by
    have hc := card_not_orth_hypLines h hr i
    rw [hq] at hc
    exact ((Nat.card_pos_iff.mp (show 0 < Nat.card {j : I // ¬ LineOrth h i j} by rw [hc]; positivity)).1.elim
      fun j => ⟨j.val,j.property⟩)
  have hnonEntry {i j : I} (hij : ¬ LineOrth h i j) : (A*A) i j=b := by
    have hc := card_common_perp_of_not_orth h hr hij
    rw [hq] at hc
    rw [polarIncidence_mul_entry]
    have heC : (Nat.card {u : I // LineOrth h i u ∧ LineOrth h j u} : ℂ)*(3^2-1) =
        ((3 : ℂ)^(n-2)-(-1)^(n-2))*((3 : ℂ)^(n-3)-(-1)^(n-3)) := by
      dsimp only [n]
      exact_mod_cast hc
    rw [show (3:ℂ)^(n-2)=a from rfl,ha3,hs2,hs3] at heC
    dsimp [b]
    linear_combination heC/8
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨z,hz⟩ := hnon i
  have hb0 : b≠0 := by
    have heAlt : e=1 ∨ e = -1 := mul_self_eq_one_iff.mp (by simpa [pow_two] using he2)
    have haNat : 9 ≤ (3 : ℕ)^(n-2) := (by decide : 9 ≤ (3:ℕ)^2).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    let aR := (3:ℝ)^(n-2)
    have haR : (9:ℝ) ≤ aR := by
      dsimp only [aR]
      exact_mod_cast haNat
    have haC : (aR:ℂ)=a := by simp [aR,a]
    obtain ⟨s,hs,hsC⟩ : ∃ s : ℝ, (s=1 ∨ s = -1) ∧ (s : ℂ)=e := by
      rcases heAlt with h | h
      · exact ⟨1,Or.inl rfl,by simp [h]⟩
      · exact ⟨-1,Or.inr rfl,by simp [h]⟩
    intro hzero
    have hprod : (a-e)*(a/3+e)=0 :=
      (div_eq_zero_iff.mp hzero).resolve_right (by norm_num)
    rw [← haC,← hsC] at hprod
    have hh : (aR-s)*(aR/3+s)=0 := by exact_mod_cast hprod
    rcases mul_eq_zero.mp hh with hh | hh <;> rcases hs with rfl | rfl <;> linarith
  have hk : k=1+9*b := by
    dsimp [k,b]
    linear_combination (haN+9*he2)/8
  have hk1 : k≠1 := fun h₁ => hb0 (by rw [h₁] at hk; linear_combination -hk/9)
  obtain ⟨i',j',hij',hO⟩ : ∃ i j : I, i≠j ∧ LineOrth h i j := by
    by_contra! hno
    apply hk1
    have hi' (j : I) : A i j = if i=j then 1 else 0 := by
      by_cases hj : i=j
      · subst j
        simp [A,polarIncidence,lineOrth_self]
      · simp [A,polarIncidence,hj,hno i j hj]
    simpa [hi'] using (hrow i).symm
  let y := (A*A) i' j'
  have hAA : A*A=(k-y) • 1+(y-b) • A+b • J := by
    ext x z'
    by_cases hxz : x=z'
    · subst z'
      have he : (A*A) x x=k := by
        rw [polarIncidence_mul_entry]
        have hsum : (∑ u : I, if LineOrth h x u then (1 : ℂ) else 0)=k := hrow x
        rw [sum_indicator_card] at hsum
        simpa only [and_self] using hsum
      simp [he,A,polarIncidence,lineOrth_self,J,rankThreeAllOnes]
    · by_cases hO' : LineOrth h x z'
      · obtain ⟨g,hg₁,hg₂⟩ := (hyp_pair_orbits h hij' hxz).mpr (iff_of_true hO hO')
        have he : (A*A) x z'=y := by rw [← hg₁,← hg₂,polarIncidence_sq_smul]
        simp [he,A,polarIncidence,hO',J,rankThreeAllOnes,Matrix.one_apply,hxz]
      · simp [hnonEntry hO',A,polarIncidence,hO',J,rankThreeAllOnes,Matrix.one_apply,hxz]
  have hJJ : J*J=N • J := by ext x z'; simp [Matrix.mul_apply,J,rankThreeAllOnes,N]
  have hh : (A*A)*J=k^2 • J := by rw [Matrix.mul_assoc,hAJ,Matrix.mul_smul,hAJ,smul_smul,pow_two]
  rw [hAA,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,hAJ,hJJ,smul_smul,smul_smul,← add_smul,← add_smul] at hh
  have heq : (k-y)+(y-b)*k+b*N=k^2 := by
    simpa [J,rankThreeAllOnes] using congrArg (fun T : Matrix I I ℂ => T i i) hh
  have hc : (y-b)*(k-1) = (2*e*a/3)*(k-1) := by
    have hclose : 9*(k-2*e*a/3)=N-1 := by
      dsimp [k]
      linear_combination haN
    linear_combination heq + (k-2*e*a/3)*hk + b*hclose
  have hc' : y-b=2*e*a/3 := mul_right_cancel₀ (sub_ne_zero.mpr hk1) hc
  have hval : k-y=a^2/3 := by
    dsimp [k,b] at hc' ⊢
    linear_combination -hc' + (haN+he2)/8
  refine ⟨haN,hAJ,hJA,?_,⟨i',j',hij',by simp [A,polarIncidence,hO]⟩,
    ⟨i,z,fun he => hz (he ▸ lineOrth_self h i),by simp [A,polarIncidence,hz]⟩⟩
  rwa [hval,hc'] at hAA

theorem exists_nonorthogonal_unitary_line (hr : 2 ≤ r) (L : I) :
    ∃ M : I, ¬ LineOrth h L M := by
  have hc := card_not_orth_hypLines h hr L
  have hp : 0 < Nat.card {M : I // ¬ LineOrth h L M} := by
    rw [hc]
    exact pow_pos (by have := two_le_q h; omega) _
  obtain ⟨M⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨M.val,M.property⟩

/-- The three geometric pair orbits span every actual ordinary invariant matrix. -/
theorem field_three_polar_invariant_matrix [Fintype I] [DecidableEq I]
    (hr : 2 ≤ r) (P : Matrix I I ℂ)
    (hP : ∀ (g : hypSU h r ε) i j, P (g • i) (g • j) = P i j)
    (hO : ∃ i j : I, i≠j ∧ polarIncidence h i j=1)
    (hNO : ∃ u v : I, u≠v ∧ polarIncidence h u v=0) :
    ∃ c d t : ℂ, P=c • 1+d • polarIncidence h+t • rankThreeAllOnes I := by
  classical
  let A : Matrix I I ℂ := polarIncidence (r := r) (ε := ε) h
  obtain ⟨i,j,hij,hO⟩ := hO
  obtain ⟨u,v,huv,hNO⟩ := hNO
  have hO' : LineOrth h i j := by
    by_contra hn
    simpa [polarIncidence,hn] using hO
  have hNO' : ¬ LineOrth h u v := by
    intro hh
    simpa [polarIncidence,hh] using hNO
  have hcoeff : P=(P u u-P i j) • 1+(P i j-P u v) • A+P u v • rankThreeAllOnes I := by
    ext x y
    by_cases hxy : x=y
    · subst y
      obtain ⟨z,hxz⟩ := exists_nonorthogonal_unitary_line h hr x
      obtain ⟨g,hg,-⟩ := (hyp_pair_orbits h huv (show x≠z from fun he =>
        hxz (he ▸ lineOrth_self h x))).mpr (iff_of_false hNO' hxz)
      have hh := hP g u u
      rw [hg] at hh
      simp [hh,A,polarIncidence,lineOrth_self,rankThreeAllOnes]
    · by_cases hp : LineOrth h x y
      · obtain ⟨g,hg₁,hg₂⟩ := (hyp_pair_orbits h hij hxy).mpr (iff_of_true hO' hp)
        have hh := hP g i j
        rw [hg₁,hg₂] at hh
        simp [hh,A,polarIncidence,hp,hxy,Matrix.one_apply,rankThreeAllOnes]
      · obtain ⟨g,hg₁,hg₂⟩ := (hyp_pair_orbits h huv hxy).mpr (iff_of_false hNO' hp)
        have hh := hP g u v
        rw [hg₁,hg₂] at hh
        simp [hh,A,polarIncidence,hp,hxy,Matrix.one_apply,rankThreeAllOnes]
  exact ⟨_,_,_,hcoeff⟩

/-- The trace of an actual polar projection at field order three. -/
theorem field_three_polar_projection_eqs [Fintype I] [DecidableEq I] [Nonempty I]
    (hr : 2 ≤ r) (hq : p^f=3) (P : Matrix I I ℂ)
    (hP : ∀ (g : hypSU h r ε) i j, P (g • i) (g • j) = P i j)
    (hPP : P*P=P) (hconst : P * rankThreeAllOnes I=0)
    {D : ℕ} (hD : P.trace=D) (hD₀ : D≠0) :
    let n := 2*r+ε
    let a := (3 : ℤ)^(n-2)
    let e := (-1 : ℤ)^n
    let N := (Fintype.card I : ℤ)
    8*N=27*a^2+6*e*a-1 ∧
      ((D : ℤ)=N-1 ∨ 4*(D : ℤ)=N-1+9*e*a ∨ 4*(D : ℤ)=3*(N-1)-9*e*a) := by
  classical
  let n := 2*r+ε
  let a := (3 : ℂ)^(n-2)
  let e := (-1 : ℂ)^n
  let N := (Fintype.card I : ℂ)
  let A : Matrix I I ℂ := polarIncidence (r := r) (ε := ε) h
  obtain ⟨hN,hAJ,hJA,hAA,⟨i,j,hij,hO⟩,⟨u,v,huv,hNO⟩⟩ :=
    polarIncidence_field_three (r := r) (ε := ε) h hr hq
  obtain ⟨c,d,t,hcoeff⟩ := field_three_polar_invariant_matrix (r := r) (ε := ε) h hr P hP
    ⟨i,j,hij,hO⟩ ⟨u,v,huv,hNO⟩
  have he2 : e^2=1 := by dsimp [e]; rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have he₀ : e≠0 := pow_ne_zero _ (by norm_num)
  have ha₀ : a≠0 := pow_ne_zero _ (by norm_num)
  have hr₀ : e*a/3 ≠ 0 := div_ne_zero (mul_ne_zero he₀ ha₀) (by norm_num)
  have hra : e*a ≠ -(e*a/3) := by
    intro hh
    apply hr₀
    linear_combination hh/4
  have hr₁ : -(e*a)*(-(e*a/3))=a^2/3 := by linear_combination a^2*he2/3
  have hr₂ : e*a+(-(e*a/3))=2*e*a/3 := by ring
  have hh := polar_point_projection_trace_cases A P
    (r := e*a) (s := -(e*a/3)) (k := N-3*a^2)
    (c := (a-e)*(a/3+e)/8)
    (fun i => by simp [A,polarIncidence,lineOrth_self]) ⟨i,j,hij,hO⟩ ⟨u,v,huv,hNO⟩
    hAJ hJA (by
      rw [hr₁,hr₂]
      ext x y
      have he := congrArg (fun Q : Matrix I I ℂ => Q x y) hAA
      by_cases hxy : x=y <;>
        simpa [A,a,e,n,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
          Matrix.one_apply,hxy] using he) hra hcoeff hPP hconst (by rw [hD]; exact Nat.cast_ne_zero.mpr hD₀)
  rw [hD] at hh
  refine ⟨by exact_mod_cast hN,?_⟩
  rcases hh with hh | hh | hh
  · left
    exact_mod_cast hh
  · right
    left
    have hh' : 4*(D:ℂ)=N-1+9*e*a := by
      apply mul_left_cancel₀ hr₀
      dsimp only [N] at hh ⊢
      linear_combination hh - 3*a^2*he2
    dsimp only [N,a,e,n] at hh'
    exact_mod_cast hh'
  · right
    right
    have hh' : 4*(D:ℂ)=3*(N-1)-9*e*a := by
      apply mul_left_cancel₀ hr₀
      dsimp only [N] at hh ⊢
      linear_combination hh + 3*a^2*he2
    dsimp only [N,a,e,n] at hh'
    exact_mod_cast hh'

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
