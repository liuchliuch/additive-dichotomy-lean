import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUWeilLocal

/-! The square signs on the elementary abelian quotient of a binary
extraspecial group give an orthogonal matrix. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open scoped BigOperators Matrix commutatorElement
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {P : Type*} [Group P]

private def centerSquareSign (g : P) : ℂ := by
  classical
  exact if g=1 then 1 else -1

private theorem centerSquareSign_sq (g : P) : centerSquareSign g*centerSquareSign g=1 := by
  classical
  by_cases h : g=1 <;> simp [centerSquareSign,h]

private theorem centerSquareSign_mul {z : P} (hz : z ≠ 1) (hz₂ : z^2=1)
    (hZ : ∀ g ∈ Subgroup.center P, g=1 ∨ g=z) {g h : P}
    (hg : g ∈ Subgroup.center P) (hh : h ∈ Subgroup.center P) :
    centerSquareSign (g*h)=centerSquareSign g*centerSquareSign h := by
  have hz' : z*z=1 := by simpa only [pow_two] using hz₂
  rcases hZ g hg with he | he <;> rcases hZ h hh with ht | ht <;>
    simp [he,ht,centerSquareSign,hz,hz']

private theorem commutator_center_of_extraspecial (hP : CFSG.IsExtraspecialPGroup 2 P) (g h : P) :
    ⁅g,h⁆ ∈ Subgroup.center P := by
  rw [←hP.2.1,_root_.commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)

private theorem square_mul_of_extraspecial (hP : CFSG.IsExtraspecialPGroup 2 P) (g h : P) :
    (g*h)^2 = (g^2*h^2)*⁅h,g⁆ := by
  let c := ⁅h,g⁆
  have hc := commutator_center_of_extraspecial hP h g
  have he : c*(g*h)=h*g := by simp [c,commutatorElement_def,mul_assoc]
  have hg : c*g=g*c := (Subgroup.mem_center_iff.mp hc g).symm
  calc
    (g*h)^2 = g*(h*g)*h := by simp [pow_two,mul_assoc]
    _ = g*(c*(g*h))*h := by rw [he]
    _ = c*(g^2*h^2) := by rw [←mul_assoc g c (g*h),←hg]; simp [pow_two,mul_assoc]
    _ = (g^2*h^2)*c := (Subgroup.mem_center_iff.mp hc _).symm

private theorem commutator_right_mul_of_extraspecial (hP : CFSG.IsExtraspecialPGroup 2 P)
    (g h k : P) : ⁅g,h*k⁆=⁅g,h⁆*⁅g,k⁆ := by
  have hc := commutator_center_of_extraspecial hP g k
  rw [commutatorElement_mul_right_eq_mul_conj]
  have h' : h*⁅g,k⁆=⁅g,k⁆*h := Subgroup.mem_center_iff.mp hc h
  calc
    _ = ⁅g,h⁆*((h*⁅g,k⁆)*h⁻¹) := by simp [mul_assoc]
    _ = _ := by rw [h',mul_assoc ⁅g,k⁆ h h⁻¹,mul_inv_cancel,mul_one]

/-- The sign matrix indexed by the central quotient is determined by
squares of lifts. Its square is the cardinality of that quotient. -/
theorem extraspecial_squareSign_matrix (hP : CFSG.IsExtraspecialPGroup 2 P)
    (z : P) (hz : z ≠ 1) (hz₂ : z^2=1)
    (hZ : ∀ g ∈ Subgroup.center P, g=1 ∨ g=z)
    (hsq : ∀ g : P, g^2 ∈ Subgroup.center P)
    [DecidableEq P] [Fintype (P ⧸ Subgroup.center P)] [DecidableEq (P ⧸ Subgroup.center P)] :
    ∃ S : (P ⧸ Subgroup.center P) → ℂ,
      (∀ g : P, S (QuotientGroup.mk g)=if g^2=1 then 1 else -1) ∧
      let Q := P ⧸ Subgroup.center P
      let D : Matrix Q Q ℂ := fun i j => S (i⁻¹*j)
      D*D=(Fintype.card Q:ℂ) • (1:Matrix Q Q ℂ) := by
  classical
  let Z := Subgroup.center P
  let Q := P ⧸ Z
  let π := QuotientGroup.mk' Z
  have hπ : Function.Surjective π := QuotientGroup.mk_surjective
  let e := Function.surjInv hπ
  have he (q : Q) : π (e q)=q := Function.rightInverse_surjInv hπ q
  let S (q : Q) := centerSquareSign ((e q)^2)
  have hS (g : P) : S (π g)=centerSquareSign (g^2) := by
    let k := (e (π g))⁻¹*g
    have hk : k ∈ Z := by
      apply (QuotientGroup.eq_one_iff k).mp
      change π k=1
      dsimp only [k]
      rw [map_mul,map_inv,he,inv_mul_cancel]
    have hkg : e (π g)*k=g := by dsimp only [k]; group
    have hc : Commute (e (π g)) k := Subgroup.mem_center_iff.mp hk _
    have hk₂ : k^2=1 := by rcases hZ k hk with hh | hh <;> simp [hh,hz₂]
    have hh : (e (π g))^2=g^2 := by
      calc
        _ = (e (π g))^2*k^2 := by rw [hk₂,mul_one]
        _ = (e (π g)*k)^2 := (hc.mul_pow 2).symm
        _ = _ := by rw [hkg]
    exact congrArg centerSquareSign hh
  have hSS (q : Q) : S q*S q=1 := centerSquareSign_sq _
  have hSinv (q : Q) : S q⁻¹=S q := by
    obtain ⟨g,rfl⟩ := hπ q
    rw [←map_inv,hS,hS,inv_pow]
    simp [centerSquareSign]
  have hSmul (g h : P) : S (π (g*h)) =
      S (π g)*S (π h)*centerSquareSign ⁅h,g⁆ := by
    rw [hS,hS,hS,square_mul_of_extraspecial hP,
      centerSquareSign_mul hz hz₂ hZ ((Z.mul_mem (hsq g) (hsq h)))
        (commutator_center_of_extraspecial hP h g),
      centerSquareSign_mul hz hz₂ hZ (hsq g) (hsq h)]
  have hsum (v : Q) (hv : v ≠ 1) : ∑ q : Q, S q*S (v*q)=0 := by
    obtain ⟨V,rfl⟩ := hπ v
    have hv' : V ∉ Z := fun hm => hv ((QuotientGroup.eq_one_iff V).mpr hm)
    simp only [Z,Subgroup.mem_center_iff,not_forall] at hv'
    obtain ⟨w,hw⟩ := hv'
    have hWV : ⁅w,V⁆=z :=
      (hZ _ (commutator_center_of_extraspecial hP w V)).resolve_left
        (fun h => hw (commutatorElement_eq_one_iff_mul_comm.mp h))
    have hstep (q : Q) : S (q*π w)*S (π V*(q*π w)) = -(S q*S (π V*q)) := by
      obtain ⟨u,rfl⟩ := hπ q
      rw [←map_mul,←map_mul,←mul_assoc,hSmul,hSmul,commutator_right_mul_of_extraspecial hP,
        centerSquareSign_mul hz hz₂ hZ (commutator_center_of_extraspecial hP w V)
          (commutator_center_of_extraspecial hP w u),hWV,
        show centerSquareSign z=(-1:ℂ) by simp [centerSquareSign,hz],map_mul]
      linear_combination
        -(S (π u)*S (π V*π u)*centerSquareSign ⁅w,u⁆ *centerSquareSign ⁅w,u⁆)*hSS (π w) -
        (S (π u)*S (π V*π u))*centerSquareSign_sq ⁅w,u⁆
    have hp := (Equiv.sum_comp (Equiv.mulRight (π w)) (fun q : Q => S q*S (π V*q)))
    have heq : (∑ q : Q, S q*S (π V*q)) = -(∑ q : Q, S q*S (π V*q)) := by
      rw [←Finset.sum_neg_distrib]
      exact hp.symm.trans (Finset.sum_congr rfl (fun q _ => hstep q))
    linear_combination heq/2
  refine ⟨S,fun g => ?_,?_⟩
  · change S (π g) = _
    rw [hS]
    by_cases hg : g^2=1 <;> simp [centerSquareSign,hg]
  · let D : Matrix Q Q ℂ := fun i j => S (i⁻¹*j)
    change D*D = (Fintype.card Q:ℂ) • (1:Matrix Q Q ℂ)
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, D, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i=j
    · subst j
      have hterm (q : Q) : S (i⁻¹*q)*S (q⁻¹*i)=1 := by
        rw [←hSinv (q⁻¹*i),mul_inv_rev,inv_inv,hSS]
      simp [hterm]
    · have hne : j⁻¹*i ≠ 1 := fun h => hij (inv_mul_eq_one.mp h).symm
      have heq : (∑ q : Q, S (i⁻¹*q)*S (q⁻¹*j)) = ∑ q : Q, S q*S ((j⁻¹*i)*q) := by
        calc
          _ = ∑ q : Q, S (i⁻¹*(i*q))*S ((i*q)⁻¹*j) :=
            (Equiv.sum_comp (Equiv.mulLeft i) (fun q : Q => S (i⁻¹*q)*S (q⁻¹*j))).symm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro q _
            rw [←hSinv ((i*q)⁻¹*j),mul_inv_rev,inv_inv]
            simp only [inv_mul_cancel_left, mul_assoc]
      rw [heq,hsum _ hne,ite_eq_right hij,mul_zero]
  
end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
